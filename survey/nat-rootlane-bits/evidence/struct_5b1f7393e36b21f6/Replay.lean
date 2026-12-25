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
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 4
+ 20 13
= 21 0
imp 22 9
all 23
imp 24 9
imp 25 9
imp 19 26
imp 27 9
imp 12 28
imp 29 9
imp 6 30
imp 31 9
imp 32 5
all 33"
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
= 5 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 8 0
= 28 8
imp 101 95
all 102
imp 103 95
imp 100 104
all 105
all 106
v n3
+ 108 0
= 109 20
imp 110 95
all 111
imp 112 95
= 109 8
imp 114 95
all 115
imp 116 95
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 0
= 124 108
imp 125 95
all 126
imp 127 95
+ 123 20
+ 129 0
+ 108 8
= 130 131
imp 132 95
all 133
imp 134 95
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
s 20
+ 142 0
= 143 9
imp 144 95
all 145
imp 146 95
imp 104 147
all 148
all 149
= 10 8
imp 151 95
all 152
imp 153 95
imp 154 95
all 155
= 0 1
imp 157 95
s 0
= 8 159
imp 160 95
all 161
imp 162 95
imp 158 163
all 164
imp 104 95
= 11 20
imp 167 95
all 168
imp 169 95
imp 166 170
all 171
all 172
imp 100 95
= 143 8
imp 175 95
all 176
imp 177 95
imp 174 178
imp 104 179
all 180
all 181
imp 170 100
imp 104 183
all 184
all 185
= 5 20
imp 187 95
all 188
imp 189 95
imp 190 94
= 28 1
imp 192 95
all 193
imp 194 95
imp 195 157
imp 196 95
imp 191 197
imp 198 95
= 0 8
imp 199 200
all 201
all 202
= 10 20
imp 204 95
all 205
imp 206 95
imp 166 207
all 208
all 209
= 108 8
= 20 0
+ 108 20
= 213 11
imp 212 214
imp 211 215
all 216
all 217
all 218
all 219
+ 57 0
= 159 221
all 222
* 1 20
+ 224 0
= 8 225
imp 100 226
all 227
all 228
all 229
v n6
v n5
+ 231 232
= 233 20
+ 123 108
= 235 8
* 231 0
+ 237 123
* 232 0
+ 239 108
+ 238 240
+ 76 8
= 241 242
imp 236 243
imp 234 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
imp 178 95
imp 253 170
all 254
all 255
* 108 20
= 257 65
imp 212 258
imp 211 259
all 260
all 261
all 262
all 263
* 232 123
= 265 20
* 232 108
= 267 8
* 123 0
+ 269 108
* 232 270
= 271 242
imp 268 272
imp 266 273
all 274
all 275
all 276
all 277
all 278
all 279
= 5 1
imp 281 95
all 282
imp 283 95
imp 284 281
imp 284 157
imp 286 95
imp 285 287
imp 288 95
imp 289 157
hyp
spec 202 1 291
spec 290 0 292
s 57
= 294 1
imp 295 157
= 221 294
imp 297 95
all 298
imp 299 95
= 10 294
imp 301 95
all 302
imp 303 95
* 294 0
+ 305 8
= 306 1
imp 307 95
all 308
imp 309 95
imp 310 95
imp 304 311
imp 312 95
imp 300 313
+ 1 8
= 315 1
+ 1 20
= 5 317
imp 318 95
all 319
imp 320 95
+ 317 0
= 322 1
imp 323 95
all 324
imp 325 95
+ 1 108
+ 327 0
= 328 8
imp 329 95
all 330
imp 331 95
= 11 327
imp 333 95
all 334
imp 335 95
= 317 0
imp 336 337
imp 332 338
spec 185 315 291
spec 339 1 340
= 221 317
imp 342 95
all 343
imp 344 95
imp 345 95
= 221 8
imp 347 95
all 348
imp 349 95
imp 350 95
= 11 1
imp 352 95
all 353
imp 354 95
imp 351 355
spec 255 1 291
spec 356 315 357
+ 1 317
s 359
+ 360 0
= 361 359
imp 362 95
all 363
imp 364 95
+ 1 315
spec 155 366 291
* 294 8
+ 368 20
+ 369 57
+ 370 0
= 371 359
imp 372 95
all 373
imp 374 95
= 361 370
imp 376 95
all 377
imp 378 95
+ 1 327
s 380
+ 381 0
* 294 20
+ 383 108
+ 384 57
= 382 385
imp 386 95
all 387
imp 388 95
+ 385 0
= 390 8
imp 391 95
all 392
imp 393 95
= 382 8
imp 395 95
all 396
imp 397 95
imp 394 398
imp 389 399
+ 1 123
+ 1 401
s 402
+ 403 0
= 404 20
imp 405 95
all 406
imp 407 95
= 404 8
imp 409 95
all 410
imp 411 95
imp 104 412
imp 408 413
all 414
+ 306 57
s 366
spec 121 417 291
spec 415 416 418
spec 400 366 419
+ 417 305
= 421 416
spec 377 305 291
+ 360 368
= 424 0
* 57 8
+ 426 57
+ 305 427
= 0 370
= 370 0
+ 426 1
+ 305 431
* 1 8
+ 433 57
+ 54 434
+ 432 435
+ 431 434
= 437 427
+ 294 1
= 439 294
* 57 20
+ 441 1
+ 224 57
+ 442 443
+ 441 57
= 444 445
+ 305 442
+ 54 443
+ 447 448
+ 305 445
= 449 450
imp 446 451
imp 440 452
* 57 108
+ 454 1
* 1 108
+ 456 57
+ 455 457
= 458 8
+ 305 455
+ 54 457
+ 460 461
= 462 306
imp 459 463
imp 440 464
all 465
= 439 20
* 57 123
+ 468 1
* 1 123
+ 470 57
+ 469 471
= 472 8
+ 305 469
+ 54 471
+ 474 475
= 476 242
imp 473 477
imp 467 478
all 479
all 480
* 57 232
+ 482 1
+ 483 108
= 484 8
+ 305 483
+ 54 108
+ 486 487
= 488 242
imp 485 489
imp 467 490
all 491
all 492
all 493
+ 305 123
+ 495 487
= 496 242
imp 236 497
imp 467 498
all 499
all 500
all 501
all 502
+ 294 232
= 504 20
+ 495 240
= 506 242
imp 236 507
imp 505 508
all 509
all 510
all 511
all 512
all 513
spec 251 294 291
spec 514 1 515
spec 503 431 516
spec 494 434 517
spec 481 294 518
spec 466 427 519
spec 453 0 520
spec 3 294 291
mp 440 521 522
+ 1 57
= 524 57
+ 57 1
= 526 57
+ 61 1
+ 54 57
+ 528 529
+ 61 57
= 530 531
imp 525 532
imp 527 533
= 524 8
+ 61 8
= 530 536
imp 535 537
imp 527 538
all 539
= 526 20
= 530 242
imp 535 542
imp 541 543
all 544
all 545
= 327 8
+ 528 487
= 548 242
imp 547 549
imp 541 550
all 551
all 552
all 553
+ 61 123
+ 555 487
= 556 242
imp 236 557
imp 541 558
all 559
all 560
all 561
all 562
+ 57 232
= 564 20
+ 555 240
= 566 242
imp 236 567
imp 565 568
all 569
all 570
all 571
all 572
all 573
spec 251 57 291
spec 574 1 575
spec 563 1 576
spec 554 57 577
spec 546 57 578
spec 540 57 579
spec 534 8 580
spec 3 57 291
mp 527 581 582
spec 6 57 291
mp 525 583 584
mp 438 523 585
= 57 435
= 306 432
+ 368 442
= 369 589
= 57 0
+ 589 0
= 370 592
imp 591 593
imp 590 594
= 384 8
= 385 11
imp 591 597
imp 596 598
all 599
* 294 108
+ 601 123
= 602 8
+ 602 20
= 604 11
imp 212 605
imp 603 606
all 607
all 608
spec 219 306 291
spec 609 57 610
spec 600 432 611
spec 595 435 612
= 369 0
+ 433 1
+ 305 615
+ 54 431
+ 616 617
+ 615 431
= 619 431
+ 224 1
+ 621 442
= 622 442
+ 305 621
+ 54 442
+ 624 625
= 626 447
imp 623 627
imp 440 628
+ 456 1
+ 630 455
= 631 8
+ 305 630
+ 54 455
+ 633 634
= 635 306
imp 632 636
imp 440 637
all 638
+ 470 1
+ 640 469
= 641 8
+ 305 640
+ 54 469
+ 643 644
= 645 242
imp 642 646
imp 467 647
all 648
all 649
* 1 232
+ 651 1
+ 652 108
= 653 8
+ 305 652
+ 655 487
= 656 242
imp 654 657
imp 467 658
all 659
all 660
all 661
spec 503 615 516
spec 662 431 663
spec 650 294 664
spec 639 431 665
spec 629 0 666
mp 440 667 522
+ 1 1
= 669 1
+ 54 1
+ 671 528
= 672 528
imp 670 673
imp 525 674
= 669 8
= 672 536
imp 676 677
imp 525 678
all 679
= 524 20
= 672 242
imp 676 682
imp 681 683
all 684
all 685
+ 61 108
+ 671 687
= 688 242
imp 547 689
imp 681 690
all 691
all 692
all 693
+ 54 123
+ 695 687
= 696 242
imp 236 697
imp 681 698
all 699
all 700
all 701
all 702
+ 1 232
= 704 20
+ 695 240
= 706 242
imp 236 707
imp 705 708
all 709
all 710
all 711
all 712
all 713
spec 251 1 291
spec 714 57 715
spec 703 1 716
spec 694 1 717
spec 686 57 718
spec 680 1 719
spec 675 8 720
mp 525 721 584
spec 3 1 291
mp 670 722 723
mp 620 668 724
= 8 617
= 305 616
+ 368 621
= 368 728
+ 728 0
= 369 730
imp 212 731
imp 729 732
= 383 8
= 108 0
= 384 11
imp 735 736
imp 734 737
all 738
= 601 8
+ 601 20
= 741 11
imp 212 742
imp 740 743
all 744
all 745
spec 219 305 291
spec 746 8 747
spec 739 616 748
spec 733 617 749
= 368 0
+ 61 615
* 294 752
* 294 615
= 754 615
* 294 57
= 756 294
* 294 621
= 758 621
+ 61 621
* 294 760
= 761 624
imp 759 762
imp 757 763
* 294 630
= 765 8
+ 61 630
* 294 767
= 768 306
imp 766 769
imp 757 770
all 771
= 756 20
* 294 640
= 774 8
+ 61 640
* 294 776
= 777 242
imp 775 778
imp 773 779
all 780
all 781
* 294 687
= 783 242
imp 740 784
imp 773 785
all 786
all 787
all 788
* 294 123
= 790 20
* 294 270
= 792 242
imp 740 793
imp 791 794
all 795
all 796
all 797
all 798
spec 279 294 291
spec 799 57 800
spec 789 615 801
spec 782 294 802
spec 772 615 803
spec 764 0 804
spec 59 294 291
mp 757 805 806
* 294 1
= 808 1
* 294 671
= 810 671
imp 809 811
imp 809 812
= 808 8
+ 54 8
= 810 815
imp 814 816
imp 809 817
all 818
= 808 20
= 810 242
imp 814 821
imp 820 822
all 823
all 824
* 294 487
= 826 242
imp 740 827
imp 820 828
all 829
all 830
all 831
spec 799 1 800
spec 832 1 833
spec 825 1 834
spec 819 1 835
spec 813 8 836
spec 52 294 291
mp 809 837 838
mp 809 839 838
mp 755 807 840
= 0 752
= 294 294
= 368 305
imp 100 844
imp 843 845
= 294 8
= 383 65
imp 212 848
imp 847 849
all 850
all 851
spec 263 294 291
spec 852 0 853
spec 851 294 854
spec 846 752 855
refl 294
law 857
mp 843 856 858
+ 426 621
= 0 860
= 860 0
add0 0
law 863
+ 0 615
+ 8 621
= 866 11
= 621 0
add0 1
law 869
= 621 2
spec 55 8 291
refl 615
law 873
subst 871 433 1 872 874
subst 868 669 1 870 875
refl 865
law 877
subst 867 615 1 876 878
+ 0 621
= 860 880
spec 62 0 291
refl 752
law 883
subst 881 61 0 882 884
subst 862 865 2 879 885
subst 862 2 0 864 886
subst 861 752 0 887 884
mp 842 859 888
subst 751 753 616 841 889
mp 727 750 890
+ 433 442
= 0 892
= 892 0
spec 6 8 291
+ 1 431
+ 1 442
= 897 5
= 442 0
+ 8 1
add0 8
law 901
= 442 2
spec 62 8 291
refl 431
law 905
subst 903 426 8 904 906
subst 899 900 8 902 907
refl 896
law 909
subst 898 431 8 908 910
+ 0 442
= 892 912
spec 55 0 291
refl 617
law 915
subst 913 54 1 914 916
subst 894 896 315 911 917
subst 894 315 8 895 918
subst 893 617 8 919 916
mp 726 891 920
subst 614 618 432 725 921
mp 588 613 922
= 526 0
+ 54 615
+ 435 925
+ 434 615
= 927 434
+ 443 621
= 929 443
+ 54 621
+ 448 931
= 932 448
imp 930 933
imp 670 934
+ 457 630
= 936 8
+ 54 630
+ 461 938
= 939 815
imp 937 940
imp 670 941
all 942
= 669 20
+ 471 640
= 945 8
+ 54 640
+ 475 947
= 948 242
imp 946 949
imp 944 950
all 951
all 952
+ 651 57
+ 954 108
= 955 8
+ 54 954
+ 957 487
= 958 242
imp 956 959
imp 944 960
all 961
all 962
all 963
+ 695 487
= 965 242
imp 236 966
imp 944 967
all 968
all 969
all 970
all 971
spec 714 1 715
spec 972 434 973
spec 964 615 974
spec 953 1 975
spec 943 434 976
spec 935 0 977
mp 670 978 723
+ 529 671
= 980 529
imp 527 981
imp 670 982
= 526 8
= 980 815
imp 984 985
imp 670 986
all 987
= 980 242
imp 984 989
imp 944 990
all 991
all 992
+ 57 108
= 994 8
+ 529 487
= 996 242
imp 995 997
imp 944 998
all 999
all 1000
all 1001
spec 972 57 973
spec 1002 1 1003
spec 993 1 1004
spec 988 57 1005
spec 983 8 1006
mp 670 1007 723
mp 527 1008 582
mp 928 979 1009
= 1 925
+ 433 443
= 57 1012
= 1 0
+ 1012 0
= 526 1015
imp 1014 1016
imp 1013 1017
= 57 8
= 526 11
imp 1014 1020
imp 1019 1021
all 1022
+ 57 20
= 1024 11
imp 212 1025
imp 1019 1026
all 1027
all 1028
spec 219 57 291
spec 1029 1 1030
spec 1023 435 1031
spec 1018 925 1032
= 57 434
+ 433 0
= 57 1035
imp 591 1036
spec 229 0 291
spec 228 57 1038
spec 1037 434 1039
= 57 57
= 57 225
imp 591 1042
+ 456 0
= 8 1044
imp 100 1045
all 1046
spec 229 8 291
spec 1047 57 1048
spec 1043 57 1049
refl 57
law 1051
mp 1041 1050 1052
mp 1034 1040 1053
mp 587 1033 1054
= 1 615
= 1 1035
imp 1014 1057
spec 228 1 1038
spec 1058 615 1059
= 1 1
= 1 225
imp 1014 1062
spec 1047 1 1048
spec 1063 1 1064
refl 1
law 1066
mp 1061 1065 1067
mp 1056 1060 1068
mp 1011 1055 1069
subst 924 926 435 1010 1070
spec 222 1 291
subst 591 526 435 1071 1072
mp 587 923 1073
subst 430 436 428 586 1074
refl 416
law 1076
subst 429 416 428 1075 1077
+ 54 427
+ 1079 616
+ 427 615
= 1081 427
+ 1 294
= 1083 294
+ 445 621
= 1085 445
+ 54 445
+ 1087 624
= 1088 450
imp 1086 1089
imp 1084 1090
+ 454 57
+ 1092 630
= 1093 8
+ 54 1092
+ 1095 633
= 1096 306
imp 1094 1097
imp 1084 1098
all 1099
= 1083 20
+ 468 57
+ 1102 640
= 1103 8
+ 54 1102
+ 1105 643
= 1106 242
imp 1104 1107
imp 1101 1108
all 1109
all 1110
+ 482 57
+ 1112 108
= 1113 8
+ 54 1112
+ 305 108
+ 1115 1116
= 1117 242
imp 1114 1118
imp 1101 1119
all 1120
all 1121
all 1122
+ 695 1116
= 1124 242
imp 236 1125
imp 1101 1126
all 1127
all 1128
all 1129
all 1130
spec 714 294 715
spec 1131 427 1132
spec 1123 615 1133
spec 1111 294 1134
spec 1100 427 1135
spec 1091 0 1136
spec 6 294 291
mp 1084 1137 1138
+ 531 671
= 1140 531
imp 527 1141
imp 527 1142
= 1140 536
imp 984 1144
imp 527 1145
all 1146
= 1140 242
imp 984 1148
imp 541 1149
all 1150
all 1151
+ 531 487
= 1153 242
imp 995 1154
imp 541 1155
all 1156
all 1157
all 1158
spec 563 57 576
spec 1159 1 1160
spec 1152 57 1161
spec 1147 57 1162
spec 1143 8 1163
mp 527 1164 582
mp 527 1165 582
mp 1082 1139 1166
= 417 1079
+ 433 445
= 360 1169
+ 1169 0
= 424 1171
imp 751 1172
imp 1170 1173
= 381 8
= 383 0
+ 381 383
= 1177 11
imp 1176 1178
imp 1175 1179
all 1180
= 403 8
+ 403 20
= 1183 11
imp 212 1184
imp 1182 1185
all 1186
all 1187
spec 219 417 291
spec 1188 305 1189
spec 1181 1079 1190
spec 1174 616 1191
= 360 0
+ 57 366
+ 57 359
= 1195 0
+ 435 617
+ 434 431
= 1198 427
+ 443 442
= 1200 445
+ 448 625
= 1202 1087
imp 1201 1203
imp 670 1204
+ 457 455
= 1206 8
+ 461 634
= 1208 815
imp 1207 1209
imp 670 1210
all 1211
+ 471 469
= 1213 8
+ 475 644
= 1215 242
imp 1214 1216
imp 944 1217
all 1218
all 1219
spec 964 431 974
spec 1220 1 1221
spec 1212 427 1222
spec 1205 0 1223
mp 670 1224 723
+ 529 528
= 1226 531
imp 527 1227
imp 525 1228
= 1226 536
imp 984 1230
imp 525 1231
all 1232
= 1226 242
imp 984 1234
imp 681 1235
all 1236
all 1237
+ 529 687
= 1239 242
imp 995 1240
imp 681 1241
all 1242
all 1243
all 1244
spec 703 57 716
spec 1245 1 1246
spec 1238 57 1247
spec 1233 57 1248
spec 1229 8 1249
mp 525 1250 584
mp 527 1251 582
mp 1199 1225 1252
= 366 617
= 359 0
= 1195 1015
imp 1255 1256
imp 1013 1257
= 380 0
+ 57 380
= 1260 11
imp 1259 1261
imp 1019 1262
all 1263
spec 1029 366 1030
spec 1264 435 1265
spec 1258 617 1266
mp 587 1267 1054
+ 925 617
+ 931 625
= 1270 625
imp 623 1271
imp 670 1272
+ 938 634
= 1274 815
imp 632 1275
imp 670 1276
all 1277
+ 947 644
= 1279 242
imp 642 1280
imp 944 1281
all 1282
all 1283
+ 54 652
+ 1285 487
= 1286 242
imp 654 1287
imp 944 1288
all 1289
all 1290
all 1291
spec 972 615 973
spec 1292 431 1293
spec 1284 1 1294
spec 1278 431 1295
spec 1273 0 1296
mp 670 1297 723
mp 620 1298 724
= 315 617
+ 433 621
= 1 1301
+ 1301 0
= 359 1303
imp 337 1304
imp 1302 1305
= 1 8
= 327 0
= 380 11
imp 1308 1309
imp 1307 1310
all 1311
= 317 11
imp 212 1313
imp 1307 1314
all 1315
all 1316
spec 219 1 291
spec 1317 315 1318
spec 1312 925 1319
spec 1306 617 1320
mp 1011 1321 1069
= 317 1303
imp 212 1323
imp 1302 1324
= 327 11
imp 735 1326
imp 1307 1327
all 1328
spec 1317 8 1318
spec 1329 925 1330
spec 1325 617 1331
mp 1011 1332 1069
mp 726 1333 920
subst 337 1269 617 1299 1334
mp 1300 1322 1335
subst 1255 1269 617 1299 1336
mp 1254 1268 1337
subst 1196 1197 1079 1253 1338
spec 222 366 291
subst 1193 1194 1079 1339 1340
mp 1168 1192 1341
mp 727 1342 890
subst 425 1080 428 1167 1343
subst 425 428 416 1078 1344
mp 422 423 1345
intro 1346
mp 379 420 1347
+ 369 0
= 1349 1
imp 1350 95
all 1351
imp 1352 95
+ 384 0
= 1354 1
imp 1355 95
all 1356
imp 1357 95
= 390 315
imp 1359 95
all 1360
imp 1361 95
imp 350 1362
imp 1358 1363
+ 602 0
= 1365 1
imp 1366 95
all 1367
imp 1368 95
+ 604 0
= 1370 315
imp 1371 95
all 1372
imp 1373 95
imp 104 1374
imp 1369 1375
all 1376
+ 790 232
+ 1378 0
= 1379 108
imp 1380 95
all 1381
imp 1382 95
+ 1378 20
+ 1384 0
= 1385 131
imp 1386 95
all 1387
imp 1388 95
imp 104 1389
imp 1383 1390
all 1391
all 1392
spec 140 306 291
spec 1393 1 1394
spec 1377 57 1395
spec 1364 315 1396
= 1354 8
imp 1398 95
all 1399
imp 1400 95
imp 614 1401
spec 106 306 291
spec 1402 1 1403
mp 307 1404 291
mp 1353 1397 1405
mp 345 1406 291
mp 375 1348 1407
mp 365 367 1408
intro 1409
mp 346 358 1410
mp 326 341 1411
s 317
+ 1413 0
= 1414 1
imp 1415 95
all 1416
imp 1417 95
imp 1418 95
s 327
+ 1420 0
= 1421 8
imp 1422 95
all 1423
imp 1424 95
imp 1425 95
imp 1426 336
spec 255 315 291
spec 1427 1 1428
= 221 1
imp 1430 95
all 1431
imp 1432 95
spec 155 1 291
= 221 1413
imp 1435 95
all 1436
imp 1437 95
= 221 1420
imp 1439 95
all 1440
imp 1441 95
imp 1425 350
imp 1442 1443
= 221 20
imp 1445 95
all 1446
imp 1447 95
imp 104 350
imp 1448 1449
all 1450
s 315
spec 121 57 291
spec 1451 1452 1453
spec 1444 1 1454
+ 57 8
= 1456 1452
spec 1436 8 291
= 1024 0
= 0 1413
= 1413 0
+ 57 315
+ 57 317
= 1463 0
= 1463 1015
imp 337 1465
imp 1013 1466
+ 57 327
= 1468 11
imp 1308 1469
imp 1019 1470
all 1471
spec 1029 315 1030
spec 1472 435 1473
spec 1467 617 1474
mp 587 1475 1054
mp 1300 1476 1335
subst 1464 1197 1079 1253 1477
spec 222 315 291
subst 1461 1462 1079 1478 1479
refl 1452
law 1481
subst 1460 1452 1079 1480 1482
= 1024 1015
imp 212 1484
imp 1013 1485
= 994 11
imp 735 1487
imp 1019 1488
all 1489
spec 1029 8 1030
spec 1490 435 1491
spec 1486 617 1492
mp 587 1493 1073
mp 726 1494 920
subst 1459 1197 1079 1253 1495
subst 1459 1079 1452 1483 1496
mp 1457 1458 1497
intro 1498
mp 1438 1455 1499
mp 1418 1500 291
mp 1433 1434 1501
intro 1502
mp 1419 1429 1503
mp 321 1412 1504
mp 316 291 1505
intro 1506
gen 1507
mp 309 291 1508
intro 1509
dne 1510
intro 1511
mp 310 291 291
intro 1513
intro 1514
mp 312 291 1515
intro 1516
dne 1517
mp 310 1512 1518
intro 1519
mp 304 291 291
intro 1521
intro 1522
mp 312 291 1523
intro 1524
dne 1525
mp 304 1520 1526
intro 1527
+ 294 0
= 1529 1
imp 1530 95
all 1531
imp 1532 95
imp 1533 95
= 1529 8
imp 1535 95
all 1536
imp 1537 95
imp 1538 95
imp 1539 304
spec 209 294 291
spec 1540 1 1541
imp 1538 350
imp 300 1543
spec 1451 294 1453
spec 1544 1 1545
+ 57 57
= 1547 294
spec 298 57 291
= 1547 0
+ 54 294
= 0 294
= 294 0
= 294 1035
imp 1553 1554
spec 228 294 1038
spec 1555 294 1556
mp 843 1557 858
subst 1552 294 1551 1558 858
+ 529 529
= 1560 1551
imp 1548 1561
imp 670 1562
= 1547 8
= 1560 815
imp 1564 1565
imp 670 1566
all 1567
= 1560 242
imp 1564 1569
imp 944 1570
all 1571
all 1572
spec 1002 57 1003
spec 1573 1 1574
spec 1568 294 1575
spec 1563 0 1576
mp 670 1577 723
s 526
= 1579 159
refl 1579
law 1581
subst 1580 526 57 582 1582
addS 57 1
law 1584
subst 1550 1579 294 1583 1585
mp 1548 1578 1586
= 57 529
+ 434 0
= 1547 1589
imp 591 1590
imp 1034 1591
= 1547 11
imp 591 1593
imp 1019 1594
all 1595
spec 1029 57 1030
spec 1596 529 1597
spec 1592 529 1598
spec 983 0 1006
mp 670 1600 723
mp 527 1601 582
= 1 671
= 526 1589
imp 1014 1604
imp 1034 1605
spec 1023 529 1031
spec 1606 671 1607
spec 1037 57 1039
mp 1041 1609 1052
mp 1588 1608 1610
spec 1058 1 1059
mp 1061 1612 1067
mp 1603 1611 1613
subst 924 980 529 1602 1614
subst 591 526 529 1615 1072
mp 1588 1599 1616
mp 1588 1617 1610
subst 1550 1560 1551 1587 1618
subst 1550 1551 294 1559 1619
mp 1548 1549 1620
intro 1621
mp 300 1546 1622
mp 1533 1623 291
mp 1433 1434 1624
intro 1625
mp 1534 1542 1626
mp 300 291 1627
mp 313 1528 1628
intro 1629
imp 314 95
imp 296 1631
mp 314 291 291
intro 1633
intro 1634
mp 1632 291 1635
intro 1636
dne 1637
mp 314 1630 1638
intro 1639
mp 296 291 291
intro 1641
intro 1642
mp 1632 291 1643
intro 1644
dne 1645
mp 296 1640 1646
intro 1647
mp 285 291 1648
= 8 1
= 11 108
imp 1651 95
all 1652
imp 1653 95
imp 1654 212
imp 117 1655
spec 185 8 291
spec 1656 1 1657
imp 1448 95
spec 356 8 357
= 1414 317
imp 1661 95
all 1662
imp 1663 95
spec 155 315 291
= 371 317
imp 1666 95
all 1667
imp 1668 95
= 1414 370
imp 1670 95
all 1671
imp 1672 95
= 1421 385
imp 1674 95
all 1675
imp 1676 95
imp 394 1425
imp 1677 1678
s 401
+ 1680 0
= 1681 20
imp 1682 95
all 1683
imp 1684 95
= 1681 8
imp 1686 95
all 1687
imp 1688 95
imp 104 1689
imp 1685 1690
all 1691
spec 121 1452 291
spec 1692 416 1693
spec 1679 315 1694
+ 1452 305
= 1696 416
spec 1671 305 291
+ 1413 368
= 1699 0
= 1452 1079
= 1413 1169
= 1699 1171
imp 751 1703
imp 1702 1704
= 1420 8
+ 1420 383
= 1707 11
imp 1176 1708
imp 1706 1709
all 1710
= 1680 8
+ 1680 20
= 1713 11
imp 212 1714
imp 1712 1715
all 1716
all 1717
spec 219 1452 291
spec 1718 305 1719
spec 1711 1079 1720
spec 1705 616 1721
mp 1701 1722 1480
mp 727 1723 890
subst 1700 1080 428 1167 1724
subst 1700 428 416 1078 1725
mp 1697 1698 1726
intro 1727
mp 1673 1695 1728
spec 1364 8 1396
mp 1353 1730 1405
mp 1448 1731 291
mp 1669 1729 1732
mp 1664 1665 1733
intro 1734
mp 1659 1660 1735
mp 195 1658 1736
= 143 1
imp 1738 95
all 1739
imp 1740 95
imp 1741 95
s 108
+ 1743 0
= 1744 8
imp 1745 95
all 1746
imp 1747 95
imp 1748 95
imp 1749 1654
spec 255 8 291
spec 1750 1 1751
= 221 142
imp 1753 95
all 1754
imp 1755 95
= 221 1743
imp 1757 95
all 1758
imp 1759 95
imp 1748 350
imp 1760 1761
spec 1451 9 1453
spec 1762 1 1763
= 1456 9
spec 1754 8 291
= 0 142
= 142 0
mp 587 1493 1054
mp 726 1769 920
subst 1459 1197 1079 1253 1770
spec 222 8 291
subst 1768 1456 1079 1771 1772
refl 9
law 1774
subst 1767 9 1079 1773 1775
subst 1459 1079 9 1776 1496
mp 1765 1766 1777
intro 1778
mp 1756 1764 1779
mp 1741 1780 291
mp 1433 1434 1781
intro 1782
mp 1742 1752 1783
mp 190 1737 1784
mp 1650 291 1785
intro 1786
gen 1787
mp 309 291 1788
intro 1789
dne 1790
intro 1791
mp 310 1792 1518
intro 1793
mp 304 1794 1526
intro 1795
mp 313 1796 1628
intro 1797
mp 314 1798 1638
intro 1799
mp 296 1800 1646
intro 1801
mp 286 1649 1802
intro 1803
mp 289 293 1804
intro 1805
gen 1806
intro 1807
* 232 8
+ 1809 123
* 231 1810
= 1811 0
* 265 0
+ 1813 267
* 231 232
* 1815 8
* 231 123
+ 1816 1817
= 1818 0
+ 76 267
* 108 8
+ 1821 1817
+ 1821 0
= 1822 1823
refl 1820
law 1825
subst 1824 267 8 291 1826
+ 70 1817
= 1818 1828
refl 1814
law 1830
subst 1829 265 20 291 1831
subst 1819 1820 242 1827 1832
* 123 232
* 0 1834
* 108 232
+ 1835 1836
= 0 1818
+ 1835 267
* 232 231
* 8 1840
+ 1841 1817
+ 1841 0
= 1842 1843
* 0 231
= 237 1845
spec 72 232 291
spec 1846 108 1847
refl 1839
law 1849
subst 1844 267 1836 1848 1850
+ 0 1817
= 1818 1852
= 1816 0
* 1834 0
* 1840 8
= 1856 0
* 0 232
* 123 1858
* 8 231
* 232 1860
= 1861 0
* 0 123
* 1863 232
* 8 232
* 1865 0
* 8 239
= 1866 1867
spec 92 0 291
spec 91 123 1869
spec 1868 232 1870
* 269 232
* 1809 231
= 1873 1845
= 239 1858
spec 72 123 291
spec 1875 0 1876
refl 1872
law 1878
subst 1874 269 1863 1877 1879
= 0 1873
* 1809 0
* 232 65
= 1882 1883
* 231 8
* 1885 0
* 231 65
= 1886 1887
all 1888
spec 92 123 291
spec 1889 0 1890
spec 1884 232 1891
subst 1881 1872 1859 1892 1879
subst 1862 1872 1864 1880 1893
subst 1862 1864 1835 1871 1894
* 123 239
* 232 1885
= 1897 239
spec 1846 0 1847
refl 1896
law 1900
subst 1898 239 1858 1899 1901
* 1840 0
* 232 237
= 1903 1904
spec 1889 232 1890
spec 1905 0 1906
subst 1857 1896 1859 1902 1907
subst 1857 1859 1835 1895 1908
= 1816 70
spec 1846 123 1847
refl 1813
law 1912
subst 1910 265 1834 1911 1913
subst 1854 1855 1835 1909 1914
subst 1853 1813 1835 1915 1831
subst 1819 1839 1837 1851 1916
subst 1838 1814 1837 1917 1831
+ 1863 108
* 232 1919
+ 1865 123
* 231 1921
= 1922 0
* 232 1863
+ 1924 267
* 231 1865
+ 1926 1817
= 1927 0
= 1927 1852
= 1926 0
* 0 265
* 8 1815
= 1932 65
refl 1931
law 1934
subst 1933 265 1834 1911 1935
* 1858 123
* 1860 0
* 8 237
= 1938 1939
spec 91 232 1869
spec 1940 123 1941
* 239 123
* 1885 232
= 1944 1858
refl 1943
law 1946
subst 1945 239 1858 1899 1947
= 0 1944
v n7
* 1950 8
* 1951 0
* 1950 65
= 1952 1953
all 1954
spec 92 232 291
spec 1955 0 1956
spec 1888 123 1957
subst 1949 1943 1924 1958 1947
subst 1930 1943 1937 1948 1959
subst 1930 1937 1931 1942 1960
subst 1930 1931 1835 1936 1961
refl 1925
law 1963
subst 1929 1924 1835 1962 1964
subst 1928 1839 1837 1851 1965
+ 1865 0
* 231 1967
+ 1926 237
= 1968 1969
* 1950 11
* 1950 0
+ 1951 1972
= 1971 1973
all 1974
spec 80 232 291
spec 1975 1863 1976
spec 1970 108 1977
subst 1923 1925 1837 1966 1978
= 1811 237
+ 0 123
= 1810 1981
refl 270
law 1983
subst 1982 269 1863 1877 1984
refl 271
law 1986
subst 1980 270 1919 1985 1987
subst 1812 1920 1837 1979 1988
subst 1812 1837 1814 1918 1989
subst 1812 1814 242 1833 1990
intro 1991
intro 1992
gen 1993
gen 1994
gen 1995
gen 1996
gen 1997
gen 1998
mp 280 1808 1999
intro 2000
* 123 108
= 2002 0
* 8 20
* 20 108
= 2005 76
refl 2004
law 2007
subst 2006 20 0 291 2008
* 0 108
= 2002 2010
refl 257
law 2012
subst 2011 108 8 291 2013
subst 2003 2004 65 2009 2014
intro 2015
intro 2016
gen 2017
gen 2018
gen 2019
gen 2020
mp 264 2001 2021
intro 2022
imp 170 95
spec 209 0 291
spec 208 8 2025
mp 2024 2026 291
mp 178 291 2027
intro 2028
dne 2029
intro 2030
gen 2031
gen 2032
mp 256 2023 2033
intro 2034
+ 1951 232
+ 1885 123
+ 2036 2037
= 2038 0
* 233 0
+ 2040 235
+ 1950 231
* 2042 8
+ 232 123
+ 2043 2044
= 2045 0
+ 76 235
+ 1821 2044
= 2048 1823
refl 2047
law 2050
subst 2049 235 8 291 2051
+ 70 2044
= 2045 2053
refl 2041
law 2055
subst 2054 233 20 291 2056
subst 2046 2047 242 2052 2057
+ 108 123
+ 1845 2059
+ 1858 2060
= 0 2045
+ 1858 1845
+ 2063 2059
* 8 1950
+ 1860 2065
+ 2066 0
+ 2065 0
+ 1860 2068
= 2067 2069
* 20 1950
+ 2071 8
+ 2072 0
+ 2071 11
= 2073 2074
all 2075
spec 26 1858 291
spec 2076 1845 2077
spec 2070 2059 2078
+ 2063 235
+ 2066 2044
= 2081 2067
+ 232 0
+ 0 232
= 2083 2084
spec 18 123 291
spec 2085 108 2086
refl 2080
law 2088
subst 2082 235 2059 2087 2089
+ 0 2044
= 2045 2091
= 2043 0
+ 232 231
* 2094 0
+ 231 1950
* 2096 8
= 2097 0
+ 239 237
+ 1885 1951
= 2100 0
+ 1858 237
+ 1860 1951
+ 1860 0
= 2103 2104
* 0 1950
= 1972 2106
spec 72 231 291
spec 2107 0 2108
refl 2102
law 2110
subst 2105 237 1845 2109 2111
+ 0 1951
= 2100 2113
refl 2099
law 2115
subst 2114 239 1858 1899 2116
subst 2101 2102 2063 2112 2117
* 2096 0
+ 237 1972
= 2119 2120
+ 1950 8
* 2122 0
+ 1972 65
= 2123 2124
all 2125
spec 86 232 291
spec 2126 231 2127
spec 2121 0 2128
subst 2098 2099 2063 2118 2129
= 2043 70
+ 1950 0
+ 0 1950
= 2132 2133
spec 18 231 291
spec 2134 232 2135
refl 2040
law 2137
subst 2131 233 2094 2136 2138
subst 2093 2095 2063 2130 2139
subst 2092 2040 2063 2140 2056
subst 2046 2080 2064 2090 2141
subst 2046 2064 2061 2079 2142
subst 2062 2041 2061 2143 2056
+ 1845 123
+ 1858 108
+ 2145 2146
+ 2065 232
+ 1860 123
+ 2148 2149
= 2150 0
+ 1858 2059
+ 1845 2152
+ 2065 2104
= 2154 2069
v n8
* 20 2156
+ 2157 11
+ 2157 0
+ 8 2159
= 2158 2160
all 2161
spec 37 1845 291
spec 2162 1858 2163
spec 2155 2059 2164
+ 123 2146
+ 1845 2166
+ 232 2149
+ 2065 2168
= 2169 2068
= 2168 0
+ 1858 235
+ 1860 2044
= 2173 2104
refl 2172
law 2175
subst 2174 235 2059 2087 2176
+ 232 2104
+ 1860 2083
= 2178 2179
+ 231 11
+ 231 0
+ 8 2182
= 2181 2183
all 2184
spec 37 123 291
spec 2185 1858 2186
spec 2180 108 2187
subst 2171 2172 2152 2177 2188
refl 2167
law 2190
subst 2170 2166 2152 2189 2191
+ 2148 0
+ 2065 2083
= 2193 2194
+ 2157 8
+ 2196 0
= 2197 2158
all 2198
spec 26 1845 291
spec 2199 123 2200
spec 2195 2146 2201
subst 2151 2167 2153 2192 2202
subst 2151 2153 2061 2165 2203
+ 2145 240
+ 2148 2037
= 2206 2193
= 2037 1981
refl 240
law 2209
subst 2208 239 1858 1899 2210
refl 2205
law 2212
subst 2207 240 2146 2211 2213
+ 0 2037
= 2038 2215
= 2036 2084
refl 238
law 2218
subst 2217 237 1845 2109 2219
refl 241
law 2221
subst 2216 238 2145 2220 2222
subst 2039 2205 2147 2214 2223
subst 2039 2147 2061 2204 2224
subst 2039 2061 2041 2144 2225
subst 2039 2041 242 2058 2226
intro 2227
intro 2228
gen 2229
gen 2230
gen 2231
gen 2232
gen 2233
gen 2234
gen 2235
mp 252 2035 2236
intro 2237
+ 456 8
= 0 2239
= 2239 0
spec 6 0 291
= 2239 16
spec 55 20 291
refl 225
law 2245
subst 2243 224 1 2244 2246
subst 2241 5 0 2242 2247
subst 2240 225 0 2248 2246
subst 212 0 225 2249 291
intro 2250
gen 2251
gen 2252
gen 2253
mp 230 2238 2254
intro 2255
= 9 0
+ 0 57
spec 18 0 291
spec 17 57 2259
+ 8 57
= 0 2261
= 2261 0
s 2
s 900
= 2265 159
refl 2264
law 2267
subst 2266 2 0 864 2268
addS 0 1
law 2270
subst 2263 2264 159 2269 2271
refl 2258
law 2273
subst 2262 2258 159 2272 2274
subst 2257 2258 221 2260 2275
gen 2276
mp 223 2256 2277
intro 2278
= 235 0
+ 8 20
+ 20 108
= 2282 28
refl 2281
law 2284
subst 2283 20 0 291 2285
+ 0 108
= 235 2287
refl 213
law 2289
subst 2288 108 8 291 2290
subst 2280 2281 11 2286 2291
intro 2292
intro 2293
gen 2294
gen 2295
gen 2296
gen 2297
mp 220 2279 2298
intro 2299
imp 200 95
spec 181 0 291
spec 180 8 2302
imp 117 95
imp 2304 1654
spec 172 8 291
spec 2305 0 2306
mp 166 2307 291
mp 170 2303 2308
imp 212 117
spec 106 8 291
spec 2310 0 2311
refl 0
law 2313
subst 200 0 8 291 2314
mp 100 2312 2315
mp 104 291 2316
intro 2317
mp 2301 2309 2318
intro 2319
gen 2320
gen 2321
mp 210 2300 2322
intro 2323
mp 191 291 291
intro 2325
intro 2326
mp 198 291 2327
intro 2328
dne 2329
spec 98 8 291
mp 190 2330 2331
= 0 315
refl 5
law 2334
subst 2333 5 0 2242 2335
subst 100 5 8 2332 2336
intro 2337
gen 2338
gen 2339
mp 203 2324 2340
intro 2341
= 143 20
imp 2343 95
all 2344
imp 2345 95
spec 155 8 291
= 1744 20
imp 2348 95
all 2349
imp 2350 95
imp 104 1748
imp 2351 2352
s 123
+ 2354 0
= 2355 20
imp 2356 95
all 2357
imp 2358 95
= 2355 8
imp 2360 95
all 2361
imp 2362 95
imp 104 2363
imp 2359 2364
all 2365
spec 121 9 291
spec 2366 0 2367
spec 2353 8 2368
imp 212 95
imp 2370 1748
imp 117 2371
spec 181 8 291
spec 2372 0 2373
mp 104 2374 291
mp 174 2375 291
mp 178 2369 2376
mp 170 2377 291
mp 2346 2347 2378
intro 2379
dne 2380
intro 2381
intro 2382
gen 2383
gen 2384
mp 186 2342 2385
intro 2386
spec 164 0 291
mp 158 2388 291
= 2355 108
imp 2390 95
all 2391
imp 2392 95
spec 2391 0 291
+ 2354 8
= 2395 0
= 0 108
= 0 129
refl 131
law 2399
subst 2398 131 20 291 2400
refl 20
law 2402
subst 2397 20 131 2401 2403
= 2395 124
= 0 20
refl 8
law 2407
subst 2406 8 159 291 2408
+ 57 2287
+ 108 159
+ 123 9
= 0 2412
= 2412 0
+ 108 221
+ 123 1456
= 2416 0
+ 57 109
+ 123 8
+ 57 2419
= 2420 221
= 124 1981
spec 18 108 291
spec 2422 0 2423
refl 2418
law 2425
subst 2421 109 2287 2424 2426
+ 123 221
+ 57 124
= 2428 2429
+ 232 11
+ 8 2083
= 2431 2432
all 2433
spec 37 108 291
spec 2434 57 2435
spec 2430 0 2436
subst 2417 2418 2410 2427 2437
= 2412 124
refl 2411
law 2440
subst 2439 159 221 2276 2441
subst 2414 2415 2410 2438 2442
subst 2413 2411 2410 2443 2441
+ 994 0
+ 57 123
+ 2446 8
= 2447 0
+ 2446 0
= 2449 2429
+ 1456 0
+ 57 11
= 2451 2452
all 2453
spec 26 57 291
spec 2454 108 2455
spec 2450 0 2456
subst 2448 2418 2410 2427 2457
= 2395 16
= 2354 0
+ 108 57
spec 2422 57 2423
+ 123 57
= 0 2463
= 2463 0
+ 108 1
s 2466
+ 123 1
s 2468
= 2469 159
add0 108
law 2471
refl 2467
law 2473
subst 2470 2466 108 2472 2474
addS 108 1
law 2476
subst 2465 2467 1743 2475 2477
refl 2461
law 2479
subst 2464 2461 1743 2478 2480
subst 2460 2461 994 2462 2481
refl 1744
law 2483
subst 2459 1743 994 2482 2484
subst 2396 2445 2410 2458 2485
subst 2396 2410 2411 2444 2486
subst 2405 159 8 2409 2487
subst 2396 131 20 2404 2488
mp 2348 2394 2489
intro 2490
mp 2393 291 2491
intro 2492
gen 2493
mp 162 2389 2494
intro 2495
dne 2496
mp 2351 291 2497
intro 2498
= 108 109
subst 200 0 1 291 2314
= 0 2466
+ 20 1
add0 20
law 2504
refl 2503
law 2506
subst 2502 2503 20 2505 2507
subst 2500 1 0 2501 2508
subst 735 28 8 291 2509
mp 40 291 2510
intro 2511
dne 2512
mp 2351 291 2513
intro 2514
mp 158 2499 2515
intro 2516
dne 2517
mp 2351 291 2518
intro 2519
gen 2520
mp 103 291 2521
intro 2522
dne 2523
intro 2524
intro 2525
gen 2526
gen 2527
mp 182 2387 2528
intro 2529
= 11 142
imp 2531 95
all 2532
imp 2533 95
imp 253 2534
all 2535
imp 172 2536
all 2537
imp 98 95
imp 2539 355
all 2540
ind 172
spec 98 0 291
mp 98 291 2543
intro 2544
dne 2545
intro 2546
gen 2547
mp 2541 2542 2548
= 28 1743
imp 2550 95
all 2551
imp 2552 95
= 11 2354
imp 2554 95
all 2555
imp 2556 95
spec 149 0 291
spec 148 20 2558
= 124 8
imp 2560 95
all 2561
imp 2562 95
imp 2563 95
= 11 123
imp 2565 95
all 2566
imp 2567 95
imp 2564 2568
spec 2569 0 291
= 2355 9
imp 2571 95
all 2572
imp 2573 95
imp 2563 2574
spec 149 20 291
spec 2575 0 2576
mp 117 2577 291
subst 2363 159 8 2409 2578
mp 2351 291 2579
intro 2580
mp 2304 2570 2581
mp 1654 2559 2582
subst 2557 159 8 2409 2583
mp 2553 291 2584
intro 2585
gen 2586
mp 162 2389 2587
intro 2588
dne 2589
mp 2534 291 2590
intro 2591
= 11 1743
imp 2593 95
all 2594
imp 2595 95
spec 98 9 291
subst 2596 1 0 2501 2597
mp 2534 291 2598
intro 2599
mp 158 2592 2600
intro 2601
dne 2602
intro 2603
gen 2604
intro 2605
gen 2606
mp 2538 2549 2607
mp 173 2530 2608
intro 2609
= 159 1
imp 2611 95
= 9 159
imp 2613 95
all 2614
imp 2615 95
imp 2612 2616
imp 164 2617
all 2618
imp 1061 95
= 1 159
imp 2621 95
all 2622
imp 2623 95
imp 2620 2624
ind 164
mp 1061 291 1067
intro 2627
dne 2628
intro 2629
mp 2625 2626 2630
= 159 159
spec 2614 0 291
refl 159
law 2634
mp 2632 2633 2635
intro 2636
intro 2637
intro 2638
gen 2639
mp 2619 2631 2640
mp 165 2610 2641
intro 2642
nz 0
law 2644
+ 8 159
= 2646 900
+ 0 9
= 2648 2
= 9 1
imp 2649 2650
+ 0 142
= 2652 16
= 142 8
imp 2653 2654
all 2655
spec 49 159 291
spec 2656 1 2657
spec 2651 8 2658
+ 20 9
= 2660 0
+ 142 8
= 2662 0
= 0 2503
refl 900
law 2665
subst 2664 900 8 902 2666
subst 2663 8 900 2667 291
+ 57 16
= 0 2662
+ 1024 8
= 2671 0
+ 57 21
= 2673 221
= 28 45
spec 18 8 291
spec 2675 0 2676
refl 2452
law 2678
subst 2674 11 16 2677 2679
+ 1024 0
+ 57 28
= 2681 2682
spec 2454 8 2455
spec 2683 0 2684
subst 2672 2452 2669 2680 2685
= 2662 16
spec 2675 57 2676
+ 20 57
= 0 2689
= 2689 0
s 2503
= 2692 159
refl 2265
law 2694
subst 2693 900 8 902 2695
addS 8 1
law 2697
subst 2691 2265 9 2696 2698
refl 2261
law 2700
subst 2690 2261 9 2699 2701
subst 1768 2261 1456 2688 2702
refl 10
law 2704
subst 2687 9 1456 2703 2705
subst 2663 2451 2669 2686 2706
subst 2670 10 2669 2707 2705
+ 8 221
+ 20 1456
= 2710 0
+ 20 221
= 2712 2682
+ 108 11
+ 8 109
= 2714 2715
all 2716
spec 37 8 291
spec 2717 57 2718
spec 2713 0 2719
subst 2711 2452 2669 2680 2720
= 2660 28
refl 2646
law 2723
subst 2722 159 221 2276 2724
subst 2661 2709 2669 2721 2725
subst 2661 2669 10 2708 2726
subst 2661 10 900 2668 2727
mp 2647 2659 2728
mp 2611 2645 2729
mp 95 291 2730
intro 2731
gen 2732
mp 153 291 2733
intro 2734
dne 2735
intro 2736
gen 2737
mp 156 2643 2738
intro 2739
= 1744 142
imp 2741 95
all 2742
imp 2743 95
spec 2742 0 291
+ 1743 8
= 2746 159
= 0 131
refl 28
law 2749
subst 2748 28 8 291 2750
subst 2406 8 28 2751 2408
= 2746 0
+ 57 45
s 28
s 131
= 0 2756
= 2756 0
+ 45 57
+ 8 108
+ 2760 57
= 2761 0
+ 0 1024
= 2709 2452
spec 37 0 291
spec 36 57 2765
spec 2764 20 2766
+ 0 2689
+ 8 2461
= 2769 11
= 109 2287
spec 18 20 291
spec 2771 57 2772
refl 2768
law 2774
subst 2770 2689 1024 2773 2775
+ 2760 0
= 2777 2715
spec 26 0 291
spec 25 20 2779
spec 2778 57 2780
subst 2762 2768 2763 2776 2781
subst 2762 2763 2754 2767 2782
s 45
= 0 2761
+ 45 1
s 2786
+ 2760 1
s 2788
= 2789 159
add0 45
law 2791
refl 2787
law 2793
subst 2790 2786 45 2792 2794
addS 45 1
law 2796
subst 2762 2787 2784 2795 2797
refl 2759
law 2799
subst 2785 2759 2784 2798 2800
= 2756 159
spec 2771 0 2772
refl 2755
law 2804
subst 2802 28 45 2803 2805
subst 2758 2784 2759 2801 2806
subst 2758 2759 2754 2783 2807
subst 2757 2755 2754 2808 2805
+ 994 8
= 2810 0
+ 57 131
= 2812 221
refl 2682
law 2814
subst 2813 28 45 2803 2815
= 2445 2418
spec 2454 20 2455
spec 2817 0 2818
subst 2811 2682 2754 2816 2819
= 2746 16
= 1743 0
= 0 2461
= 2461 0
= 2467 159
refl 2692
law 2826
subst 2825 2503 20 2505 2827
addS 20 1
law 2829
subst 2824 2692 142 2828 2830
refl 2689
law 2832
subst 2823 2689 142 2831 2833
subst 2822 2689 1024 2773 2834
refl 143
law 2836
subst 2821 142 1024 2835 2837
subst 2753 2681 2754 2820 2838
subst 2753 2754 2755 2809 2839
subst 2747 28 8 2752 2840
mp 144 2745 2841
intro 2842
mp 2744 291 2843
intro 2844
gen 2845
mp 103 291 2846
intro 2847
dne 2848
intro 2849
gen 2850
gen 2851
mp 150 2740 2852
intro 2853
+ 232 108
+ 2855 0
= 2856 129
imp 2857 95
all 2858
imp 2859 95
+ 231 123
+ 2861 0
= 2862 2855
imp 2863 95
all 2864
imp 2865 95
+ 2855 11
= 2867 129
spec 2864 11 291
+ 2861 21
= 2870 2287
+ 232 8
= 0 232
+ 231 20
= 0 2874
refl 2872
law 2876
subst 2875 2872 123 291 2877
refl 123
law 2879
subst 2873 123 2872 2878 2880
+ 2874 0
= 2870 2882
= 0 2419
refl 109
law 2885
subst 2884 109 20 291 2886
subst 2397 20 109 2887 2403
= 2870 0
+ 108 232
+ 8 2890
+ 0 2891
+ 2872 109
+ 2874 2419
= 0 2894
= 2894 0
+ 8 232
+ 2897 2287
+ 20 231
+ 8 123
+ 2899 2900
= 2901 0
+ 0 2890
+ 8 2903
spec 2717 0 2718
spec 35 2890 2905
+ 232 2287
+ 8 2907
+ 231 2900
+ 20 2909
= 2910 28
= 2909 0
+ 0 2855
+ 8 2861
= 2914 11
+ 0 231
= 2182 2916
spec 18 232 291
spec 2917 108 2918
refl 2913
law 2920
subst 2915 2855 2890 2919 2921
+ 1950 11
+ 8 2132
= 2923 2924
all 2925
spec 37 232 291
spec 2926 0 2927
spec 2184 108 2928
subst 2912 2913 2903 2922 2929
refl 2908
law 2931
subst 2911 2907 2903 2930 2932
+ 2899 0
+ 20 2182
= 2934 2935
+ 131 0
= 2937 2714
all 2938
spec 26 8 291
spec 2939 232 2940
spec 2936 2287 2941
subst 2902 2908 2904 2933 2942
subst 2902 2904 2892 2906 2943
+ 2897 109
+ 2899 2419
= 2946 2934
refl 2945
law 2948
subst 2947 109 2287 2424 2949
+ 0 2419
= 2894 2951
spec 2917 8 2918
refl 2893
law 2954
subst 2952 2872 2897 2953 2955
subst 2896 2945 2898 2950 2956
subst 2896 2898 2892 2944 2957
subst 2895 2893 2892 2958 2955
+ 2890 16
+ 123 231
+ 2961 2281
= 2962 0
+ 0 2897
+ 108 2964
+ 8 2899
+ 123 2966
= 2967 0
+ 108 2897
+ 0 2969
+ 123 2899
+ 8 2971
= 2972 11
+ 123 28
+ 20 124
= 2974 2975
spec 2434 8 2435
spec 2976 232 2977
refl 2970
law 2979
subst 2973 2969 2891 2978 2980
+ 123 11
+ 8 124
= 2982 2983
spec 2434 0 2435
spec 2984 2897 2985
subst 2968 2970 2892 2981 2986
+ 232 16
+ 108 2988
+ 231 2281
+ 123 2990
= 2991 124
= 2990 0
+ 0 2872
+ 8 2874
= 2995 11
refl 2994
law 2997
subst 2996 2872 2897 2953 2998
spec 2184 8 2928
subst 2993 2994 2964 2999 3000
refl 2989
law 3002
subst 2992 2988 2964 3001 3003
+ 2961 0
+ 123 2182
= 3005 3006
+ 2872 0
= 3008 2431
all 3009
spec 26 108 291
spec 3010 232 3011
spec 3007 16 3012
subst 2963 2989 2965 3004 3013
subst 2963 2965 2892 2987 3014
+ 2890 11
+ 2961 21
= 3017 3005
refl 3016
law 3019
subst 3018 11 16 2677 3020
+ 0 21
= 2870 3022
refl 2867
law 3024
subst 3023 2855 2890 2919 3025
subst 2889 3016 2960 3021 3026
subst 2889 2960 2892 3015 3027
subst 2889 2892 2893 2959 3028
subst 2883 109 20 2888 3029
subst 2871 2872 123 2881 3030
mp 2868 2869 3031
intro 3032
mp 2866 291 3033
intro 3034
gen 3035
mp 112 291 3036
intro 3037
dne 3038
mp 2860 291 3039
intro 3040
gen 3041
mp 127 291 3042
intro 3043
dne 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
gen 3050
mp 141 2854 3051
intro 3052
= 124 20
imp 3054 95
all 3055
imp 3056 95
= 2083 108
imp 3058 95
all 3059
imp 3060 95
= 2982 20
spec 3059 11 291
+ 232 21
= 3064 0
= 3064 16
= 0 123
+ 232 20
= 0 3068
refl 2419
law 3070
subst 3069 2419 108 291 3071
refl 108
law 3073
subst 3067 108 2419 3072 3074
+ 0 2900
+ 2419 0
+ 3068 8
= 0 3078
= 3078 0
+ 2900 0
+ 20 232
+ 3082 8
= 3083 0
+ 8 1981
spec 35 123 2905
+ 20 2872
= 3087 28
spec 2085 0 2086
refl 2983
law 3090
subst 3088 124 1981 3089 3091
+ 3082 0
+ 20 2083
= 3093 3094
spec 2939 123 2940
spec 3095 0 3096
subst 3084 2983 3085 3092 3097
subst 3084 3085 3076 3086 3098
= 3078 16
spec 2085 8 2086
refl 3077
law 3102
subst 3100 2419 2900 3101 3103
subst 3080 3081 3076 3099 3104
subst 3079 3077 3076 3105 3103
+ 123 16
+ 232 2281
= 3108 0
+ 8 3068
= 3110 11
refl 2951
law 3112
subst 3111 2419 2900 3101 3113
spec 2185 0 2186
spec 2433 8 3115
subst 3109 2951 3076 3114 3116
= 3064 2083
refl 2982
law 3119
subst 3118 11 16 2677 3120
subst 3065 3107 3076 3117 3121
subst 3065 3076 3077 3106 3122
subst 3066 2419 108 3075 3123
subst 3065 109 20 2888 3124
mp 3062 3063 3125
intro 3126
mp 3061 291 3127
intro 3128
gen 3129
mp 112 291 3130
intro 3131
dne 3132
mp 3057 291 3133
intro 3134
gen 3135
mp 112 291 3136
intro 3137
dne 3138
intro 3139
intro 3140
gen 3141
gen 3142
gen 3143
mp 122 3053 3144
intro 3145
= 900 0
spec 102 1 291
= 2503 0
subst 3149 8 0 291 902
mp 3147 3148 3150
intro 3151
intro 3152
gen 3153
gen 3154
mp 107 3146 3155
intro 3156
spec 96 0 291
mp 6 3158 2242
intro 3159
gen 3160
mp 99 3157 3161
intro 3162
* 75 159
* 8 159
* 20 3165
= 3164 3166
imp 90 3167
all 3168
* 65 1
* 8 51
= 3170 3171
ind 90
* 75 1
= 3174 0
* 8 1
* 20 1
= 3177 76
= 0 3176
mul0 0
law 3180
refl 51
law 3182
subst 3179 51 1 3181 3183
refl 3176
law 3185
subst 3178 1 51 3184 3186
= 0 3177
mul0 8
law 3189
subst 3188 3176 1 3190 3186
subst 1014 3176 3171 3187 3191
mul0 65
law 3193
subst 3175 1 3171 3192 3194
mp 3172 3173 3195
* 257 9
= 3197 0
+ 88 75
* 257 8
+ 3200 257
= 3201 0
+ 89 75
* 108 75
+ 3204 257
= 3205 0
+ 65 8
* 20 3207
+ 75 20
* 108 3209
* 108 0
= 3210 3211
* 20 9
= 0 3213
mulS 8 0
law 3215
refl 3165
law 3217
subst 3214 3165 3207 3216 3218
refl 3208
law 3220
subst 3212 3207 3165 3219 3221
= 0 3210
+ 75 0
* 108 3224
+ 3204 3211
= 3225 3226
* 123 11
* 123 8
+ 3229 269
= 3228 3230
all 3231
spec 80 20 291
spec 3232 65 3233
spec 3227 8 3234
subst 3223 3208 3203 3235 3221
subst 3206 3208 3166 3222 3236
+ 0 257
= 3201 3238
refl 3199
law 3240
subst 3239 88 89 291 3241
subst 3202 3203 3166 3237 3242
mulS 75 0
law 3244
subst 3198 3199 3166 3243 3245
intro 3246
gen 3247
mp 3169 3196 3248
gen 3249
gen 3250
mp 93 3163 3251
intro 3252
* 213 8
= 3254 0
* 0 21
* 8 213
= 3257 0
* 0 20
+ 3259 70
* 8 108
+ 3261 2004
= 3262 0
+ 76 70
+ 1821 2004
= 3265 1823
spec 72 0 291
spec 71 8 3267
refl 3264
law 3269
subst 3266 70 65 3268 3270
+ 0 2004
= 3262 3272
spec 71 20 3267
refl 3260
law 3275
subst 3273 3259 76 3274 3276
subst 3263 3264 83 3271 3277
* 8 109
+ 3261 65
= 3279 3280
spec 80 0 291
spec 79 20 3282
spec 3281 8 3283
subst 3258 3260 83 3278 3284
* 213 0
* 0 213
= 3286 3287
spec 72 21 291
spec 3288 0 3289
subst 3255 3256 83 3285 3290
gen 3291
gen 3292
gen 3293
mp 87 3253 3294
intro 3295
* 20 2646
* 20 159
+ 75 3298
= 3297 3299
imp 78 3300
all 3301
* 8 2
+ 65 3176
= 3303 3304
ind 78
* 20 900
= 3307 0
= 75 0
+ 65 1
+ 75 1
= 3311 3224
refl 3310
law 3313
subst 3312 1 3176 3191 3314
= 0 3311
add0 65
law 3317
subst 3316 3310 65 3318 3314
subst 3309 3310 3304 3315 3319
= 3307 76
refl 3303
law 3322
subst 3321 2 0 864 3323
subst 3308 65 3304 3320 3324
mp 3305 3306 3325
* 108 2660
= 3327 0
* 20 12
s 21
* 108 3330
= 3331 0
+ 74 20
* 108 21
+ 3334 108
= 3335 0
+ 77 20
+ 257 1821
+ 3338 108
= 3339 0
+ 76 20
+ 75 3341
+ 1821 108
+ 257 3343
+ 257 0
= 3344 3345
* 108 9
= 0 3347
mulS 20 0
law 3349
refl 3298
law 3351
subst 3348 3298 3341 3350 3352
refl 3342
law 3354
subst 3346 3341 3298 3353 3355
+ 3338 0
+ 257 1823
= 3357 3358
+ 2002 8
+ 3360 0
+ 2002 11
= 3361 3362
all 3363
spec 26 75 291
spec 3364 76 3365
spec 3359 20 3366
subst 3340 3342 3299 3356 3367
= 3335 2287
refl 3333
law 3370
subst 3369 74 77 291 3371
subst 3336 3337 3299 3368 3372
mulS 20 11
law 3374
subst 3332 3333 3299 3373 3375
= 3327 3211
addS 8 0
law 3378
refl 3297
law 3380
subst 3377 2646 12 3379 3381
subst 3328 3329 3299 3376 3382
intro 3383
gen 3384
mp 3302 3326 3385
gen 3386
gen 3387
mp 81 3296 3388
intro 3389
* 159 8
= 3165 3391
imp 71 3392
all 3393
= 51 54
ind 71
= 3176 0
= 0 433
refl 54
law 3399
subst 3398 54 1 914 3400
subst 3397 1 54 3401 3181
mp 3395 3396 3402
= 3213 0
= 3209 0
+ 70 8
* 9 20
= 0 3407
spec 68 0 291
spec 67 8 3409
refl 3391
law 3411
subst 3408 3391 3406 3410 3412
= 3209 45
refl 3207
law 3415
subst 3414 65 70 291 3416
subst 3405 3406 3391 3413 3417
subst 3404 3207 3391 3418 3216
intro 3419
gen 3420
mp 3394 3403 3421
gen 3422
mp 73 3390 3423
intro 3424
* 9 159
+ 3165 159
= 3426 3427
imp 67 3428
all 3429
* 159 1
+ 51 1
= 3431 3432
ind 67
* 9 1
= 3435 0
+ 3176 1
= 0 3437
add0 51
law 3439
refl 3432
law 3441
subst 3438 3432 51 3440 3442
subst 1014 51 3432 3443 3184
mul0 159
law 3445
subst 3436 1 3432 3444 3446
mp 3433 3434 3447
* 142 9
= 3449 0
+ 64 9
* 142 8
+ 3452 142
= 3453 0
+ 66 9
+ 75 8
+ 3456 142
= 3457 0
+ 66 8
s 3459
+ 3456 20
s 3461
= 3462 0
+ 3207 0
s 3464
+ 3209 8
s 3466
= 3467 0
+ 3207 159
+ 3209 9
= 3470 2648
refl 3469
law 3472
subst 3471 3207 3165 3219 3473
= 0 3470
addS 3207 0
law 3476
subst 3475 3469 3465 3477 3473
subst 3468 3469 3427 3474 3478
= 3462 159
+ 3456 0
+ 3224 8
= 3481 3482
+ 257 8
+ 3484 0
+ 3345 8
= 3485 3486
all 3487
spec 32 65 291
spec 3488 0 3489
spec 3483 8 3490
refl 3460
law 3492
subst 3480 3459 3464 3491 3493
subst 3463 3465 3427 3479 3494
addS 66 8
law 3496
subst 3458 3460 3427 3495 3497
= 3453 2652
refl 3451
law 3500
subst 3499 64 66 291 3501
subst 3454 3455 3427 3498 3502
mulS 9 0
law 3504
subst 3450 3451 3427 3503 3505
intro 3506
gen 3507
mp 3430 3448 3508
gen 3509
mp 69 3425 3510
intro 3511
* 57 159
= 3513 159
imp 62 3514
all 3515
* 57 1
= 3517 1
ind 62
mul0 57
law 3520
mp 3518 3519 3521
* 57 9
= 3523 0
= 427 0
s 528
s 431
= 3527 0
s 61
s 426
= 3530 159
refl 3529
law 3532
subst 3531 61 0 291 3533
= 3527 159
add0 61
law 3536
refl 3526
law 3538
subst 3535 528 61 3537 3539
subst 3528 3529 159 3534 3540
addS 61 1
law 3542
subst 3525 3526 159 3541 3543
mulS 57 0
law 3545
subst 3524 531 159 3544 3546
intro 3547
gen 3548
mp 3516 3522 3549
mp 63 3512 3550
intro 3551
* 8 57
= 3553 0
+ 51 0
+ 3176 8
= 3556 0
= 3556 16
refl 3555
law 3559
subst 3558 51 1 3181 3560
subst 3557 5 0 2242 3561
mulS 0 1
law 3563
subst 3554 3555 0 3562 3564
gen 3565
mp 60 3552 3566
intro 3567
* 1 159
= 3569 1
imp 55 3570
all 3571
* 1 1
= 3573 1
ind 55
mul0 1
law 3576
mp 3574 3575 3577
* 1 9
= 3579 0
= 615 0
add0 54
law 3582
subst 3581 54 1 291 3583
mulS 1 0
law 3585
subst 3580 671 1 3584 3586
intro 3587
gen 3588
mp 3572 3578 3589
mp 56 3568 3590
intro 3591
gen 3181
mp 53 3592 3593
intro 3594
= 109 28
= 108 20
imp 3596 3597
= 124 11
= 123 8
imp 3599 3600
all 3601
spec 43 20 291
spec 3602 8 3603
spec 3598 0 3604
= 131 0
= 2760 0
spec 17 8 2259
subst 3607 16 11 3608 291
subst 3606 45 11 3609 2803
mp 39 3605 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 50 3595 3615
intro 3616
+ 20 159
= 3618 2646
imp 3619 40
imp 41 3620
all 3621
= 900 2
imp 3623 100
ind 41
subst 3149 2 0 864 291
subst 212 900 0 3626 2667
intro 3627
mp 3624 3625 3628
= 2755 12
inj 28 11
law 3631
+ 108 9
= 3633 0
subst 3634 2646 12 3379 291
= 0 3633
addS 20 0
law 3637
refl 3618
law 3639
subst 3636 3618 2755 3638 3640
subst 2758 3618 12 3635 3641
mp 3630 3632 3642
mp 39 291 3643
intro 3644
intro 3645
gen 3646
mp 3622 3629 3647
gen 3648
gen 3649
mp 44 3617 3650
intro 3651
+ 108 21
= 3653 0
+ 213 8
= 3655 0
+ 2281 0
+ 2282 0
+ 20 109
= 3658 3659
spec 2939 20 2940
spec 3660 0 3661
= 3655 16
spec 2771 8 2772
refl 22
law 3665
subst 3663 21 2281 3664 3666
subst 3656 3657 34 3662 3667
= 0 3655
+ 213 0
+ 108 28
= 3670 3671
= 3077 2982
all 3673
spec 26 20 291
spec 3674 8 3675
spec 3672 0 3676
subst 3669 22 23 3677 3666
subst 3654 22 34 3668 3678
gen 3679
gen 3680
gen 3681
mp 38 3652 3682
intro 3683
+ 20 16
+ 131 20
= 0 3686
spec 3674 0 3675
spec 2938 8 3688
refl 29
law 3690
subst 3687 29 3685 3689 3691
= 3653 109
refl 23
law 3694
subst 3693 11 16 2677 3695
subst 3654 3685 29 3692 3696
subst 3656 23 29 3697 3677
gen 3698
gen 3699
gen 3700
mp 33 3684 3701
intro 3702
+ 21 159
+ 20 2646
= 3704 3705
imp 24 3706
all 3707
+ 11 1
+ 8 2
= 3709 3710
ind 24
+ 21 1
= 3713 0
= 21 28
= 0 900
refl 2
law 3717
subst 3716 2 0 864 3718
refl 11
law 3720
subst 3715 0 2 3719 3721
add0 11
law 3723
subst 3714 11 3710 3722 3724
mp 3711 3712 3725
+ 213 9
= 3727 0
s 22
s 3655
= 3730 0
s 23
s 3653
= 3733 0
+ 20 12
+ 108 3330
= 3736 109
= 0 2660
subst 3738 2646 12 3379 2724
refl 3735
law 3740
subst 3737 12 2646 3739 3741
= 0 3736
addS 20 11
law 3744
subst 3743 3735 3732 3745 3741
subst 3734 3735 3705 3742 3746
= 3730 159
refl 3729
law 3749
subst 3748 22 23 291 3750
subst 3731 3732 3705 3747 3751
addS 21 0
law 3753
subst 3728 3729 3705 3752 3754
intro 3755
gen 3756
mp 3708 3726 3757
gen 3758
gen 3759
mp 27 3703 3760
intro 3761
+ 159 8
= 2646 3763
imp 17 3764
all 3765
= 2 5
ind 17
subst 3147 0 5 2336 864
mp 3767 3768 3769
= 3330 0
s 16
+ 9 20
= 0 3773
spec 14 0 291
spec 13 8 3775
refl 3763
law 3777
subst 3774 3763 3772 3776 3778
= 3330 159
refl 12
law 3781
subst 3780 11 16 291 3782
subst 3771 3772 3763 3779 3783
subst 2661 12 3763 3784 3379
intro 3785
gen 3786
mp 3766 3770 3787
gen 3788
mp 19 3762 3789
intro 3790
+ 9 159
s 2646
= 3792 3793
imp 13 3794
all 3795
+ 159 1
= 3797 2264
ind 13
+ 9 1
= 3800 0
subst 2613 0 2 3719 2635
add0 159
law 3803
subst 3801 159 2264 3802 3804
mp 3798 3799 3805
+ 142 9
= 3807 0
s 10
s 2662
= 3810 0
s 12
s 3330
= 3813 159
refl 3812
law 3815
subst 3814 12 2646 3739 3816
= 3810 159
refl 3809
law 3819
subst 3818 10 12 291 3820
subst 3811 3812 3793 3817 3821
addS 9 0
law 3823
subst 3808 3809 3793 3822 3824
intro 3825
gen 3826
mp 3796 3806 3827
gen 3828
mp 15 3791 3829
intro 3830
+ 1 159
= 3832 159
imp 6 3833
all 3834
ind 6
mp 670 3836 870
+ 1 9
= 3838 0
s 5
= 1452 159
refl 3840
law 3842
subst 3841 5 0 291 3843
addS 1 0
law 3845
subst 3839 3840 159 3844 3846
intro 3847
gen 3848
mp 3835 3837 3849
mp 7 3831 3850
intro 3851
gen 864
mp 4 3852 3853"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0))))) → (n0 = 0))) :=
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
