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
= 4 2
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
= 21 2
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
= 4 0
imp 32 33
all 34"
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
= 5 98
imp 265 266
= 193 98
imp 268 80
all 269
imp 270 80
= 146 98
imp 272 80
all 273
imp 274 80
* 98 1
+ 276 17
= 277 113
imp 278 80
all 279
imp 280 80
imp 281 80
imp 275 282
imp 283 80
imp 271 284
imp 285 80
imp 267 286
imp 287 80
= 1 98
imp 265 289
= 7 98
imp 291 80
all 292
imp 293 80
+ 276 5
= 295 113
imp 296 80
all 297
imp 298 80
imp 299 80
imp 294 300
imp 301 80
imp 271 302
imp 303 80
imp 290 304
imp 305 80
imp 306 90
imp 288 307
all 308
all 309
all 310
all 311
+ 66 1
= 313 98
imp 314 80
imp 294 315
imp 316 80
imp 317 306
all 318
all 319
all 320
all 321
= 193 6
imp 323 80
all 324
imp 325 80
all 326
s 51
= 328 0
= 0 328
imp 329 330
= 193 328
imp 332 80
all 333
imp 334 80
* 328 1
+ 336 0
= 337 328
imp 338 80
all 339
imp 340 80
imp 341 80
imp 335 342
imp 343 80
imp 335 344
imp 345 80
imp 331 346
imp 347 80
= 1 328
imp 329 349
= 7 328
imp 351 80
all 352
imp 353 80
+ 336 5
= 355 328
imp 356 80
all 357
imp 358 80
imp 359 80
imp 354 360
imp 361 80
imp 335 362
imp 363 80
imp 350 364
imp 365 80
= 5 328
imp 329 367
= 146 328
imp 369 80
all 370
imp 371 80
+ 336 17
= 373 328
imp 374 80
all 375
imp 376 80
imp 377 80
imp 372 378
imp 379 80
imp 335 380
imp 381 80
imp 368 382
imp 383 80
imp 366 90
imp 384 385
all 386
imp 265 367
= 277 328
imp 389 80
all 390
imp 391 80
imp 392 80
imp 275 393
imp 394 80
imp 271 395
imp 396 80
imp 388 397
imp 398 80
imp 265 349
= 295 328
imp 401 80
all 402
imp 403 80
imp 404 80
imp 294 405
imp 406 80
imp 271 407
imp 408 80
imp 400 409
imp 410 80
imp 411 90
imp 399 412
all 413
all 414
hyp
spec 311 328 416
spec 415 328 417
spec 387 1 418
spec 386 0 419
mp 366 420 416
* 328 51
+ 422 0
= 423 328
imp 424 80
imp 335 425
imp 426 80
+ 422 1
= 428 328
imp 429 80
imp 354 430
imp 431 80
imp 432 366
* 328 5
+ 434 1
= 435 328
imp 436 80
imp 354 437
imp 438 80
imp 439 366
all 440
= 313 328
imp 442 80
imp 294 443
imp 444 80
imp 445 411
all 446
all 447
spec 321 328 416
spec 448 328 449
spec 441 51 450
spec 433 0 451
spec 326 51 416
mp 335 416 453
= 423 1
+ 51 51
= 1 456
= 456 1
+ 51 0
s 459
= 460 170
add0 51
law 462
refl 460
law 464
subst 461 459 51 463 465
addS 51 0
law 467
subst 458 460 328 466 468
refl 456
law 470
subst 457 456 328 469 471
refl 328
law 473
subst 349 328 456 472 474
+ 456 0
add0 456
law 477
+ 1 0
= 423 479
= 422 1
* 456 51
= 482 1
* 51 51
+ 484 484
= 485 1
+ 51 484
= 487 193
spec 53 51 416
refl 487
law 490
subst 488 484 51 489 491
+ 1 484
= 485 493
refl 485
law 495
subst 494 484 51 489 496
subst 486 487 456 492 497
* 456 1
+ 52 52
= 499 500
+ 51 5
* 502 1
+ 52 56
= 503 504
all 505
spec 77 51 416
spec 506 51 507
spec 501 51 508
subst 483 485 456 498 509
* 1 51
= 422 511
refl 422
law 513
subst 512 328 456 472 514
subst 481 482 456 510 515
refl 423
law 517
subst 480 422 456 516 518
subst 455 476 456 478 519
subst 455 456 328 475 520
mp 424 454 521
intro 522
mp 427 452 523
mp 348 421 524
intro 525
gen 526
intro 527
imp 88 326
spec 152 0 416
spec 529 1 530
spec 88 1 416
mp 88 531 532
gen 533
mp 327 528 534
intro 535
= 0 17
= 0 1
imp 538 80
imp 197 539
spec 166 0 416
spec 540 17 541
= 193 145
imp 543 80
all 544
imp 545 80
imp 163 197
imp 546 547
= 193 17
imp 549 80
all 550
imp 551 80
imp 94 197
imp 552 553
all 554
spec 111 51 416
spec 555 170 556
spec 548 17 557
mp 326 558 533
mp 294 416 416
intro 560
intro 561
mp 316 416 562
intro 563
dne 564
mp 294 559 565
mp 271 542 566
refl 17
law 568
subst 289 17 0 416 569
mp 537 567 570
intro 571
dne 572
intro 573
mp 290 416 574
mp 294 416 565
spec 297 5 416
mp 314 416 416
intro 578
intro 579
mp 316 416 580
intro 581
dne 582
mp 314 577 583
intro 584
mp 299 576 585
intro 586
intro 587
mp 303 575 588
intro 589
intro 590
gen 591
gen 592
gen 593
gen 594
mp 322 536 595
intro 596
imp 265 80
= 231 113
imp 599 80
all 600
imp 601 80
imp 602 279
imp 603 80
= 146 113
imp 605 80
all 606
imp 607 80
* 113 1
+ 609 17
= 610 209
imp 611 80
all 612
imp 613 80
imp 614 80
imp 608 615
imp 616 80
= 98 17
imp 235 612
imp 619 80
imp 618 80
imp 90 621
= 208 209
imp 623 80
all 624
imp 625 80
+ 246 98
= 627 209
imp 628 80
imp 626 629
imp 630 80
+ 210 1
v n6
= 632 633
imp 634 80
all 635
imp 636 80
* 209 17
+ 638 113
= 639 633
imp 640 80
imp 637 641
imp 642 80
= 7 633
imp 644 80
all 645
imp 646 80
* 209 5
+ 648 1
= 649 633
imp 650 80
imp 647 651
imp 652 80
= 113 1
imp 654 80
imp 37 655
imp 656 80
imp 653 657
imp 643 658
s 633
+ 660 1
v n7
= 661 662
imp 663 80
all 664
imp 665 80
* 633 98
+ 667 209
= 668 662
imp 669 80
imp 666 670
imp 671 80
= 7 662
imp 673 80
all 674
imp 675 80
* 633 5
+ 677 1
= 678 662
imp 679 80
imp 676 680
imp 681 80
= 209 1
imp 683 80
imp 252 684
imp 685 80
imp 682 686
imp 672 687
all 688
v n8
= 231 690
imp 691 80
all 692
imp 693 80
* 662 113
+ 695 17
= 696 690
imp 697 80
imp 694 698
imp 699 80
= 7 690
imp 701 80
all 702
imp 703 80
* 662 5
+ 705 1
= 706 690
imp 707 80
imp 704 708
imp 709 80
= 113 5
imp 711 254
imp 712 80
imp 710 713
imp 700 714
all 715
all 716
v n9
= 231 718
imp 719 80
all 720
imp 721 80
* 690 98
+ 723 17
= 724 718
imp 725 80
imp 722 726
imp 727 80
= 7 718
imp 729 80
all 730
imp 731 80
* 690 5
+ 733 1
= 734 718
imp 735 80
imp 732 736
imp 737 80
imp 738 256
imp 728 739
all 740
all 741
all 742
v n10
= 237 744
imp 745 80
imp 235 746
imp 747 80
= 247 744
imp 749 80
imp 245 750
imp 751 80
imp 752 256
imp 748 753
all 754
all 755
all 756
all 757
spec 263 209 416
spec 758 113 759
spec 743 5 760
spec 717 98 761
spec 689 1 762
spec 659 17 763
mp 631 764 416
mp 620 765 416
mp 618 416 416
intro 767
intro 768
mp 622 766 769
intro 770
dne 771
intro 772
mp 235 416 416
mp 611 774 416
intro 775
mp 620 773 776
mp 618 416 777
intro 778
gen 779
mp 613 416 780
intro 781
dne 782
intro 783
mp 614 416 416
intro 785
intro 786
mp 616 416 787
intro 788
dne 789
mp 614 784 790
intro 791
mp 608 416 416
intro 793
intro 794
mp 616 416 795
intro 796
dne 797
mp 608 792 798
intro 799
= 193 113
imp 801 80
all 802
imp 803 80
= 98 0
= 5 113
imp 805 806
imp 804 617
imp 808 80
imp 807 809
mp 808 416 416
intro 811
intro 812
mp 810 416 813
intro 814
dne 815
= 0 98
imp 817 80
= 2 113
imp 819 80
all 820
imp 821 80
imp 539 197
imp 88 823
spec 187 0 416
spec 824 98 825
spec 88 98 416
mp 822 826 827
refl 0
law 829
subst 168 0 98 416 830
mp 805 416 831
intro 832
mp 818 828 833
mp 804 816 834
mp 617 800 835
intro 836
mp 602 416 416
mp 278 838 416
intro 839
mp 604 837 840
mp 37 416 841
intro 842
gen 843
mp 280 416 844
intro 845
dne 846
intro 847
mp 281 416 416
intro 849
intro 850
mp 283 416 851
intro 852
dne 853
mp 281 848 854
intro 855
mp 275 416 416
intro 857
intro 858
mp 283 416 859
intro 860
dne 861
mp 275 856 862
intro 863
mp 285 416 416
intro 865
intro 866
mp 287 416 867
intro 868
dne 869
imp 537 80
= 2 98
imp 872 80
all 873
imp 874 80
spec 824 17 825
spec 88 17 416
mp 875 876 877
subst 168 0 17 416 830
mp 265 416 879
intro 880
mp 871 878 881
mp 271 870 882
mp 284 864 883
mp 90 416 884
intro 885
= 1 5
mp 290 416 416
intro 888
intro 889
mp 305 416 890
intro 891
dne 892
mp 265 893 416
refl 1
law 895
subst 887 1 98 894 896
mp 267 416 416
intro 898
intro 899
mp 287 416 900
intro 901
dne 902
mp 265 903 416
subst 253 98 1 897 904
mp 90 416 905
intro 906
mp 598 886 907
intro 908
dne 909
intro 910
intro 911
gen 912
gen 913
gen 914
gen 915
mp 312 597 916
intro 917
= 209 170
imp 919 80
all 920
= 193 209
imp 922 80
all 923
imp 924 80
spec 198 113 416
= 193 230
imp 927 80
all 928
imp 929 80
= 193 207
imp 931 80
all 932
imp 933 80
= 208 5
imp 935 80
all 936
imp 937 80
imp 938 197
imp 934 939
spec 555 145 556
spec 940 113 941
spec 529 17 530
mp 875 943 877
mp 930 942 944
intro 774
intro 946
mp 240 416 947
intro 948
dne 949
mp 235 945 950
mp 925 926 951
= 113 17
imp 252 80
imp 953 954
imp 955 80
= 208 6
imp 957 80
all 958
imp 959 80
* 170 113
+ 961 98
= 962 633
imp 963 80
imp 960 964
imp 965 80
* 170 17
+ 967 5
= 968 633
imp 969 80
imp 150 970
imp 971 80
= 99 209
imp 973 80
all 974
imp 975 80
+ 209 1
= 977 98
imp 978 80
all 979
imp 980 80
+ 633 1
= 982 5
imp 983 80
all 984
imp 985 80
= 8 633
imp 987 80
all 988
imp 989 80
imp 990 683
imp 986 991
spec 191 113 416
spec 992 17 993
= 231 145
imp 995 80
all 996
imp 997 80
* 6 98
+ 999 17
= 1000 662
+ 55 113
= 1002 662
= 8 113
imp 1004 80
all 1005
imp 1006 80
imp 1003 1007
imp 1001 1008
imp 998 1009
= 208 230
imp 1011 80
all 1012
imp 1013 80
* 145 5
+ 1015 98
= 1016 690
* 145 1
+ 1018 209
= 1019 690
imp 1020 181
imp 1017 1021
imp 1014 1022
all 1023
= 632 207
imp 1025 80
all 1026
imp 1027 80
* 230 5
+ 1029 113
= 1030 718
* 230 1
+ 1032 17
= 1033 718
imp 1034 181
imp 1031 1035
imp 1028 1036
all 1037
all 1038
= 216 744
= 219 744
imp 1041 181
imp 1040 1042
imp 214 1043
all 1044
all 1045
all 1046
v n11
= 216 1048
= 219 1048
imp 1050 181
imp 1049 1051
imp 214 1052
all 1053
all 1054
all 1055
all 1056
spec 228 633 416
spec 1057 1 1058
spec 1047 5 1059
spec 1039 98 1060
spec 1024 17 1061
spec 1010 113 1062
mp 150 1063 416
mp 969 1064 416
mp 963 1065 416
mp 981 994 1066
= 632 145
imp 1068 80
all 1069
imp 1070 80
* 6 209
+ 1072 113
= 1073 662
+ 55 17
= 1075 662
imp 1076 990
imp 1074 1077
imp 1071 1078
= 661 230
imp 1080 80
all 1081
imp 1082 80
+ 1015 209
= 1084 690
+ 1018 98
= 1086 690
imp 1087 181
imp 1085 1088
imp 1083 1089
all 1090
s 662
+ 1092 1
= 1093 207
imp 1094 80
all 1095
imp 1096 80
+ 1029 633
= 1098 718
imp 1099 1035
imp 1097 1100
all 1101
all 1102
spec 1047 98 1059
spec 1103 5 1104
spec 1091 113 1105
spec 1079 17 1106
mp 960 1107 416
mp 963 1108 416
mp 969 1109 416
mp 976 1067 1110
mp 953 416 1111
+ 961 5
= 962 1113
+ 1 113
= 1115 42
imp 1116 953
+ 1 209
= 1118 13
= 209 5
imp 1119 1120
all 1121
spec 46 98 416
spec 1122 5 1123
spec 1117 961 1124
= 1073 1
= 662 1
= 1000 1075
= 1 209
refl 113
law 1130
subst 1129 113 17 1111 1131
refl 968
law 1133
subst 1128 17 113 1132 1134
= 1 1000
subst 1136 968 633 416 1134
subst 1127 968 1113 1135 1137
subst 1126 633 1113 1138 416
mp 1114 1125 1139
mp 252 1112 1140
intro 1141
intro 1142
mp 969 416 416
intro 1144
intro 1145
mp 971 416 1146
intro 1147
dne 1148
mp 969 1143 1149
intro 1150
mp 150 416 416
intro 1152
intro 1153
mp 971 416 1154
intro 1155
dne 1156
mp 150 1151 1157
intro 1158
= 231 5
imp 1160 80
all 1161
imp 1162 80
* 1 98
+ 1164 17
= 1165 662
imp 1166 80
imp 1163 1167
imp 1168 80
subst 1169 209 170 416 416
mp 972 1159 1170
intro 1171
mp 963 416 416
intro 1173
intro 1174
mp 965 416 1175
intro 1176
dne 1177
mp 963 1172 1178
intro 1179
mp 960 416 416
intro 1181
intro 1182
mp 965 416 1183
intro 1184
dne 1185
mp 960 1180 1186
intro 1187
= 632 5
imp 1189 80
all 1190
imp 1191 80
* 1 209
+ 1193 113
= 1194 662
imp 1195 80
imp 1192 1196
imp 1197 80
subst 1198 209 170 416 416
mp 966 1188 1199
mp 956 416 1200
intro 1201
gen 1202
mp 921 952 1203
intro 1204
dne 1205
intro 1206
intro 1207
gen 1208
gen 1209
gen 1210
gen 1211
gen 1212
gen 1213
mp 264 918 1214
intro 1215
* 210 17
+ 1217 113
s 1218
+ 1219 1
= 1220 1218
imp 1221 80
all 1222
imp 1223 80
spec 158 216 416
* 210 5
+ 1226 98
+ 1227 1
= 1228 1218
imp 1229 80
all 1230
imp 1231 80
= 1220 1227
imp 1233 80
all 1234
imp 1235 80
* 660 98
+ 1237 209
s 1238
+ 1239 1
* 660 17
+ 1241 113
= 1240 1242
imp 1243 80
all 1244
imp 1245 80
+ 1242 1
= 1247 5
imp 1248 80
all 1249
imp 1250 80
= 1240 5
imp 1252 80
all 1253
imp 1254 80
imp 1251 1255
imp 1246 1256
* 1092 113
+ 1258 633
s 1259
+ 1260 1
= 1261 17
imp 1262 80
all 1263
imp 1264 80
= 1261 5
imp 1266 80
all 1267
imp 1268 80
imp 94 1269
imp 1265 1270
all 1271
s 216
spec 111 1273 416
spec 1272 219 1274
spec 1257 216 1275
+ 1217 210
+ 1277 1
= 1278 1227
imp 1279 80
all 1280
imp 1281 80
= 1220 1277
imp 1283 80
all 1284
imp 1285 80
+ 1237 660
= 1240 1287
imp 1288 80
all 1289
imp 1290 80
+ 1287 1
= 1292 5
imp 1293 80
all 1294
imp 1295 80
imp 1296 1255
imp 1291 1297
+ 215 207
spec 1272 1299 1274
spec 1298 219 1300
+ 1217 207
+ 1302 1
= 1303 1277
imp 1304 80
all 1305
imp 1306 80
= 1220 1302
imp 1308 80
all 1309
imp 1310 80
+ 1237 210
= 1240 1312
imp 1313 80
all 1314
imp 1315 80
+ 1312 1
= 1317 5
imp 1318 80
all 1319
imp 1320 80
imp 1321 1255
imp 1316 1322
+ 215 230
spec 1272 1324 1274
spec 1323 1299 1325
= 1273 1324
= 1219 1
imp 1328 1255
spec 96 1273 416
spec 1329 1324 1330
= 1 1302
addS 215 98
law 1333
refl 1324
law 1335
subst 1332 1324 1273 1334 1336
mp 1327 1331 1337
mp 1311 1326 1338
+ 1217 1
= 1340 1217
imp 1341 80
all 1342
imp 1343 80
+ 1237 1
= 1345 1237
imp 1346 80
all 1347
imp 1348 80
+ 1237 5
= 1317 1350
imp 1351 80
all 1352
imp 1353 80
imp 1192 1354
imp 1349 1355
+ 1258 1
= 1357 1258
imp 1358 80
all 1359
imp 1360 80
+ 1258 17
+ 1362 1
+ 1258 5
= 1363 1364
imp 1365 80
all 1366
imp 1367 80
imp 94 1368
imp 1361 1369
all 1370
s 690
* 1372 209
+ 1373 1
= 1374 98
imp 1375 80
all 1376
imp 1377 80
+ 1373 17
+ 1379 1
= 1380 121
imp 1381 80
all 1382
imp 1383 80
imp 94 1384
imp 1378 1385
all 1386
all 1387
spec 130 215 416
spec 1388 215 1389
spec 1371 230 1390
spec 1356 207 1391
spec 83 215 416
mp 1344 1392 1393
mp 214 1394 416
mp 1307 1339 1395
mp 1286 1301 1396
+ 1226 1
= 1398 1227
imp 1399 80
all 1400
imp 1401 80
= 1278 1226
imp 1403 80
all 1404
imp 1405 80
= 1292 1241
imp 1407 80
all 1408
imp 1409 80
+ 1241 1
= 1411 5
imp 1412 80
all 1413
imp 1414 80
imp 1415 1296
imp 1410 1416
+ 1258 1092
+ 1418 1
= 1419 17
imp 1420 80
all 1421
imp 1422 80
= 1419 5
imp 1424 80
all 1425
imp 1426 80
imp 94 1427
imp 1423 1428
all 1429
spec 111 1299 416
spec 1430 218 1431
spec 1417 219 1432
* 210 145
+ 1434 1
= 1435 1226
imp 1436 80
all 1437
imp 1438 80
= 1278 1434
imp 1440 80
all 1441
imp 1442 80
* 660 230
= 1292 1444
imp 1445 80
all 1446
imp 1447 80
+ 1444 1
= 1449 5
imp 1450 80
all 1451
imp 1452 80
imp 1453 1296
imp 1448 1454
* 207 6
spec 1430 1456 1431
spec 1455 218 1457
= 1299 1456
= 1277 1
imp 1460 1296
spec 96 1299 416
spec 1461 1456 1462
= 1 1434
mulS 207 5
law 1465
refl 1456
law 1467
subst 1464 1456 1299 1466 1468
mp 1459 1463 1469
mp 1443 1458 1470
= 632 210
imp 1472 80
all 1473
imp 1474 80
= 661 660
imp 1476 80
all 1477
imp 1478 80
* 660 5
= 1449 1480
imp 1481 80
all 1482
imp 1483 80
imp 1163 1484
imp 1479 1485
= 1093 1092
imp 1487 80
all 1488
imp 1489 80
* 1092 17
+ 1491 1
* 1092 5
= 1492 1493
imp 1494 80
all 1495
imp 1496 80
imp 94 1497
imp 1490 1498
all 1499
+ 1372 1
= 1501 98
imp 1502 80
all 1503
imp 1504 80
* 1372 17
+ 1506 1
= 1507 134
imp 1508 80
all 1509
imp 1510 80
imp 94 1511
imp 1505 1512
all 1513
all 1514
spec 143 207 416
spec 1515 207 1516
spec 1500 6 1517
spec 1486 1 1518
spec 83 207 416
mp 1475 1519 1520
mp 163 1521 416
mp 1439 1471 1522
mp 1406 1433 1523
= 219 219
spec 1400 17 416
refl 219
law 1527
mp 1525 1526 1528
intro 1529
mp 1402 1524 1530
mp 1282 1397 1531
mp 1236 1276 1532
= 219 216
= 1227 1
imp 1535 1251
spec 96 219 416
spec 1536 216 1537
= 1 1218
refl 216
law 1540
subst 1539 216 209 416 1541
subst 1535 209 216 1542 416
mp 1534 1538 1543
mp 1232 1533 1544
mp 1224 1225 1545
intro 1546
imp 181 80
spec 205 1 416
spec 204 5 1549
mp 1548 1550 416
mp 163 1547 1551
intro 1552
dne 1553
intro 1554
intro 1555
intro 1556
gen 1557
gen 1558
gen 1559
gen 1560
gen 1561
gen 1562
mp 229 1216 1563
intro 1564
imp 887 80
spec 187 1 416
spec 186 5 1567
imp 107 80
= 8 98
imp 1570 80
all 1571
imp 1572 80
imp 1569 1573
spec 183 5 416
spec 1574 1 1575
mp 177 1576 416
mp 181 1568 1577
imp 253 107
spec 96 5 416
spec 1579 1 1580
subst 887 1 5 416 896
mp 90 1581 1582
mp 94 416 1583
intro 1584
mp 1566 1578 1585
intro 1586
gen 1587
gen 1588
mp 206 1565 1589
intro 1590
spec 175 1 416
spec 540 1 541
mp 197 1593 416
subst 887 1 0 416 896
mp 538 1594 1595
intro 1596
mp 169 1592 1597
intro 1598
gen 1599
mp 199 1591 1600
intro 1601
= 146 17
imp 1603 80
all 1604
imp 1605 80
spec 158 5 416
= 231 17
imp 1608 80
all 1609
imp 1610 80
imp 94 1163
imp 1611 1612
= 208 17
imp 1614 80
all 1615
imp 1616 80
imp 94 938
imp 1617 1618
all 1619
spec 111 6 416
spec 1620 1 1621
spec 1613 5 1622
imp 254 1163
imp 107 1624
spec 187 5 416
spec 1625 1 1626
mp 94 1627 416
mp 164 1628 416
mp 163 1623 1629
mp 181 1630 416
mp 1606 1607 1631
intro 1632
dne 1633
intro 1634
intro 1635
gen 1636
gen 1637
mp 192 1602 1638
intro 1639
mp 169 1592 416
= 208 98
imp 1642 80
all 1643
imp 1644 80
spec 1643 1 416
+ 207 5
= 1647 1
= 1 119
refl 121
law 1650
subst 1649 121 17 416 1651
subst 289 17 121 1652 569
= 1647 114
= 1 17
refl 5
law 1656
subst 1655 5 170 416 1657
+ 1 98
+ 51 1659
+ 98 170
+ 113 6
= 1 1662
= 1662 1
+ 98 193
+ 113 502
= 1666 1
+ 51 99
+ 113 5
+ 51 1669
= 1670 193
= 114 1115
spec 15 98 416
spec 1672 1 1673
refl 1668
law 1675
subst 1671 99 1659 1674 1676
+ 113 193
+ 51 114
= 1678 1679
+ 209 8
+ 5 977
= 1681 1682
all 1683
spec 34 98 416
spec 1684 51 1685
spec 1680 1 1686
subst 1667 1668 1660 1677 1687
= 1662 114
= 6 1
+ 1 51
spec 15 1 416
spec 14 51 1692
+ 5 51
= 1 1694
= 1694 1
s 479
+ 5 0
s 1698
= 1699 170
add0 1
law 1701
refl 1697
law 1703
subst 1700 479 1 1702 1704
addS 1 0
law 1706
subst 1696 1697 170 1705 1707
refl 1691
law 1709
subst 1695 1691 170 1708 1710
subst 1690 1691 193 1693 1711
refl 1661
law 1713
subst 1689 170 193 1712 1714
subst 1664 1665 1660 1688 1715
subst 1663 1661 1660 1716 1714
+ 51 98
+ 1718 1
+ 51 113
+ 1720 5
= 1721 1
+ 1720 1
= 1723 1679
+ 502 1
+ 51 8
= 1725 1726
all 1727
spec 23 51 416
spec 1728 98 1729
spec 1724 1 1730
subst 1722 1668 1660 1677 1731
= 1647 13
= 207 1
+ 98 51
spec 1672 51 1673
+ 113 51
= 1 1737
= 1737 1
+ 98 0
s 1740
+ 113 0
s 1742
= 1743 170
add0 98
law 1745
refl 1741
law 1747
subst 1744 1740 98 1746 1748
addS 98 0
law 1750
subst 1739 1741 230 1749 1751
refl 1735
law 1753
subst 1738 1735 230 1752 1754
subst 1734 1735 1718 1736 1755
refl 231
law 1757
subst 1733 230 1718 1756 1758
subst 1648 1719 1660 1732 1759
subst 1648 1660 1661 1717 1760
subst 1654 170 5 1658 1761
subst 1648 121 17 1653 1762
mp 1608 1646 1763
intro 1764
mp 1645 416 1765
intro 1766
gen 1767
mp 173 1641 1768
intro 1769
dne 1770
mp 1611 416 1771
intro 1772
= 98 1
= 98 99
= 1 1740
+ 17 0
add0 17
law 1778
refl 1777
law 1780
subst 1776 1777 17 1779 1781
subst 1775 0 1 1595 1782
subst 1774 25 5 416 1783
mp 37 416 1784
intro 1785
dne 1786
mp 1611 416 1787
intro 1788
mp 169 1773 1789
intro 1790
dne 1791
mp 1611 416 1792
intro 1793
gen 1794
mp 93 416 1795
intro 1796
dne 1797
intro 1798
intro 1799
gen 1800
gen 1801
mp 188 1640 1802
intro 1803
imp 163 80
= 8 145
imp 1806 80
all 1807
imp 1808 80
imp 1805 1809
all 1810
imp 183 1811
all 1812
imp 88 80
= 8 0
imp 1815 80
all 1816
imp 1817 80
imp 1814 1818
all 1819
ind 183
mp 88 416 532
intro 1822
dne 1823
intro 1824
gen 1825
mp 1820 1821 1826
= 25 230
imp 1828 80
all 1829
imp 1830 80
= 8 207
imp 1832 80
all 1833
imp 1834 80
spec 152 1 416
spec 151 17 1836
= 114 5
imp 1838 80
all 1839
imp 1840 80
imp 1841 80
imp 1842 1007
spec 1843 1 416
imp 1841 960
spec 152 17 416
spec 1845 1 1846
mp 107 1847 416
subst 938 170 5 1658 1848
mp 1611 416 1849
intro 1850
mp 1569 1844 1851
mp 1573 1837 1852
subst 1835 170 5 1658 1853
mp 1831 416 1854
intro 1855
gen 1856
mp 173 1641 1857
intro 1858
dne 1859
mp 1809 416 1860
intro 1861
= 8 230
imp 1863 80
all 1864
imp 1865 80
spec 88 6 416
subst 1866 0 1 1595 1867
mp 1809 416 1868
intro 1869
mp 169 1862 1870
intro 1871
dne 1872
intro 1873
gen 1874
intro 1875
gen 1876
mp 1813 1827 1877
mp 184 1804 1878
intro 1879
= 170 0
imp 1881 80
= 6 170
imp 1883 80
all 1884
imp 1885 80
imp 1882 1886
imp 175 1887
all 1888
= 0 0
imp 1890 80
= 0 170
imp 1892 80
all 1893
imp 1894 80
imp 1891 1895
ind 175
mp 1890 416 830
intro 1898
dne 1899
intro 1900
mp 1896 1897 1901
= 170 170
spec 1884 1 416
refl 170
law 1905
mp 1903 1904 1906
intro 1907
intro 1908
intro 1909
gen 1910
mp 1889 1902 1911
mp 176 1880 1912
intro 1913
mp 163 1623 416
spec 96 1 416
spec 95 5 1916
subst 1655 5 1 416 1657
mp 887 1917 1918
mp 181 1915 1919
mp 1606 1607 1920
intro 1921
intro 1922
gen 1923
gen 1924
mp 167 1914 1925
intro 1926
nz 1
law 1928
+ 5 170
= 1930 1698
+ 1 6
= 1932 479
= 6 0
imp 1933 1934
+ 1 145
= 1936 13
= 145 5
imp 1937 1938
all 1939
spec 46 170 416
spec 1940 0 1941
spec 1935 5 1942
+ 17 6
= 1944 1
+ 145 5
= 1946 1
= 1 1777
add0 5
law 1949
refl 1698
law 1951
subst 1948 1698 5 1950 1952
subst 1947 5 1698 1953 416
+ 51 13
= 1 1946
+ 51 17
+ 1957 5
= 1958 1
+ 51 18
= 1960 193
= 25 42
spec 15 5 416
spec 1962 1 1963
refl 1726
law 1965
subst 1961 8 13 1964 1966
+ 1957 1
+ 51 25
= 1968 1969
spec 1728 5 1729
spec 1970 1 1971
subst 1959 1726 1955 1967 1972
= 1946 13
= 145 1
spec 1962 51 1963
+ 17 51
= 1 1977
= 1977 1
s 1777
= 1980 170
refl 1699
law 1982
subst 1981 1698 5 1950 1983
addS 5 0
law 1985
subst 1979 1699 6 1984 1986
refl 1694
law 1988
subst 1978 1694 6 1987 1989
subst 1975 1694 502 1976 1990
refl 7
law 1992
subst 1974 6 502 1991 1993
subst 1947 1725 1955 1973 1994
subst 1956 7 1955 1995 1993
+ 5 193
+ 17 502
= 1998 1
+ 17 193
= 2000 1969
+ 98 8
+ 5 99
= 2002 2003
all 2004
spec 34 5 416
spec 2005 51 2006
spec 2001 1 2007
subst 1999 1726 1955 1967 2008
= 1944 25
refl 1930
law 2011
subst 2010 170 193 1712 2012
subst 1945 1997 1955 2009 2013
subst 1945 1955 7 1996 2014
subst 1945 7 1698 1954 2015
mp 1931 1943 2016
mp 1881 1929 2017
mp 80 416 2018
intro 2019
gen 2020
mp 156 416 2021
intro 2022
dne 2023
intro 2024
gen 2025
mp 159 1927 2026
intro 2027
spec 996 1 416
+ 230 5
= 2030 170
= 1 121
refl 25
law 2033
subst 2032 25 5 416 2034
subst 1655 5 25 2035 1657
= 2030 1
+ 51 42
s 25
s 121
= 1 2040
= 2040 1
+ 42 51
+ 5 98
+ 2044 51
= 2045 1
+ 1 1957
= 1997 1726
spec 34 1 416
spec 33 51 2049
spec 2048 17 2050
+ 1 1977
+ 5 1735
= 2053 8
= 99 1659
spec 15 17 416
spec 2055 51 2056
refl 2052
law 2058
subst 2054 1977 1957 2057 2059
+ 2044 1
= 2061 2003
spec 23 1 416
spec 22 17 2063
spec 2062 51 2064
subst 2046 2052 2047 2060 2065
subst 2046 2047 2038 2051 2066
s 42
= 1 2045
+ 42 0
s 2070
+ 2044 0
s 2072
= 2073 170
add0 42
law 2075
refl 2071
law 2077
subst 2074 2070 42 2076 2078
addS 42 0
law 2080
subst 2046 2071 2068 2079 2081
refl 2043
law 2083
subst 2069 2043 2068 2082 2084
= 2040 170
spec 2055 1 2056
refl 2039
law 2088
subst 2086 25 42 2087 2089
subst 2042 2068 2043 2085 2090
subst 2042 2043 2038 2067 2091
subst 2041 2039 2038 2092 2089
+ 1718 5
= 2094 1
+ 51 121
= 2096 193
refl 1969
law 2098
subst 2097 25 42 2087 2099
= 1719 1668
spec 1728 17 1729
spec 2101 1 2102
subst 2095 1969 2038 2100 2103
= 2030 13
= 230 1
= 1 1735
= 1735 1
= 1741 170
refl 1980
law 2110
subst 2109 1777 17 1779 2111
addS 17 0
law 2113
subst 2108 1980 145 2112 2114
refl 1977
law 2116
subst 2107 1977 145 2115 2117
subst 2106 1977 1957 2057 2118
refl 146
law 2120
subst 2105 145 1957 2119 2121
subst 2037 1968 2038 2104 2122
subst 2037 2038 2039 2093 2123
subst 2031 25 5 2036 2124
mp 147 2029 2125
intro 2126
mp 998 416 2127
intro 2128
gen 2129
mp 93 416 2130
intro 2131
dne 2132
intro 2133
gen 2134
gen 2135
mp 153 2028 2136
intro 2137
* 209 98
+ 2139 1
= 2140 132
imp 2141 80
all 2142
imp 2143 80
* 633 113
+ 2145 1
= 2146 2139
imp 2147 80
all 2148
imp 2149 80
* 5 98
+ 2151 609
+ 2139 2152
= 2153 132
spec 2148 2152 416
* 17 113
+ 2156 61
+ 2145 2157
= 2158 1164
+ 209 5
+ 633 17
= 1 2161
refl 2160
law 2163
subst 2162 2160 113 416 2164
subst 1129 113 2160 2165 1131
* 2161 5
+ 2156 2167
+ 2145 2168
* 2161 1
= 2169 2170
= 1 1669
refl 99
law 2173
subst 2172 99 17 416 2174
subst 289 17 99 2175 569
= 2169 1
* 98 209
+ 2151 2178
+ 1193 2179
+ 61 2180
* 2160 99
* 2161 1669
= 1 2183
= 2183 1
+ 5 209
* 2186 1659
+ 17 633
+ 5 113
* 2188 2189
= 2190 1
+ 61 2151
+ 1193 2178
+ 2192 2193
* 5 17
+ 2195 2156
* 5 633
* 113 633
+ 2197 2198
+ 2196 2199
= 2200 1
+ 2151 2193
+ 61 2202
+ 2156 2199
+ 2195 2204
+ 2195 1
= 2205 2206
+ 2197 1
+ 2156 2208
+ 2156 1
+ 2197 2210
= 2209 2211
+ 2178 8
+ 2178 1
+ 5 2214
= 2213 2215
all 2216
spec 34 2151 416
spec 2217 1193 2218
spec 2212 2178 2219
refl 2203
law 2221
subst 2207 2202 2180 2220 2222
+ 2196 1
+ 2195 2210
= 2224 2225
* 17 98
+ 2227 5
+ 2228 1
+ 2227 8
= 2229 2230
all 2231
spec 23 61 416
spec 2232 2151 2233
spec 2226 2193 2234
subst 2201 2203 2181 2223 2235
* 5 1659
* 209 1659
+ 2237 2238
* 17 2189
* 633 2189
+ 2240 2241
= 2242 1
+ 2192 2238
+ 2196 2241
= 2245 2224
= 2241 1
* 209 1
+ 2248 2139
+ 677 2145
= 2250 1
+ 1193 2139
+ 2197 2145
= 2253 2208
* 633 1
* 1 633
= 2255 2256
spec 63 209 416
spec 2257 98 2258
refl 2252
law 2260
subst 2254 2139 2178 2259 2261
+ 1 2145
= 2250 2263
spec 2257 1 2258
refl 2249
law 2266
subst 2264 2248 1193 2265 2267
subst 2251 2252 2193 2262 2268
* 633 8
+ 677 2255
= 2270 2271
* 662 8
* 662 1
+ 705 2274
= 2273 2275
all 2276
spec 71 209 416
spec 2277 1 2278
spec 2272 98 2279
subst 2247 2249 2193 2269 2280
refl 2244
law 2282
subst 2246 2238 2193 2281 2283
+ 1 2241
= 2242 2285
= 2240 1
+ 56 2151
+ 66 2156
+ 1 2156
= 2289 2290
* 1 17
= 67 2292
spec 63 5 416
spec 2293 1 2294
refl 2288
law 2296
subst 2291 56 61 2295 2297
* 98 8
+ 134 276
= 2299 2300
all 2301
spec 71 5 416
spec 2302 1 2303
spec 69 98 2304
subst 2287 2288 2192 2298 2305
refl 2239
law 2307
subst 2286 2237 2192 2306 2308
subst 2243 2244 2194 2284 2309
* 2188 1
+ 67 2255
= 2311 2312
* 121 1
+ 276 56
= 2314 2315
all 2316
spec 77 5 416
spec 2317 209 2318
spec 2313 1659 2319
subst 2191 2239 2194 2310 2320
subst 2191 2194 2181 2236 2321
* 2186 99
* 2188 1669
= 2324 2311
refl 2323
law 2326
subst 2325 99 1659 1674 2327
* 1 1669
= 2183 2329
+ 1 633
= 982 2331
spec 15 209 416
spec 2332 5 2333
refl 2182
law 2335
subst 2330 2160 2186 2334 2336
subst 2185 2323 2187 2328 2337
subst 2185 2187 2181 2322 2338
subst 2184 2182 2181 2339 2336
+ 1193 2151
+ 61 2341
+ 2178 2342
+ 2197 2156
+ 2195 2344
+ 2198 2345
= 2346 1
+ 2178 2341
+ 61 2348
+ 2198 2344
+ 2195 2350
= 2351 2206
= 2350 1
+ 2178 2151
+ 1193 2354
+ 2198 2156
+ 2197 2356
= 2357 2208
+ 2198 1
+ 1 2198
= 2359 2360
spec 15 2178 416
spec 2361 2151 2362
refl 2355
law 2364
subst 2358 2354 2179 2363 2365
+ 2198 2208
+ 2197 2359
= 2367 2368
* 209 662
+ 2370 8
+ 2370 1
+ 5 2372
= 2371 2373
all 2374
spec 34 2178 416
spec 2375 1193 2376
spec 2369 2151 2377
subst 2353 2355 2180 2366 2378
refl 2349
law 2380
subst 2352 2348 2180 2379 2381
+ 2198 2206
+ 2195 2359
= 2383 2384
spec 2375 61 2376
spec 2385 2341 2386
subst 2347 2349 2181 2382 2387
* 2160 1
+ 2151 2389
+ 2178 2390
+ 2198 2168
= 2392 2359
= 2168 1
+ 61 1193
+ 2151 2395
+ 2195 2197
+ 2156 2397
= 2398 1
+ 2151 1193
+ 61 2400
+ 2156 2197
+ 2195 2402
= 2403 2206
= 2210 2290
spec 15 2151 416
spec 2405 1193 2406
refl 2401
law 2408
subst 2404 2400 2341 2407 2409
+ 2156 2206
= 2411 2225
spec 2217 61 2218
spec 2412 1193 2413
subst 2399 2401 2342 2410 2414
= 2168 2210
= 2167 1
* 2186 1
* 2188 5
= 2419 1
+ 56 2248
+ 66 677
= 2422 1
+ 61 2248
+ 2195 677
= 2425 2206
refl 2424
law 2427
subst 2426 2248 1193 2265 2428
+ 1 677
= 2422 2430
refl 2421
law 2432
subst 2431 56 61 2295 2433
subst 2423 2424 2395 2429 2434
spec 2313 1 2319
subst 2420 2421 2395 2435 2436
= 2167 61
refl 2389
law 2439
subst 2438 2160 2186 2334 2440
subst 2417 2418 2395 2437 2441
refl 2390
law 2443
subst 2416 2389 2395 2442 2444
subst 2394 2396 2342 2415 2445
refl 2391
law 2447
subst 2393 2390 2342 2446 2448
+ 1 2168
= 2169 2450
+ 2139 2390
refl 2452
law 2453
subst 2451 2139 2178 2259 2454
subst 2177 2391 2343 2449 2455
subst 2177 2343 2181 2388 2456
subst 2177 2181 2182 2340 2457
subst 2171 99 17 2176 2458
subst 2159 2160 113 2166 2459
mp 2154 2155 2460
intro 2461
mp 2150 416 2462
intro 2463
gen 2464
mp 102 416 2465
intro 2466
dne 2467
mp 2144 416 2468
intro 2469
gen 2470
mp 117 416 2471
intro 2472
dne 2473
intro 2474
intro 2475
gen 2476
gen 2477
gen 2478
gen 2479
mp 144 2138 2480
intro 2481
+ 209 98
+ 2483 1
= 2484 119
imp 2485 80
all 2486
imp 2487 80
+ 633 113
+ 2489 1
= 2490 2483
imp 2491 80
all 2492
imp 2493 80
+ 2483 8
= 2495 119
spec 2492 8 416
+ 2489 18
= 2498 1659
+ 2161 1
= 2498 2500
= 2498 1
+ 98 209
+ 5 2503
+ 1 2504
+ 2160 99
+ 2161 1669
= 1 2507
= 2507 1
+ 2186 1659
+ 2188 2189
= 2511 1
+ 1 2503
+ 5 2513
spec 2005 1 2006
spec 32 2503 2515
+ 209 1659
+ 5 2517
+ 633 2189
+ 17 2519
= 2520 25
= 2519 1
+ 1 2483
+ 5 2489
= 2524 8
spec 2332 98 2333
refl 2523
law 2527
subst 2525 2483 2503 2526 2528
+ 633 8
+ 5 982
= 2530 2531
+ 662 8
+ 662 1
+ 5 2534
= 2533 2535
all 2536
spec 34 209 416
spec 2537 1 2538
spec 2532 98 2539
subst 2522 2523 2513 2529 2540
refl 2518
law 2542
subst 2521 2517 2513 2541 2543
+ 2188 1
+ 17 982
= 2545 2546
+ 121 1
= 2548 2002
all 2549
spec 23 5 416
spec 2550 209 2551
spec 2547 1659 2552
subst 2512 2518 2514 2544 2553
subst 2512 2514 2505 2516 2554
+ 2186 99
+ 2188 1669
= 2557 2545
refl 2556
law 2559
subst 2558 99 1659 1674 2560
+ 1 1669
= 2507 2562
refl 2506
law 2564
subst 2563 2160 2186 2334 2565
subst 2509 2556 2510 2561 2566
subst 2509 2510 2505 2555 2567
subst 2508 2506 2505 2568 2565
+ 2503 13
+ 113 633
+ 5 17
+ 2571 2572
= 2573 1
+ 1 2186
+ 98 2575
+ 5 2188
+ 113 2577
= 2578 1
+ 98 2186
+ 1 2580
+ 113 2188
+ 5 2582
= 2583 8
+ 113 25
+ 17 114
= 2585 2586
spec 1684 5 1685
spec 2587 209 2588
refl 2581
law 2590
subst 2584 2580 2504 2589 2591
+ 113 8
+ 5 114
= 2593 2594
spec 1684 1 1685
spec 2595 2186 2596
subst 2579 2581 2505 2592 2597
+ 209 13
+ 98 2599
+ 633 2572
+ 113 2601
= 2602 114
= 2601 1
+ 1 2160
+ 5 2161
= 2606 8
refl 2605
law 2608
subst 2607 2160 2186 2334 2609
spec 2532 5 2539
subst 2604 2605 2575 2610 2611
refl 2600
law 2613
subst 2603 2599 2575 2612 2614
+ 2571 1
+ 113 982
= 2616 2617
+ 2160 1
= 2619 1681
all 2620
spec 23 98 416
spec 2621 209 2622
spec 2618 13 2623
subst 2574 2600 2576 2615 2624
subst 2574 2576 2505 2598 2625
+ 2503 8
+ 2571 18
= 2628 2616
refl 2627
law 2630
subst 2629 8 13 1964 2631
+ 1 18
= 2498 2633
refl 2495
law 2635
subst 2634 2483 2503 2526 2636
subst 2502 2627 2570 2632 2637
subst 2502 2570 2505 2626 2638
subst 2502 2505 2506 2569 2639
subst 2501 99 17 2176 2640
subst 2499 2160 113 2166 2641
mp 2496 2497 2642
intro 2643
mp 2494 416 2644
intro 2645
gen 2646
mp 102 416 2647
intro 2648
dne 2649
mp 2488 416 2650
intro 2651
gen 2652
mp 117 416 2653
intro 2654
dne 2655
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
gen 2661
mp 131 2482 2662
intro 2663
= 114 17
imp 2665 80
all 2666
imp 2667 80
= 2593 17
spec 979 8 416
+ 209 18
= 2671 1
= 2671 13
= 1 113
+ 209 17
= 1 2675
refl 1669
law 2677
subst 2676 1669 98 416 2678
refl 98
law 2680
subst 2674 98 1669 2679 2681
+ 1 2189
+ 1669 1
+ 2675 5
= 1 2685
= 2685 1
+ 2189 1
+ 17 209
+ 2689 5
= 2690 1
+ 5 1115
spec 32 113 2515
+ 17 2160
= 2694 25
= 977 1118
spec 15 113 416
spec 2696 1 2697
refl 2594
law 2699
subst 2695 114 1115 2698 2700
+ 2689 1
+ 17 977
= 2702 2703
spec 2550 113 2551
spec 2704 1 2705
subst 2691 2594 2692 2701 2706
subst 2691 2692 2683 2693 2707
= 2685 13
spec 2696 5 2697
refl 2684
law 2711
subst 2709 1669 2189 2710 2712
subst 2687 2688 2683 2708 2713
subst 2686 2684 2683 2714 2712
+ 113 13
+ 209 2572
= 2717 1
+ 5 2675
= 2719 8
refl 2562
law 2721
subst 2720 1669 2189 2710 2722
all 2532
spec 34 113 416
spec 2724 1 2725
spec 1683 5 2726
subst 2718 2562 2683 2723 2727
= 2671 977
refl 2593
law 2730
subst 2729 8 13 1964 2731
subst 2672 2716 2683 2728 2732
subst 2672 2683 2684 2715 2733
subst 2673 1669 98 2682 2734
subst 2672 99 17 2176 2735
mp 2669 2670 2736
intro 2737
mp 981 416 2738
intro 2739
gen 2740
mp 102 416 2741
intro 2742
dne 2743
mp 2668 416 2744
intro 2745
gen 2746
mp 102 416 2747
intro 2748
dne 2749
intro 2750
intro 2751
gen 2752
gen 2753
gen 2754
mp 112 2664 2755
intro 2756
= 1698 1
spec 92 0 416
= 1777 1
subst 2760 5 1 416 1950
mp 2758 2759 2761
intro 2762
intro 2763
gen 2764
gen 2765
mp 97 2757 2766
intro 2767
spec 86 1 416
spec 3 1 416
mp 3 2769 2770
intro 2771
gen 2772
mp 89 2768 2773
intro 2774
= 479 1
spec 81 0 416
mp 2776 2777 1702
intro 2778
gen 2779
mp 84 2775 2780
intro 2781
+ 98 17
* 2783 5
= 2784 1
* 1 18
* 5 2783
= 2787 1
+ 2292 61
+ 2151 2195
= 2790 1
+ 67 61
+ 134 2195
+ 134 1
= 2793 2794
spec 63 1 416
spec 62 5 2796
refl 2792
law 2798
subst 2795 61 56 2797 2799
+ 1 2195
= 2790 2801
spec 62 17 2796
refl 2789
law 2804
subst 2802 2292 67 2803 2805
subst 2791 2792 74 2800 2806
* 5 99
+ 2151 56
= 2808 2809
spec 71 1 416
spec 70 17 2811
spec 2810 5 2812
subst 2788 2789 74 2807 2813
* 2783 1
* 1 2783
= 2815 2816
spec 63 18 416
spec 2817 1 2818
subst 2785 2786 74 2814 2819
gen 2820
gen 2821
gen 2822
mp 78 2782 2823
intro 2824
* 17 1930
* 17 170
+ 66 2827
= 2826 2828
imp 69 2829
all 2830
* 5 479
* 5 0
+ 56 2833
= 2832 2834
ind 69
* 17 1698
= 2837 1
= 66 1
+ 56 0
+ 66 0
= 2841 313
* 17 0
= 1 2843
mul0 5
law 2845
refl 2833
law 2847
subst 2844 2833 0 2846 2848
refl 2840
law 2850
subst 2842 0 2833 2849 2851
= 1 2841
add0 56
law 2854
subst 2853 2840 56 2855 2851
subst 2839 2840 2834 2852 2856
= 2837 67
refl 2832
law 2859
subst 2858 479 1 1702 2860
subst 2838 56 2834 2857 2861
mp 2835 2836 2862
* 98 1944
= 2864 1
* 17 9
s 18
* 98 2867
= 2868 1
+ 65 17
* 98 18
+ 2871 98
= 2872 1
+ 68 17
* 98 17
+ 2875 134
+ 2876 98
= 2877 1
+ 67 17
+ 66 2879
+ 134 98
+ 2875 2881
+ 2875 1
= 2882 2883
* 98 6
= 1 2885
mulS 17 1
law 2887
refl 2827
law 2889
subst 2886 2827 2879 2888 2890
refl 2880
law 2892
subst 2884 2879 2827 2891 2893
+ 2876 1
+ 2875 2794
= 2895 2896
+ 236 5
+ 2898 1
+ 236 8
= 2899 2900
all 2901
spec 23 66 416
spec 2902 67 2903
spec 2897 17 2904
subst 2878 2880 2828 2894 2905
= 2872 1659
refl 2870
law 2908
subst 2907 65 68 416 2909
subst 2873 2874 2828 2906 2910
mulS 17 8
law 2912
subst 2869 2870 2828 2911 2913
= 2864 276
addS 5 1
law 2916
refl 2826
law 2918
subst 2915 1930 9 2917 2919
subst 2865 2866 2828 2914 2920
intro 2921
gen 2922
mp 2831 2863 2923
gen 2924
gen 2925
mp 72 2825 2926
intro 2927
* 5 170
* 170 5
= 2929 2930
imp 62 2931
all 2932
* 1 0
= 2934 48
ind 62
= 2833 1
* 0 5
= 1 2938
spec 49 1 416
refl 48
law 2941
subst 2939 48 0 2940 2942
mul0 1
law 2944
subst 2937 0 48 2943 2945
mp 2935 2936 2946
* 17 6
= 2948 1
+ 56 5
+ 66 17
= 2951 1
+ 61 5
* 6 17
= 1 2954
spec 59 1 416
spec 58 5 2956
refl 2930
law 2958
subst 2955 2930 2953 2957 2959
= 2951 42
refl 2950
law 2962
subst 2961 56 61 416 2963
subst 2952 2953 2930 2960 2964
mulS 5 1
law 2966
subst 2949 2950 2930 2965 2967
intro 2968
gen 2969
mp 2933 2947 2970
gen 2971
mp 64 2928 2972
intro 2973
* 6 170
+ 2929 170
= 2975 2976
imp 58 2977
all 2978
* 170 0
+ 2934 0
= 2980 2981
ind 58
* 6 0
= 2984 1
+ 2833 0
= 1 2986
add0 2934
law 2988
refl 2981
law 2990
subst 2987 2981 2934 2989 2991
= 1 2833
refl 2934
law 2994
subst 2993 2934 0 2945 2995
subst 538 2934 2981 2992 2996
mul0 170
law 2998
subst 2985 0 2981 2997 2999
mp 2982 2983 3000
* 145 6
= 3002 1
+ 55 6
+ 1015 145
= 3005 1
+ 57 6
+ 66 5
+ 3008 145
= 3009 1
+ 57 5
s 3011
+ 3008 17
s 3013
= 3014 1
+ 2950 1
s 3016
+ 2951 5
s 3018
= 3019 1
+ 2950 170
+ 2951 6
= 3022 1932
= 1 2948
refl 2929
law 3025
subst 3024 2929 2950 2967 3026
refl 3021
law 3028
subst 3023 2950 2929 3027 3029
= 1 3022
addS 2950 1
law 3032
subst 3031 3021 3017 3033 3029
subst 3020 3021 2976 3030 3034
= 3014 170
+ 3008 1
+ 313 5
= 3037 3038
+ 2875 5
+ 3040 1
+ 2883 5
= 3041 3042
all 3043
spec 29 56 416
spec 3044 1 3045
spec 3039 5 3046
refl 3012
law 3048
subst 3036 3011 3016 3047 3049
subst 3015 3017 2976 3035 3050
addS 57 5
law 3052
subst 3010 3012 2976 3051 3053
= 3005 1936
refl 3004
law 3056
subst 3055 55 57 416 3057
subst 3006 3007 2976 3054 3058
mulS 6 1
law 3060
subst 3003 3004 2976 3059 3061
intro 3062
gen 3063
mp 2979 3001 3064
gen 3065
mp 60 2974 3066
intro 3067
* 51 170
= 3069 170
imp 53 3070
all 3071
* 51 0
= 3073 0
ind 53
mul0 51
law 3076
mp 3074 3075 3077
* 51 6
= 3079 1
+ 52 51
* 51 5
+ 3082 51
= 3083 1
+ 52 0
s 3085
+ 3082 0
s 3087
= 3088 1
s 52
s 3082
= 3091 170
refl 3090
law 3093
subst 3092 52 1 416 3094
= 3088 170
add0 52
law 3097
refl 3086
law 3099
subst 3096 3085 52 3098 3100
subst 3089 3090 170 3095 3101
addS 52 0
law 3103
subst 3084 3086 170 3102 3104
mulS 51 1
law 3106
subst 3080 3081 170 3105 3107
intro 3108
gen 3109
mp 3072 3078 3110
mp 54 3068 3111
intro 3112
* 0 170
= 3114 0
imp 49 3115
all 3116
* 0 0
= 3118 0
ind 49
mul0 0
law 3121
mp 3119 3120 3122
* 0 6
= 3124 1
+ 48 0
+ 2938 0
= 3127 1
add0 48
law 3129
subst 3128 48 0 416 3130
mulS 0 1
law 3132
subst 3125 3126 0 3131 3133
intro 3134
gen 3135
mp 3117 3123 3136
mp 50 3113 3137
intro 3138
= 99 25
imp 3140 618
= 114 8
imp 3142 711
all 3143
spec 40 17 416
spec 3144 5 3145
spec 3141 1 3146
= 121 1
= 2044 1
spec 14 5 1692
subst 3149 13 8 3150 416
subst 3148 42 8 3151 2087
mp 36 3147 3152
intro 3153
gen 3154
gen 3155
gen 3156
mp 47 3139 3157
intro 3158
+ 17 170
= 3160 1930
imp 3161 37
imp 38 3162
all 3163
= 1698 479
imp 3165 90
ind 38
subst 2760 479 1 1702 416
subst 253 1698 1 3168 1953
intro 3169
mp 3166 3167 3170
= 2039 9
inj 25 8
law 3173
+ 98 6
= 3175 1
subst 3176 1930 9 2917 416
= 1 3175
addS 17 1
law 3179
refl 3160
law 3181
subst 3178 3160 2039 3180 3182
subst 2042 3160 9 3177 3183
mp 3172 3174 3184
mp 36 416 3185
intro 3186
intro 3187
gen 3188
mp 3164 3171 3189
gen 3190
gen 3191
mp 41 3159 3192
intro 3193
+ 98 18
= 3195 1
+ 2783 5
= 3197 1
+ 2572 1
+ 17 98
+ 3200 1
+ 17 99
= 3201 3202
spec 2550 17 2551
spec 3203 1 3204
= 3197 13
spec 2055 5 2056
refl 19
law 3208
subst 3206 18 2572 3207 3209
subst 3198 3199 31 3205 3210
= 1 3197
+ 2783 1
+ 98 25
= 3213 3214
= 2684 2593
all 3216
spec 23 17 416
spec 3217 5 3218
spec 3215 1 3219
subst 3212 19 20 3220 3209
subst 3196 19 31 3211 3221
gen 3222
gen 3223
gen 3224
mp 35 3194 3225
intro 3226
+ 17 13
+ 121 17
= 1 3229
spec 3217 1 3218
spec 2549 5 3231
refl 26
law 3233
subst 3230 26 3228 3232 3234
= 3195 99
refl 20
law 3237
subst 3236 8 13 1964 3238
subst 3196 3228 26 3235 3239
subst 3198 20 26 3240 3220
gen 3241
gen 3242
gen 3243
mp 30 3227 3244
intro 3245
+ 18 170
+ 17 1930
= 3247 3248
imp 21 3249
all 3250
+ 8 0
+ 5 479
= 3252 3253
ind 21
+ 18 0
= 3256 1
= 18 25
= 1 1698
refl 479
law 3260
subst 3259 479 1 1702 3261
refl 8
law 3263
subst 3258 1 479 3262 3264
add0 8
law 3266
subst 3257 8 3253 3265 3267
mp 3254 3255 3268
+ 2783 6
= 3270 1
s 19
s 3197
= 3273 1
s 20
s 3195
= 3276 1
+ 17 9
+ 98 2867
= 3279 99
= 1 1944
subst 3281 1930 9 2917 2012
refl 3278
law 3283
subst 3280 9 1930 3282 3284
= 1 3279
addS 17 8
law 3287
subst 3286 3278 3275 3288 3284
subst 3277 3278 3248 3285 3289
= 3273 170
refl 3272
law 3292
subst 3291 19 20 416 3293
subst 3274 3275 3248 3290 3294
addS 18 1
law 3296
subst 3271 3272 3248 3295 3297
intro 3298
gen 3299
mp 3251 3269 3300
gen 3301
gen 3302
mp 24 3246 3303
intro 3304
+ 170 5
= 1930 3306
imp 14 3307
all 3308
= 479 2
ind 14
+ 0 5
= 1 3312
refl 2
law 3314
subst 3313 2 1 2770 3315
subst 2758 1 2 3316 1702
mp 3310 3311 3317
= 2867 1
s 13
+ 6 17
= 1 3321
spec 11 1 416
spec 10 5 3323
refl 3306
law 3325
subst 3322 3306 3320 3324 3326
= 2867 170
refl 9
law 3329
subst 3328 8 13 416 3330
subst 3319 3320 3306 3327 3331
subst 1945 9 3306 3332 2917
intro 3333
gen 3334
mp 3309 3318 3335
gen 3336
mp 16 3305 3337
intro 3338
+ 6 170
s 1930
= 3340 3341
imp 10 3342
all 3343
+ 170 0
= 3345 1697
ind 10
+ 6 0
= 3348 1
subst 1883 1 479 3262 1906
add0 170
law 3351
subst 3349 170 1697 3350 3352
mp 3346 3347 3353
+ 145 6
= 3355 1
s 7
s 1946
= 3358 1
s 9
s 2867
= 3361 170
refl 3360
law 3363
subst 3362 9 1930 3282 3364
= 3358 170
refl 3357
law 3367
subst 3366 7 9 416 3368
subst 3359 3360 3341 3365 3369
addS 6 1
law 3371
subst 3356 3357 3341 3370 3372
intro 3373
gen 3374
mp 3344 3354 3375
gen 3376
mp 12 3339 3377
intro 3378
+ 0 170
= 3380 170
imp 3 3381
all 3382
+ 0 0
= 3384 0
ind 3
add0 0
law 3387
mp 3385 3386 3388
+ 0 6
= 3390 1
s 2
s 3312
= 3393 170
refl 3392
law 3395
subst 3394 2 1 416 3396
addS 0 1
law 3398
subst 3391 3392 170 3397 3399
intro 3400
gen 3401
mp 3383 3389 3402
mp 4 3379 3403"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = (Nat.succ (Nat.succ 0)))) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n0) = (Nat.succ (Nat.succ 0))))))) → (n0 = 0))) :=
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
