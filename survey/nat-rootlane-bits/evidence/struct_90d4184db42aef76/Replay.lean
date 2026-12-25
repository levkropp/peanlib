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
= 10 3
= 1 3
imp 11 12
+ 4 1
= 14 10
imp 15 6
all 16
imp 17 6
v n1
s 19
+ 20 1
= 21 10
imp 22 6
all 23
imp 24 6
* 10 19
+ 26 1
* 10 0
v n3
+ 28 29
= 27 30
imp 31 6
imp 25 32
imp 33 6
imp 34 6
all 35
imp 36 6
imp 18 37
imp 38 6
imp 13 39
imp 40 6
= 1 19
imp 41 42
all 43
imp 9 44
all 45
all 46"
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
imp 188 105
imp 109 201
all 202
all 203
= 5 20
imp 205 95
all 206
imp 207 95
imp 208 100
= 28 1
imp 210 95
all 211
imp 212 95
imp 213 175
imp 214 95
imp 209 215
imp 216 95
= 0 8
imp 217 218
all 219
all 220
= 10 20
imp 222 95
all 223
imp 224 95
imp 184 225
all 226
all 227
= 113 8
= 20 0
+ 113 20
= 231 11
imp 230 232
imp 229 233
all 234
all 235
all 236
all 237
+ 57 0
= 177 239
all 240
* 1 20
+ 242 0
= 8 243
imp 105 244
all 245
all 246
all 247
v n6
v n5
+ 249 250
= 251 20
+ 128 113
= 253 8
* 249 0
+ 255 128
* 250 0
+ 257 113
+ 256 258
+ 76 8
= 259 260
imp 254 261
imp 252 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
imp 196 95
imp 271 188
all 272
all 273
* 113 20
= 275 65
imp 230 276
imp 229 277
all 278
all 279
all 280
all 281
* 250 128
= 283 20
* 250 113
= 285 8
* 128 0
+ 287 113
* 250 288
= 289 260
imp 286 290
imp 284 291
all 292
all 293
all 294
all 295
all 296
all 297
= 5 113
imp 299 95
all 300
imp 301 95
imp 302 205
= 114 1
imp 304 95
all 305
imp 306 95
imp 307 175
imp 308 95
imp 303 309
imp 310 95
= 0 20
imp 311 312
hyp
spec 220 8 314
spec 313 0 315
s 57
= 317 1
imp 318 175
= 239 317
imp 320 95
all 321
imp 322 95
= 10 317
imp 324 95
all 325
imp 326 95
* 317 8
+ 328 0
* 317 20
+ 330 113
= 329 331
imp 332 95
imp 327 333
imp 334 95
imp 335 95
all 336
imp 337 95
imp 323 338
+ 1 8
= 340 20
+ 1 20
= 114 342
imp 343 95
all 344
imp 345 95
+ 342 0
= 347 113
imp 348 95
all 349
imp 350 95
+ 1 113
+ 352 0
= 353 8
imp 354 95
all 355
imp 356 95
= 11 352
imp 358 95
all 359
imp 360 95
= 342 0
imp 361 362
imp 357 363
spec 203 340 314
spec 364 20 365
s 113
+ 367 0
= 368 342
imp 369 95
all 370
imp 371 95
imp 372 95
s 128
+ 374 0
= 375 8
imp 376 95
all 377
imp 378 95
imp 379 95
= 11 128
imp 381 95
all 382
imp 383 95
imp 380 384
spec 273 20 314
spec 385 340 386
* 317 113
+ 388 128
+ 57 389
* 342 317
+ 390 391
s 392
+ 393 0
= 394 392
imp 395 95
all 396
imp 397 95
+ 57 331
* 340 317
+ 399 400
spec 173 401 314
+ 330 8
+ 128 403
* 367 317
+ 404 405
+ 406 0
= 407 392
imp 408 95
all 409
imp 410 95
= 394 406
imp 412 95
all 413
imp 414 95
* 317 128
+ 416 250
+ 57 417
* 352 317
+ 418 419
s 420
+ 421 0
+ 388 20
+ 250 423
* 374 317
+ 424 425
= 422 426
imp 427 95
all 428
imp 429 95
+ 426 0
= 431 8
imp 432 95
all 433
imp 434 95
= 422 8
imp 436 95
all 437
imp 438 95
imp 435 439
imp 430 440
* 317 250
+ 442 249
+ 57 443
+ 1 128
* 445 317
+ 444 446
s 447
+ 448 0
= 449 20
imp 450 95
all 451
imp 452 95
= 449 8
imp 454 95
all 455
imp 456 95
imp 109 457
imp 453 458
all 459
+ 113 329
* 160 317
+ 461 462
s 401
spec 126 464 314
spec 460 463 465
spec 441 401 466
+ 464 0
= 468 463
spec 413 0 314
+ 393 8
= 471 0
* 57 113
+ 473 317
+ 330 474
+ 328 475
+ 61 476
= 0 406
= 406 0
+ 473 1
+ 242 480
+ 328 481
+ 61 482
* 1 8
* 1 113
+ 485 317
+ 330 486
+ 484 487
+ 54 488
+ 483 489
+ 482 488
= 491 476
+ 57 1
= 493 57
* 57 128
+ 495 1
+ 485 496
+ 330 497
* 1 128
+ 499 317
+ 388 500
+ 242 501
+ 498 502
+ 495 317
+ 388 504
+ 330 505
= 503 506
+ 61 498
+ 54 502
+ 508 509
+ 61 506
= 510 511
imp 507 512
imp 494 513
* 57 250
+ 515 1
+ 499 516
+ 388 517
* 1 250
+ 519 317
+ 416 520
+ 485 521
+ 518 522
= 523 8
+ 61 518
+ 54 522
+ 525 526
+ 61 8
= 527 528
imp 524 529
imp 494 530
all 531
= 493 20
* 57 249
+ 534 1
+ 519 535
+ 416 536
* 1 249
+ 538 317
+ 442 539
+ 499 540
+ 537 541
= 542 8
+ 61 537
+ 54 541
+ 544 545
= 546 260
imp 543 547
imp 533 548
all 549
all 550
v n7
* 57 552
+ 553 1
+ 538 554
+ 442 555
+ 556 113
= 557 8
+ 61 556
+ 54 113
+ 559 560
= 561 260
imp 558 562
imp 533 563
all 564
all 565
all 566
+ 61 128
+ 568 560
= 569 260
imp 254 570
imp 533 571
all 572
all 573
all 574
all 575
+ 57 250
= 577 20
+ 568 258
= 579 260
imp 254 580
imp 578 581
all 582
all 583
all 584
all 585
all 586
spec 269 57 314
spec 587 1 588
spec 576 482 589
spec 567 488 590
spec 551 57 591
spec 532 476 592
spec 514 0 593
spec 3 57 314
mp 494 594 595
+ 481 487
= 597 475
+ 317 1
= 599 317
+ 497 501
= 601 505
* 317 0
+ 603 497
+ 54 501
+ 604 605
+ 603 505
= 606 607
imp 602 608
imp 600 609
+ 517 521
= 611 8
+ 603 517
+ 54 521
+ 613 614
+ 603 8
= 615 616
imp 612 617
imp 600 618
all 619
= 599 20
+ 536 540
= 622 8
+ 603 536
+ 54 540
+ 624 625
= 626 260
imp 623 627
imp 621 628
all 629
all 630
+ 555 113
= 632 8
+ 603 555
+ 634 560
= 635 260
imp 633 636
imp 621 637
all 638
all 639
all 640
+ 603 128
+ 642 560
= 643 260
imp 254 644
imp 621 645
all 646
all 647
all 648
all 649
+ 317 250
= 651 20
+ 642 258
= 653 260
imp 254 654
imp 652 655
all 656
all 657
all 658
all 659
all 660
spec 269 317 314
spec 661 1 662
spec 650 481 663
spec 641 487 664
spec 631 317 665
spec 620 475 666
spec 610 8 667
spec 3 317 314
mp 600 668 669
+ 480 486
= 671 474
+ 1 317
= 673 317
+ 496 500
= 675 504
+ 54 496
+ 603 500
+ 677 678
+ 603 504
= 679 680
imp 676 681
imp 674 682
+ 516 520
= 684 8
+ 54 516
+ 603 520
+ 686 687
= 688 616
imp 685 689
imp 674 690
all 691
= 673 20
+ 535 539
= 694 8
+ 54 535
+ 603 539
+ 696 697
= 698 260
imp 695 699
imp 693 700
all 701
all 702
+ 554 113
= 704 8
+ 54 554
+ 603 113
+ 706 707
= 708 260
imp 705 709
imp 693 710
all 711
all 712
all 713
+ 54 128
+ 715 707
= 716 260
imp 254 717
imp 693 718
all 719
all 720
all 721
all 722
+ 1 250
= 724 20
+ 715 258
= 726 260
imp 254 727
imp 725 728
all 729
all 730
all 731
all 732
all 733
spec 269 1 314
spec 734 317 735
spec 723 480 736
spec 714 486 737
spec 703 317 738
spec 692 474 739
spec 683 20 740
spec 6 317 314
mp 674 741 742
+ 61 1
+ 54 317
+ 744 745
+ 61 317
= 746 747
imp 674 748
imp 494 749
= 673 8
= 746 528
imp 751 752
imp 494 753
all 754
= 746 260
imp 751 756
imp 533 757
all 758
all 759
= 352 8
+ 744 560
= 762 260
imp 761 763
imp 533 764
all 765
all 766
all 767
spec 576 1 589
spec 768 317 769
spec 760 57 770
spec 755 317 771
spec 750 113 772
mp 494 773 595
mp 674 774 742
mp 672 743 775
mp 598 670 776
mp 492 596 777
= 462 489
= 461 483
* 57 8
+ 781 498
= 404 782
= 405 0
+ 782 0
= 406 785
imp 784 786
imp 783 787
= 424 8
= 425 0
= 426 11
imp 790 791
imp 789 792
all 793
+ 416 113
+ 249 795
= 796 8
+ 796 20
= 798 11
imp 230 799
imp 797 800
all 801
all 802
spec 237 461 314
spec 803 462 804
spec 794 483 805
spec 788 489 806
= 404 0
+ 484 481
+ 54 809
+ 485 1
+ 242 811
+ 328 812
+ 61 813
+ 810 814
+ 809 813
= 816 482
+ 1 57
= 818 57
+ 242 497
+ 499 1
+ 485 821
+ 330 822
+ 820 823
= 824 498
+ 54 820
+ 61 823
+ 826 827
= 828 508
imp 825 829
imp 819 830
+ 485 517
+ 519 1
+ 499 833
+ 388 834
+ 832 835
= 836 8
+ 54 832
+ 61 835
+ 838 839
= 840 528
imp 837 841
imp 819 842
all 843
= 818 20
+ 499 536
+ 538 1
+ 519 847
+ 416 848
+ 846 849
= 850 8
+ 54 846
+ 61 849
+ 852 853
= 854 260
imp 851 855
imp 845 856
all 857
all 858
+ 519 555
+ 860 113
= 861 8
+ 54 860
+ 61 113
+ 863 864
= 865 260
imp 862 866
imp 845 867
all 868
all 869
all 870
+ 715 864
= 872 260
imp 254 873
imp 845 874
all 875
all 876
all 877
all 878
spec 734 57 735
spec 879 809 880
spec 871 813 881
spec 859 57 882
spec 844 482 883
spec 831 0 884
spec 6 57 314
mp 819 885 886
+ 481 812
= 888 481
+ 497 822
= 890 497
+ 54 497
+ 603 822
+ 892 893
= 894 604
imp 891 895
imp 674 896
+ 517 834
= 898 8
+ 54 517
+ 603 834
+ 900 901
= 902 616
imp 899 903
imp 674 904
all 905
+ 536 848
= 907 8
+ 54 536
+ 603 848
+ 909 910
= 911 260
imp 908 912
imp 693 913
all 914
all 915
+ 54 555
+ 917 707
= 918 260
imp 633 919
imp 693 920
all 921
all 922
all 923
spec 723 481 736
spec 924 812 925
spec 916 317 926
spec 906 481 927
spec 897 8 928
mp 674 929 742
+ 480 811
= 931 480
+ 1 1
= 933 1
+ 496 821
= 935 496
+ 54 821
+ 677 937
= 938 677
imp 936 939
imp 934 940
+ 516 833
= 942 8
+ 54 833
+ 686 944
+ 54 8
= 945 946
imp 943 947
imp 934 948
all 949
= 933 20
+ 535 847
= 952 8
+ 54 847
+ 696 954
= 955 260
imp 953 956
imp 951 957
all 958
all 959
+ 706 560
= 961 260
imp 705 962
imp 951 963
all 964
all 965
all 966
+ 715 560
= 968 260
imp 254 969
imp 951 970
all 971
all 972
all 973
all 974
spec 734 1 735
spec 975 480 976
spec 967 811 977
spec 960 1 978
spec 950 480 979
spec 941 20 980
spec 3 1 314
mp 934 981 982
+ 54 1
+ 744 984
= 985 744
imp 934 986
imp 494 987
= 933 8
= 985 528
imp 989 990
imp 494 991
all 992
= 985 260
imp 989 994
imp 533 995
all 996
all 997
spec 768 1 769
spec 998 57 999
spec 993 1 1000
spec 988 113 1001
mp 494 1002 595
mp 934 1003 982
mp 932 983 1004
mp 889 930 1005
mp 817 887 1006
= 329 814
= 113 810
+ 484 820
= 128 1010
= 403 0
+ 1010 0
= 404 1013
imp 1012 1014
imp 1011 1015
= 250 8
= 423 0
= 424 11
imp 1018 1019
imp 1017 1020
all 1021
= 249 8
+ 249 20
= 1024 11
imp 230 1025
imp 1023 1026
all 1027
all 1028
spec 237 113 314
spec 1029 329 1030
spec 1022 810 1031
spec 1016 814 1032
= 0 1010
= 1010 0
spec 6 113 314
+ 1 809
+ 1 820
= 1038 5
= 820 0
+ 1 481
+ 1 497
= 1042 5
= 497 0
+ 1 480
+ 1 496
= 1046 5
= 496 0
+ 113 1
add0 113
law 1050
= 496 2
spec 62 113 314
refl 480
law 1054
subst 1052 473 113 1053 1055
subst 1048 1049 113 1051 1056
refl 1045
law 1058
subst 1047 480 113 1057 1059
+ 0 496
= 497 1061
spec 55 20 314
refl 481
law 1064
subst 1062 242 1 1063 1065
subst 1044 1045 352 1060 1066
subst 1044 352 113 1036 1067
refl 1041
law 1069
subst 1043 481 113 1068 1070
+ 0 497
= 820 1072
spec 55 8 314
refl 809
law 1075
subst 1073 484 1 1074 1076
subst 1040 1041 352 1071 1077
subst 1040 352 113 1036 1078
refl 1037
law 1080
subst 1039 809 113 1079 1081
+ 0 820
= 1010 1083
spec 55 0 314
refl 810
law 1086
subst 1084 54 1 1085 1087
subst 1035 1037 352 1082 1088
subst 1035 352 113 1036 1089
subst 1034 810 113 1090 1087
mp 1009 1033 1091
+ 54 813
+ 484 812
+ 61 1094
+ 1093 1095
+ 813 1094
= 1097 813
+ 242 822
+ 823 1099
= 1100 823
+ 54 823
+ 61 1099
+ 1102 1103
= 1104 827
imp 1101 1105
imp 819 1106
+ 485 834
+ 835 1108
= 1109 8
+ 54 835
+ 61 1108
+ 1111 1112
= 1113 528
imp 1110 1114
imp 819 1115
all 1116
+ 499 848
+ 849 1118
= 1119 8
+ 54 849
+ 61 1118
+ 1121 1122
= 1123 260
imp 1120 1124
imp 845 1125
all 1126
all 1127
* 1 552
+ 1129 1
+ 538 1130
+ 442 1131
+ 1132 113
= 1133 8
+ 54 1132
+ 1135 864
= 1136 260
imp 1134 1137
imp 845 1138
all 1139
all 1140
all 1141
spec 879 813 880
spec 1142 1094 1143
spec 1128 57 1144
spec 1117 813 1145
spec 1107 0 1146
mp 819 1147 886
+ 812 812
= 1149 812
+ 822 822
= 1151 822
+ 54 822
+ 893 1153
= 1154 893
imp 1152 1155
imp 600 1156
+ 834 834
= 1158 8
+ 54 834
+ 901 1160
= 1161 616
imp 1159 1162
imp 600 1163
all 1164
+ 848 848
= 1166 8
+ 54 848
+ 910 1168
= 1169 260
imp 1167 1170
imp 621 1171
all 1172
all 1173
+ 1131 113
= 1175 8
+ 603 1131
+ 1177 560
= 1178 260
imp 1176 1179
imp 621 1180
all 1181
all 1182
all 1183
spec 650 812 663
spec 1184 812 1185
spec 1174 317 1186
spec 1165 812 1187
spec 1157 8 1188
mp 600 1189 669
+ 811 811
= 1191 811
+ 821 821
= 1193 821
+ 937 937
= 1195 937
imp 1194 1196
imp 934 1197
+ 833 833
= 1199 8
+ 944 944
= 1201 946
imp 1200 1202
imp 934 1203
all 1204
+ 847 847
= 1206 8
+ 954 954
= 1208 260
imp 1207 1209
imp 951 1210
all 1211
all 1212
+ 1130 113
= 1214 8
+ 54 1130
+ 1216 560
= 1217 260
imp 1215 1218
imp 951 1219
all 1220
all 1221
all 1222
spec 975 811 976
spec 1223 811 1224
spec 1213 1 1225
spec 1205 811 1226
spec 1198 20 1227
mp 934 1228 982
+ 984 984
= 1230 984
imp 934 1231
imp 934 1232
= 1230 946
imp 989 1234
imp 934 1235
all 1236
= 1230 260
imp 989 1238
imp 951 1239
all 1240
all 1241
+ 984 560
= 1243 260
imp 761 1244
imp 951 1245
all 1246
all 1247
all 1248
spec 975 1 976
spec 1249 1 1250
spec 1242 1 1251
spec 1237 1 1252
spec 1233 113 1253
mp 934 1254 982
mp 934 1255 982
mp 1192 1229 1256
mp 1150 1190 1257
mp 1098 1148 1258
= 0 1095
= 328 1093
+ 484 823
= 330 1262
+ 1262 0
= 403 1264
imp 105 1265
imp 1263 1266
= 388 8
= 423 11
imp 230 1269
imp 1268 1270
all 1271
= 416 8
+ 416 20
= 1274 11
imp 230 1275
imp 1273 1276
all 1277
all 1278
spec 237 328 314
spec 1279 0 1280
spec 1272 1093 1281
spec 1267 1095 1282
= 330 0
+ 781 812
+ 54 1285
* 317 1286
* 317 1285
= 1288 813
* 317 1
= 1290 1
* 57 20
+ 1292 822
* 317 1293
= 1294 823
+ 54 1293
* 317 1296
= 1297 1102
imp 1295 1298
imp 1291 1299
+ 473 834
* 317 1301
= 1302 8
+ 54 1301
* 317 1304
= 1305 946
imp 1303 1306
imp 1291 1307
all 1308
= 1290 20
+ 495 848
* 317 1311
= 1312 8
+ 54 1311
* 317 1314
= 1315 260
imp 1313 1316
imp 1310 1317
all 1318
all 1319
* 317 560
= 1321 260
imp 1268 1322
imp 1310 1323
all 1324
all 1325
all 1326
= 416 20
* 317 288
= 1329 260
imp 1268 1330
imp 1328 1331
all 1332
all 1333
all 1334
all 1335
spec 297 317 314
spec 1336 1 1337
spec 1327 1285 1338
spec 1320 1 1339
spec 1309 813 1340
spec 1300 0 1341
spec 52 317 314
mp 1291 1342 1343
* 317 812
= 1345 812
* 317 57
= 1347 317
* 317 822
= 1349 822
+ 61 822
* 317 1351
= 1352 893
imp 1350 1353
imp 1348 1354
* 317 834
= 1356 8
+ 61 834
* 317 1358
= 1359 616
imp 1357 1360
imp 1348 1361
all 1362
= 1347 20
* 317 848
= 1365 8
+ 61 848
* 317 1367
= 1368 260
imp 1366 1369
imp 1364 1370
all 1371
all 1372
* 317 864
= 1374 260
imp 1268 1375
imp 1364 1376
all 1377
all 1378
all 1379
spec 1336 57 1337
spec 1380 812 1381
spec 1373 317 1382
spec 1363 812 1383
spec 1355 8 1384
spec 59 317 314
mp 1348 1385 1386
* 317 811
= 1388 811
* 317 821
= 1390 821
* 317 937
= 1392 937
imp 1391 1393
imp 1291 1394
* 317 833
= 1396 8
* 317 944
= 1398 946
imp 1397 1399
imp 1291 1400
all 1401
* 317 847
= 1403 8
* 317 954
= 1405 260
imp 1404 1406
imp 1310 1407
all 1408
all 1409
spec 1327 811 1338
spec 1410 1 1411
spec 1402 811 1412
spec 1395 20 1413
mp 1291 1414 1343
* 317 984
= 1416 984
imp 1291 1417
imp 1291 1418
= 1290 8
= 1416 946
imp 1420 1421
imp 1291 1422
all 1423
= 1416 260
imp 1420 1425
imp 1310 1426
all 1427
all 1428
spec 1327 1 1338
spec 1429 1 1430
spec 1424 1 1431
spec 1419 113 1432
mp 1291 1433 1343
mp 1291 1434 1343
mp 1389 1415 1435
mp 1346 1387 1436
mp 1289 1344 1437
= 8 1286
= 317 317
= 330 603
imp 230 1441
imp 1440 1442
= 317 8
= 113 0
= 388 65
imp 1445 1446
imp 1444 1447
all 1448
= 330 65
imp 230 1450
imp 1444 1451
all 1452
all 1453
spec 281 317 314
spec 1454 8 1455
spec 1449 317 1456
spec 1443 1286 1457
refl 317
law 1459
mp 1440 1458 1460
+ 484 1293
= 0 1462
= 1462 0
spec 6 8 314
+ 1 1285
+ 1 1293
= 1467 5
= 1293 0
+ 8 1
add0 8
law 1471
+ 8 812
+ 20 822
= 1474 28
= 822 0
add0 1
law 1477
+ 1 811
+ 1 821
= 1480 5
= 821 0
= 821 2
spec 55 113 314
refl 811
law 1485
subst 1483 485 1 1484 1486
subst 1482 933 1 1478 1487
refl 1479
law 1489
subst 1481 811 1 1488 1490
+ 0 821
= 822 1492
refl 812
law 1494
subst 1493 242 1 1063 1495
subst 1476 1479 933 1491 1496
subst 1476 933 1 1478 1497
refl 1473
law 1499
subst 1475 812 1 1498 1500
+ 0 822
= 1293 1502
spec 62 8 314
refl 1285
law 1505
subst 1503 781 8 1504 1506
subst 1469 1473 1470 1501 1507
subst 1469 1470 8 1472 1508
refl 1466
law 1510
subst 1468 1285 8 1509 1511
+ 0 1293
= 1462 1513
refl 1286
law 1515
subst 1514 54 1 1085 1516
subst 1464 1466 340 1512 1517
subst 1464 340 8 1465 1518
subst 1463 1286 8 1519 1516
mp 1439 1461 1520
subst 1284 1287 1093 1438 1521
mp 1261 1283 1522
+ 781 1099
= 0 1524
= 1524 0
add0 0
law 1527
+ 0 1094
+ 8 1099
= 1530 11
= 1099 0
+ 1 812
+ 1 822
= 1534 5
refl 1533
law 1536
subst 1535 812 1 1498 1537
= 1099 1502
refl 1094
law 1540
subst 1539 484 1 1074 1541
subst 1532 1533 933 1538 1542
subst 1532 933 1 1478 1543
refl 1529
law 1545
subst 1531 1094 1 1544 1546
+ 0 1099
= 1524 1548
spec 62 0 314
refl 1095
law 1551
subst 1549 61 0 1550 1552
subst 1526 1529 2 1547 1553
subst 1526 2 0 1528 1554
subst 1525 1095 0 1555 1552
mp 1260 1523 1556
subst 1012 1096 814 1259 1557
mp 1008 1092 1558
subst 808 815 483 1007 1559
mp 780 807 1560
* 317 160
* 317 367
= 1563 0
+ 485 57
+ 1292 1565
+ 484 1566
+ 54 1567
* 317 1568
* 317 1567
= 1570 488
+ 499 57
+ 473 1572
+ 242 1573
* 317 1574
= 1575 502
+ 54 1574
* 317 1577
= 1578 509
imp 1576 1579
imp 1291 1580
+ 519 57
+ 495 1582
+ 485 1583
* 317 1584
= 1585 8
+ 54 1584
* 317 1587
= 1588 946
imp 1586 1589
imp 1291 1590
all 1591
+ 538 57
+ 515 1593
+ 499 1594
* 317 1595
= 1596 8
+ 54 1595
* 317 1598
= 1599 260
imp 1597 1600
imp 1310 1601
all 1602
all 1603
spec 1327 1567 1338
spec 1604 1 1605
spec 1592 488 1606
spec 1581 0 1607
mp 1291 1608 1343
* 317 1566
= 1610 487
* 317 1573
= 1612 501
+ 54 1573
* 317 1614
= 1615 605
imp 1613 1616
imp 1291 1617
* 317 1583
= 1619 8
+ 54 1583
* 317 1621
= 1622 946
imp 1620 1623
imp 1291 1624
all 1625
* 317 1594
= 1627 8
+ 54 1594
* 317 1629
= 1630 260
imp 1628 1631
imp 1310 1632
all 1633
all 1634
spec 1327 1566 1338
spec 1635 1 1636
spec 1626 487 1637
spec 1618 8 1638
mp 1291 1639 1343
* 317 1565
= 1641 486
* 317 1572
= 1643 500
+ 61 1572
* 317 1645
= 1646 678
imp 1644 1647
imp 1348 1648
* 317 1582
= 1650 8
+ 61 1582
* 317 1652
= 1653 616
imp 1651 1654
imp 1348 1655
all 1656
* 317 1593
= 1658 8
+ 61 1593
* 317 1660
= 1661 260
imp 1659 1662
imp 1364 1663
all 1664
all 1665
spec 1380 1565 1381
spec 1666 317 1667
spec 1657 486 1668
spec 1649 20 1669
mp 1348 1670 1386
+ 54 57
* 317 1672
= 1673 745
imp 1348 1674
imp 1291 1675
= 1347 8
= 1673 946
imp 1677 1678
imp 1291 1679
all 1680
= 1673 260
imp 1677 1682
imp 1310 1683
all 1684
all 1685
spec 1327 57 1338
spec 1686 1 1687
spec 1681 317 1688
spec 1676 113 1689
mp 1291 1690 1343
mp 1348 1691 1386
mp 1642 1671 1692
mp 1611 1640 1693
mp 1571 1609 1694
= 160 1568
= 367 0
= 1563 603
imp 1697 1698
imp 1440 1699
= 374 0
* 317 374
= 1702 65
imp 1701 1703
imp 1444 1704
all 1705
spec 1454 160 1455
spec 1706 317 1707
spec 1700 1568 1708
mp 1440 1709 1460
+ 57 20
+ 57 113
= 1712 0
+ 242 1565
+ 484 1714
+ 54 1715
+ 1292 811
+ 484 1717
+ 54 1718
+ 1716 1719
+ 1715 1718
= 1721 1567
+ 485 1572
+ 242 1723
+ 473 821
+ 242 1725
+ 1724 1726
= 1727 1574
+ 54 1724
+ 54 1726
+ 1729 1730
= 1731 1577
imp 1728 1732
imp 934 1733
+ 499 1582
+ 485 1735
+ 495 833
+ 485 1737
+ 1736 1738
= 1739 8
+ 54 1736
+ 54 1738
+ 1741 1742
= 1743 946
imp 1740 1744
imp 934 1745
all 1746
+ 519 1593
+ 499 1748
+ 515 847
+ 499 1750
+ 1749 1751
= 1752 8
+ 54 1749
+ 54 1751
+ 1754 1755
= 1756 260
imp 1753 1757
imp 951 1758
all 1759
all 1760
+ 1129 57
+ 538 1762
+ 519 1763
+ 1764 113
= 1765 8
+ 54 1764
+ 1767 560
= 1768 260
imp 1766 1769
imp 951 1770
all 1771
all 1772
all 1773
spec 975 1715 976
spec 1774 1718 1775
spec 1761 1 1776
spec 1747 1567 1777
spec 1734 0 1778
mp 934 1779 982
+ 1714 1717
= 1781 1566
+ 1723 1725
= 1783 1573
+ 54 1723
+ 54 1725
+ 1785 1786
= 1787 1614
imp 1784 1788
imp 934 1789
+ 1735 1737
= 1791 8
+ 54 1735
+ 54 1737
+ 1793 1794
= 1795 946
imp 1792 1796
imp 934 1797
all 1798
+ 1748 1750
= 1800 8
+ 54 1748
+ 54 1750
+ 1802 1803
= 1804 260
imp 1801 1805
imp 951 1806
all 1807
all 1808
+ 1763 113
= 1810 8
+ 54 1763
+ 1812 560
= 1813 260
imp 1811 1814
imp 951 1815
all 1816
all 1817
all 1818
spec 975 1714 976
spec 1819 1717 1820
spec 1809 1 1821
spec 1799 1566 1822
spec 1790 8 1823
mp 934 1824 982
+ 1565 811
= 1826 1565
+ 1572 821
= 1828 1572
+ 54 1572
+ 61 821
+ 1830 1831
= 1832 1645
imp 1829 1833
imp 819 1834
+ 1582 833
= 1836 8
+ 54 1582
+ 61 833
+ 1838 1839
= 1840 528
imp 1837 1841
imp 819 1842
all 1843
+ 1593 847
= 1845 8
+ 54 1593
+ 61 847
+ 1847 1848
= 1849 260
imp 1846 1850
imp 845 1851
all 1852
all 1853
+ 1762 113
= 1855 8
+ 54 1762
+ 1857 864
= 1858 260
imp 1856 1859
imp 845 1860
all 1861
all 1862
all 1863
spec 879 1565 880
spec 1864 811 1865
spec 1854 57 1866
spec 1844 1565 1867
spec 1835 20 1868
mp 819 1869 886
+ 1672 984
= 1871 1672
imp 494 1872
imp 934 1873
= 493 8
= 1871 946
imp 1875 1876
imp 934 1877
all 1878
= 1871 260
imp 1875 1880
imp 951 1881
all 1882
all 1883
= 1712 8
+ 1672 560
= 1886 260
imp 1885 1887
imp 951 1888
all 1889
all 1890
all 1891
spec 975 57 976
spec 1892 1 1893
spec 1884 1 1894
spec 1879 57 1895
spec 1874 113 1896
mp 934 1897 982
mp 494 1898 595
mp 1827 1870 1899
mp 1782 1825 1900
mp 1722 1780 1901
= 20 1719
= 57 1716
+ 484 1724
= 57 1905
+ 1905 0
= 1712 1907
imp 1445 1908
imp 1906 1909
= 57 8
= 128 0
+ 57 128
= 1913 11
imp 1912 1914
imp 1911 1915
all 1916
= 1711 11
imp 230 1918
imp 1911 1919
all 1920
all 1921
spec 237 57 314
spec 1922 20 1923
spec 1917 1716 1924
spec 1910 1719 1925
= 57 1715
= 57 0
+ 484 0
= 57 1929
imp 1928 1930
spec 247 0 314
spec 246 57 1932
spec 1931 1715 1933
= 57 1714
= 57 243
imp 1928 1936
+ 485 0
= 8 1938
imp 105 1939
all 1940
spec 247 8 314
spec 1941 57 1942
spec 1937 1714 1943
= 57 1565
= 57 1938
imp 1928 1946
+ 499 0
= 8 1948
imp 105 1949
all 1950
spec 247 20 314
spec 1951 57 1952
spec 1947 1565 1953
= 57 57
= 57 1948
imp 1928 1956
+ 519 0
= 8 1958
imp 105 1959
all 1960
spec 247 113 314
spec 1961 57 1962
spec 1957 57 1963
refl 57
law 1965
mp 1955 1964 1966
mp 1945 1954 1967
mp 1935 1944 1968
mp 1927 1934 1969
mp 1904 1926 1970
+ 484 1726
= 0 1972
= 1972 0
spec 6 20 314
+ 1 1718
+ 1 1726
= 1977 5
= 1726 0
+ 1 1717
+ 1 1725
= 1981 5
= 1725 0
+ 20 1
add0 20
law 1985
+ 20 811
+ 113 821
= 1988 114
refl 1987
law 1990
subst 1989 811 1 1488 1991
= 1725 1492
spec 62 20 314
refl 1717
law 1995
subst 1993 1292 20 1994 1996
subst 1983 1987 1984 1992 1997
subst 1983 1984 20 1986 1998
refl 1980
law 2000
subst 1982 1717 20 1999 2001
+ 0 1725
= 1726 2003
refl 1718
law 2005
subst 2004 484 1 1074 2006
subst 1979 1980 342 2002 2007
subst 1979 342 20 1975 2008
refl 1976
law 2010
subst 1978 1718 20 2009 2011
+ 0 1726
= 1972 2013
refl 1719
law 2015
subst 2014 54 1 1085 2016
subst 1974 1976 342 2012 2017
subst 1974 342 20 1975 2018
subst 1973 1719 20 2019 2016
mp 1903 1971 2020
subst 1713 1720 1568 1902 2021
spec 240 20 314
subst 1697 1711 1568 2022 2023
mp 1696 1710 2024
subst 1564 1569 489 1695 2025
* 367 0
* 0 367
= 2027 2028
spec 72 160 314
spec 2029 317 2030
subst 784 1562 489 2026 2031
mp 779 1561 2032
subst 479 490 477 778 2033
refl 463
law 2035
subst 478 463 477 2034 2036
+ 54 476
+ 2038 1095
+ 476 1094
= 2040 476
+ 506 1099
= 2042 506
+ 54 506
+ 2044 1103
= 2045 511
imp 2043 2046
imp 819 2047
+ 515 317
+ 416 2049
+ 388 2050
+ 2051 1108
= 2052 8
+ 54 2051
+ 2054 1112
= 2055 528
imp 2053 2056
imp 819 2057
all 2058
+ 534 317
+ 442 2060
+ 416 2061
+ 2062 1118
= 2063 8
+ 54 2062
+ 2065 1122
= 2066 260
imp 2064 2067
imp 845 2068
all 2069
all 2070
* 317 249
+ 553 317
+ 2072 2073
+ 442 2074
+ 2075 113
= 2076 8
+ 54 2075
+ 2078 864
= 2079 260
imp 2077 2080
imp 845 2081
all 2082
all 2083
all 2084
spec 879 476 880
spec 2085 1094 2086
spec 2071 57 2087
spec 2059 476 2088
spec 2048 0 2089
mp 819 2090 886
+ 475 812
= 2092 475
+ 505 822
= 2094 505
+ 607 1153
= 2096 607
imp 2095 2097
imp 600 2098
+ 2050 834
= 2100 8
+ 603 2050
+ 2102 1160
= 2103 616
imp 2101 2104
imp 600 2105
all 2106
+ 2061 848
= 2108 8
+ 603 2061
+ 2110 1168
= 2111 260
imp 2109 2112
imp 621 2113
all 2114
all 2115
+ 2074 113
= 2117 8
+ 603 2074
+ 2119 560
= 2120 260
imp 2118 2121
imp 621 2122
all 2123
all 2124
all 2125
spec 650 475 663
spec 2126 812 2127
spec 2116 317 2128
spec 2107 475 2129
spec 2099 8 2130
mp 600 2131 669
+ 474 811
= 2133 474
+ 504 821
= 2135 504
+ 680 937
= 2137 680
imp 2136 2138
imp 600 2139
+ 2049 833
= 2141 8
+ 603 2049
+ 2143 944
= 2144 616
imp 2142 2145
imp 600 2146
all 2147
+ 2060 847
= 2149 8
+ 603 2060
+ 2151 954
= 2152 260
imp 2150 2153
imp 621 2154
all 2155
all 2156
+ 2073 113
= 2158 8
+ 603 2073
+ 2160 560
= 2161 260
imp 2159 2162
imp 621 2163
all 2164
all 2165
all 2166
spec 650 474 663
spec 2167 811 2168
spec 2157 317 2169
spec 2148 474 2170
spec 2140 20 2171
mp 600 2172 669
+ 747 984
= 2174 747
imp 600 2175
imp 494 2176
= 599 8
= 2174 528
imp 2178 2179
imp 494 2180
all 2181
= 2174 260
imp 2178 2183
imp 533 2184
all 2185
all 2186
+ 317 113
= 2188 8
+ 747 560
= 2190 260
imp 2189 2191
imp 533 2192
all 2193
all 2194
all 2195
spec 576 317 589
spec 2196 1 2197
spec 2187 57 2198
spec 2182 317 2199
spec 2177 113 2200
mp 494 2201 595
mp 600 2202 669
mp 2134 2173 2203
mp 2093 2132 2204
mp 2041 2091 2205
= 464 2038
+ 484 506
= 393 2208
+ 2208 0
= 471 2210
imp 105 2211
imp 2209 2212
= 421 8
+ 421 20
= 2215 11
imp 230 2216
imp 2214 2217
all 2218
= 448 8
+ 448 20
= 2221 11
imp 230 2222
imp 2220 2223
all 2224
all 2225
spec 237 464 314
spec 2226 0 2227
spec 2219 2038 2228
spec 2213 1095 2229
= 393 0
+ 57 401
+ 57 392
= 2233 0
+ 473 57
+ 330 2235
+ 328 2236
+ 54 2237
+ 1716 2238
+ 1715 2237
= 2240 476
+ 495 57
+ 388 2242
+ 330 2243
+ 1724 2244
= 2245 506
+ 54 2244
+ 1729 2247
= 2248 2044
imp 2246 2249
imp 934 2250
+ 515 57
+ 416 2252
+ 388 2253
+ 1736 2254
= 2255 8
+ 54 2254
+ 1741 2257
= 2258 946
imp 2256 2259
imp 934 2260
all 2261
+ 534 57
+ 442 2263
+ 416 2264
+ 1749 2265
= 2266 8
+ 54 2265
+ 1754 2268
= 2269 260
imp 2267 2270
imp 951 2271
all 2272
all 2273
spec 1774 2237 1775
spec 2274 1 2275
spec 2262 476 2276
spec 2251 0 2277
mp 934 2278 982
+ 1714 2236
= 2280 475
+ 1723 2243
= 2282 505
+ 603 2243
+ 1785 2284
= 2285 607
imp 2283 2286
imp 674 2287
+ 1735 2253
= 2289 8
+ 603 2253
+ 1793 2291
= 2292 616
imp 2290 2293
imp 674 2294
all 2295
+ 1748 2264
= 2297 8
+ 603 2264
+ 1802 2299
= 2300 260
imp 2298 2301
imp 693 2302
all 2303
all 2304
+ 1812 707
= 2306 260
imp 1811 2307
imp 693 2308
all 2309
all 2310
all 2311
spec 723 1714 736
spec 2312 2236 2313
spec 2305 317 2314
spec 2296 475 2315
spec 2288 8 2316
mp 674 2317 742
+ 1565 2235
= 2319 474
+ 1572 2242
= 2321 504
+ 603 2242
+ 1830 2323
= 2324 680
imp 2322 2325
imp 674 2326
+ 1582 2252
= 2328 8
+ 603 2252
+ 1838 2330
= 2331 616
imp 2329 2332
imp 674 2333
all 2334
+ 1593 2263
= 2336 8
+ 603 2263
+ 1847 2338
= 2339 260
imp 2337 2340
imp 693 2341
all 2342
all 2343
+ 1857 707
= 2345 260
imp 1856 2346
imp 693 2347
all 2348
all 2349
all 2350
spec 723 1565 736
spec 2351 2235 2352
spec 2344 317 2353
spec 2335 474 2354
spec 2327 20 2355
mp 674 2356 742
+ 57 57
= 2358 317
+ 61 57
+ 1672 2360
= 2361 747
imp 2359 2362
imp 819 2363
= 2358 8
= 2361 528
imp 2365 2366
imp 819 2367
all 2368
= 2361 260
imp 2365 2370
imp 845 2371
all 2372
all 2373
+ 1672 864
= 2375 260
imp 1885 2376
imp 845 2377
all 2378
all 2379
all 2380
spec 879 57 880
spec 2381 57 2382
spec 2374 57 2383
spec 2369 317 2384
spec 2364 113 2385
mp 819 2386 886
= 2358 0
s 493
= 2389 177
refl 2389
law 2391
subst 2390 493 57 595 2392
addS 57 1
law 2394
subst 2388 2389 317 2393 2395
mp 2359 2387 2396
mp 2320 2357 2397
mp 2281 2318 2398
mp 2241 2279 2399
= 401 2238
= 392 0
= 2233 1907
imp 2402 2403
imp 1906 2404
= 420 0
+ 57 420
= 2407 11
imp 2406 2408
imp 1911 2409
all 2410
spec 1922 401 1923
spec 2411 1716 2412
spec 2405 2238 2413
mp 1904 2414 1970
+ 484 2236
+ 54 2416
+ 2417 1093
+ 2416 813
= 2419 2237
+ 242 2243
+ 2421 823
= 2422 2244
+ 54 2421
+ 2424 1102
= 2425 2247
imp 2423 2426
imp 934 2427
+ 485 2253
+ 2429 835
= 2430 8
+ 54 2429
+ 2432 1111
= 2433 946
imp 2431 2434
imp 934 2435
all 2436
+ 499 2264
+ 2438 849
= 2439 8
+ 54 2438
+ 2441 1121
= 2442 260
imp 2440 2443
imp 951 2444
all 2445
all 2446
+ 553 57
+ 2072 2448
+ 519 2449
+ 2450 113
= 2451 8
+ 54 2450
+ 2453 560
= 2454 260
imp 2452 2455
imp 951 2456
all 2457
all 2458
all 2459
spec 975 2416 976
spec 2460 813 2461
spec 2447 1 2462
spec 2437 2237 2463
spec 2428 0 2464
mp 934 2465 982
+ 2236 812
= 2467 2236
+ 2243 822
= 2469 2243
+ 54 2243
+ 2471 893
= 2472 2284
imp 2470 2473
imp 674 2474
+ 2253 834
= 2476 8
+ 54 2253
+ 2478 901
= 2479 616
imp 2477 2480
imp 674 2481
all 2482
+ 2264 848
= 2484 8
+ 54 2264
+ 2486 910
= 2487 260
imp 2485 2488
imp 693 2489
all 2490
all 2491
+ 2449 113
= 2493 8
+ 54 2449
+ 2495 707
= 2496 260
imp 2494 2497
imp 693 2498
all 2499
all 2500
all 2501
spec 723 2236 736
spec 2502 812 2503
spec 2492 317 2504
spec 2483 2236 2505
spec 2475 8 2506
mp 674 2507 742
+ 2235 811
= 2509 2235
+ 2242 821
= 2511 2242
+ 2323 937
= 2513 2323
imp 2512 2514
imp 600 2515
+ 2252 833
= 2517 8
+ 2330 944
= 2519 616
imp 2518 2520
imp 600 2521
all 2522
+ 2263 847
= 2524 8
+ 2338 954
= 2526 260
imp 2525 2527
imp 621 2528
all 2529
all 2530
+ 2448 113
= 2532 8
+ 603 2448
+ 2534 560
= 2535 260
imp 2533 2536
imp 621 2537
all 2538
all 2539
all 2540
spec 650 2235 663
spec 2541 811 2542
spec 2531 317 2543
spec 2523 2235 2544
spec 2516 20 2545
mp 600 2546 669
+ 2360 984
= 2548 2360
imp 494 2549
imp 494 2550
= 2548 528
imp 1875 2552
imp 494 2553
all 2554
= 2548 260
imp 1875 2556
imp 533 2557
all 2558
all 2559
+ 2360 560
= 2561 260
imp 1885 2562
imp 533 2563
all 2564
all 2565
all 2566
spec 576 57 589
spec 2567 1 2568
spec 2560 57 2569
spec 2555 57 2570
spec 2551 113 2571
mp 494 2572 595
mp 494 2573 595
mp 2510 2547 2574
mp 2468 2508 2575
mp 2420 2466 2576
= 400 1093
= 399 2417
+ 484 2421
= 390 2580
= 391 0
+ 2580 0
= 392 2583
imp 2582 2584
imp 2581 2585
= 418 8
= 419 0
= 420 11
imp 2588 2589
imp 2587 2590
all 2591
= 444 8
+ 444 20
= 2594 11
imp 230 2595
imp 2593 2596
all 2597
all 2598
spec 237 399 314
spec 2599 400 2600
spec 2592 2417 2601
spec 2586 1093 2602
= 390 0
+ 330 480
+ 484 2605
+ 54 2606
+ 1716 2607
+ 1715 2606
= 2609 2416
+ 388 496
+ 242 2611
+ 1724 2612
= 2613 2421
+ 54 2612
+ 1729 2615
= 2616 2424
imp 2614 2617
imp 934 2618
+ 416 516
+ 485 2620
+ 1736 2621
= 2622 8
+ 54 2621
+ 1741 2624
= 2625 946
imp 2623 2626
imp 934 2627
all 2628
+ 442 535
+ 499 2630
+ 1749 2631
= 2632 8
+ 54 2631
+ 1754 2634
= 2635 260
imp 2633 2636
imp 951 2637
all 2638
all 2639
spec 1774 2606 1775
spec 2640 1 2641
spec 2629 2416 2642
spec 2619 0 2643
mp 934 2644 982
+ 1714 2605
= 2646 2236
+ 1723 2611
= 2648 2243
+ 54 2611
+ 1785 2650
= 2651 2471
imp 2649 2652
imp 934 2653
+ 1735 2620
= 2655 8
+ 54 2620
+ 1793 2657
= 2658 946
imp 2656 2659
imp 934 2660
all 2661
+ 1748 2630
= 2663 8
+ 54 2630
+ 1802 2665
= 2666 260
imp 2664 2667
imp 951 2668
all 2669
all 2670
spec 1819 2605 1820
spec 2671 1 2672
spec 2662 2236 2673
spec 2654 8 2674
mp 934 2675 982
+ 1565 480
= 2677 2235
+ 1572 496
= 2679 2242
+ 603 496
+ 1830 2681
= 2682 2323
imp 2680 2683
imp 674 2684
+ 1582 516
= 2686 8
+ 603 516
+ 1838 2688
= 2689 616
imp 2687 2690
imp 674 2691
all 2692
+ 1593 535
= 2694 8
+ 603 535
+ 1847 2696
= 2697 260
imp 2695 2698
imp 693 2699
all 2700
all 2701
spec 2351 480 2352
spec 2702 317 2703
spec 2693 2235 2704
spec 2685 20 2705
mp 674 2706 742
+ 1672 744
= 2708 2360
imp 494 2709
imp 819 2710
= 2708 528
imp 1875 2712
imp 819 2713
all 2714
= 2708 260
imp 1875 2716
imp 845 2717
all 2718
all 2719
spec 2381 1 2382
spec 2720 57 2721
spec 2715 57 2722
spec 2711 113 2723
mp 819 2724 886
mp 494 2725 595
mp 2678 2707 2726
mp 2647 2676 2727
mp 2610 2645 2728
= 331 2607
= 389 0
= 390 1907
imp 2731 2732
imp 1906 2733
= 417 0
= 418 11
imp 2735 2736
imp 1911 2737
all 2738
spec 1922 331 1923
spec 2739 1716 2740
spec 2734 2607 2741
mp 1904 2742 1970
+ 330 811
+ 484 2744
+ 54 2745
+ 2746 810
+ 2745 809
= 2748 2606
+ 388 821
+ 242 2750
+ 2751 820
= 2752 2612
+ 54 2751
+ 2754 826
= 2755 2615
imp 2753 2756
imp 934 2757
+ 416 833
+ 485 2759
+ 2760 832
= 2761 8
+ 54 2760
+ 2763 838
= 2764 946
imp 2762 2765
imp 934 2766
all 2767
+ 442 847
+ 499 2769
+ 2770 846
= 2771 8
+ 54 2770
+ 2773 852
= 2774 260
imp 2772 2775
imp 951 2776
all 2777
all 2778
+ 2072 1130
+ 519 2780
+ 2781 113
= 2782 8
+ 54 2781
+ 2784 560
= 2785 260
imp 2783 2786
imp 951 2787
all 2788
all 2789
all 2790
spec 975 2745 976
spec 2791 809 2792
spec 2779 1 2793
spec 2768 2606 2794
spec 2758 0 2795
mp 934 2796 982
+ 2744 481
= 2798 2605
+ 2750 497
= 2800 2611
+ 54 2750
+ 2802 892
= 2803 2650
imp 2801 2804
imp 934 2805
+ 2759 517
= 2807 8
+ 54 2759
+ 2809 900
= 2810 946
imp 2808 2811
imp 934 2812
all 2813
+ 2769 536
= 2815 8
+ 54 2769
+ 2817 909
= 2818 260
imp 2816 2819
imp 951 2820
all 2821
all 2822
+ 2780 113
= 2824 8
+ 54 2780
+ 2826 560
= 2827 260
imp 2825 2828
imp 951 2829
all 2830
all 2831
all 2832
spec 975 2744 976
spec 2833 481 2834
spec 2823 1 2835
spec 2814 2605 2836
spec 2806 8 2837
mp 934 2838 982
+ 811 480
= 2840 480
+ 821 496
= 2842 496
+ 603 821
+ 2844 677
= 2845 2681
imp 2843 2846
imp 600 2847
+ 833 516
= 2849 8
+ 603 833
+ 2851 686
= 2852 616
imp 2850 2853
imp 600 2854
all 2855
+ 847 535
= 2857 8
+ 603 847
+ 2859 696
= 2860 260
imp 2858 2861
imp 621 2862
all 2863
all 2864
+ 603 1130
+ 2866 560
= 2867 260
imp 1215 2868
imp 621 2869
all 2870
all 2871
all 2872
spec 650 811 663
spec 2873 480 2874
spec 2865 317 2875
spec 2856 480 2876
spec 2848 20 2877
mp 600 2878 669
+ 984 744
= 2880 744
imp 934 2881
imp 819 2882
= 2880 528
imp 989 2884
imp 819 2885
all 2886
= 2880 260
imp 989 2888
imp 845 2889
all 2890
all 2891
+ 984 864
= 2893 260
imp 761 2894
imp 845 2895
all 2896
all 2897
all 2898
spec 879 1 880
spec 2899 1 2900
spec 2892 57 2901
spec 2887 1 2902
spec 2883 113 2903
mp 819 2904 886
mp 934 2905 982
mp 2841 2879 2906
mp 2799 2839 2907
mp 2749 2797 2908
= 330 2746
+ 484 2751
= 388 2911
+ 2911 0
= 389 2913
imp 1912 2914
imp 2912 2915
= 250 0
= 417 11
imp 2917 2918
imp 1273 2919
all 2920
= 442 8
+ 442 20
= 2923 11
imp 230 2924
imp 2922 2925
all 2926
all 2927
spec 237 330 314
spec 2928 113 2929
spec 2921 2746 2930
spec 2916 810 2931
= 388 0
* 317 1719
* 317 1718
= 2935 2745
* 317 1726
= 2937 2751
* 317 1730
= 2939 2754
imp 2938 2940
imp 1291 2941
* 317 1738
= 2943 8
* 317 1742
= 2945 946
imp 2944 2946
imp 1291 2947
all 2948
* 317 1751
= 2950 8
* 317 1755
= 2952 260
imp 2951 2953
imp 1310 2954
all 2955
all 2956
spec 1327 1718 1338
spec 2957 1 2958
spec 2949 2745 2959
spec 2942 0 2960
mp 1291 2961 1343
* 317 1717
= 2963 2744
* 317 1725
= 2965 2750
* 317 1786
= 2967 2802
imp 2966 2968
imp 1291 2969
* 317 1737
= 2971 8
* 317 1794
= 2973 946
imp 2972 2974
imp 1291 2975
all 2976
* 317 1750
= 2978 8
* 317 1803
= 2980 260
imp 2979 2981
imp 1310 2982
all 2983
all 2984
spec 1327 1717 1338
spec 2985 1 2986
spec 2977 2744 2987
spec 2970 8 2988
mp 1291 2989 1343
* 317 1831
= 2991 2844
imp 1391 2992
imp 1348 2993
* 317 1839
= 2995 616
imp 1397 2996
imp 1348 2997
all 2998
* 317 1848
= 3000 260
imp 1404 3001
imp 1364 3002
all 3003
all 3004
spec 1380 811 1381
spec 3005 317 3006
spec 2999 811 3007
spec 2994 20 3008
mp 1348 3009 1386
mp 1389 3010 1435
mp 2964 2990 3011
mp 2936 2962 3012
= 388 603
imp 1445 3014
imp 1440 3015
= 416 65
imp 1912 3017
imp 1444 3018
all 3019
spec 1454 20 1455
spec 3020 317 3021
spec 3016 1719 3022
mp 1440 3023 1460
mp 1903 3024 2020
subst 2933 2934 2746 3013 3025
mp 2910 2932 3026
mp 1009 3027 1091
subst 2731 2747 2607 2909 3028
mp 2730 2743 3029
subst 2604 2608 2417 2729 3030
mp 2579 2603 3031
* 317 340
* 317 342
= 3034 0
= 340 1286
= 3034 603
imp 362 3037
imp 1440 3038
= 352 0
* 317 352
= 3041 65
imp 3040 3042
imp 1444 3043
all 3044
spec 1454 340 1455
spec 3045 317 3046
spec 3039 1286 3047
mp 1440 3048 1460
+ 54 1094
+ 3050 1286
+ 1094 1285
= 3052 1285
+ 1099 1293
= 3054 1293
+ 54 1099
+ 3056 1296
= 3057 1296
imp 3055 3058
imp 934 3059
+ 1108 1301
= 3061 8
+ 54 1108
+ 3063 1304
= 3064 946
imp 3062 3065
imp 934 3066
all 3067
+ 1118 1311
= 3069 8
+ 54 1118
+ 3071 1314
= 3072 260
imp 3070 3073
imp 951 3074
all 3075
all 3076
+ 519 1131
+ 3078 113
= 3079 8
+ 54 3078
+ 3081 560
= 3082 260
imp 3080 3083
imp 951 3084
all 3085
all 3086
all 3087
spec 975 1094 976
spec 3088 1285 3089
spec 3077 1 3090
spec 3068 1285 3091
spec 3060 0 3092
mp 934 3093 982
+ 1153 1351
= 3095 1351
imp 1152 3096
imp 819 3097
+ 1160 1358
= 3099 528
imp 1159 3100
imp 819 3101
all 3102
+ 1168 1367
= 3104 260
imp 1167 3105
imp 845 3106
all 3107
all 3108
+ 54 1131
+ 3110 864
= 3111 260
imp 1176 3112
imp 845 3113
all 3114
all 3115
all 3116
spec 879 812 880
spec 3117 812 3118
spec 3109 57 3119
spec 3103 812 3120
spec 3098 8 3121
mp 819 3122 886
mp 1150 3123 1257
mp 3053 3094 3124
= 1 3050
+ 484 1099
= 1 3127
+ 3127 0
= 342 3129
imp 230 3130
imp 3128 3131
= 1 8
= 352 11
imp 1445 3134
imp 3133 3135
all 3136
= 342 11
imp 230 3138
imp 3133 3139
all 3140
all 3141
spec 237 1 314
spec 3142 8 3143
spec 3137 3050 3144
spec 3132 1286 3145
= 1 1094
= 1 0
= 1 1929
imp 3148 3149
spec 246 1 1932
spec 3150 1094 3151
= 1 812
= 1 243
imp 3148 3154
spec 1941 1 1942
spec 3155 812 3156
= 1 811
= 1 1938
imp 3148 3159
spec 1951 1 1952
spec 3160 811 3161
= 1 1
= 1 1948
imp 3148 3164
spec 1961 1 1962
spec 3165 1 3166
refl 1
law 3168
mp 3163 3167 3169
mp 3158 3162 3170
mp 3153 3157 3171
mp 3147 3152 3172
mp 3126 3146 3173
mp 1439 3174 1520
subst 362 3051 1286 3125 3175
mp 3036 3049 3176
subst 3035 1287 1093 1438 3177
* 342 0
* 0 342
= 3179 3180
spec 72 340 314
spec 3181 317 3182
subst 2582 3033 1093 3178 3183
mp 2578 3032 3184
subst 2402 2418 2238 2577 3185
mp 2401 2415 3186
subst 2234 2239 2038 2400 3187
spec 240 401 314
subst 2231 2232 2038 3188 3189
mp 2207 2230 3190
mp 1260 3191 1556
subst 472 2039 477 2206 3192
subst 472 477 463 2037 3193
mp 469 470 3194
intro 3195
mp 415 467 3196
+ 405 0
= 3198 391
imp 3199 95
all 3200
imp 3201 95
+ 404 0
= 3203 390
imp 3204 95
all 3205
imp 3206 95
+ 424 0
= 3208 418
imp 3209 95
all 3210
imp 3211 95
+ 425 0
= 3213 8
imp 3214 95
all 3215
imp 3216 95
+ 418 8
= 431 3218
imp 3219 95
all 3220
imp 3221 95
imp 3217 3222
imp 3212 3223
+ 796 0
= 3225 444
imp 3226 95
all 3227
imp 3228 95
+ 798 0
+ 444 8
= 3230 3231
imp 3232 95
all 3233
imp 3234 95
imp 109 3235
imp 3229 3236
all 3237
+ 442 128
+ 552 3239
+ 3240 0
= 3241 113
imp 3242 95
all 3243
imp 3244 95
+ 3240 20
+ 3246 0
= 3247 136
imp 3248 95
all 3249
imp 3250 95
imp 109 3251
imp 3245 3252
all 3253
all 3254
spec 145 461 314
spec 3255 399 3256
spec 3238 462 3257
spec 3224 400 3258
+ 403 0
= 3260 389
imp 3261 95
all 3262
imp 3263 95
= 129 57
imp 3265 95
all 3266
imp 3267 95
+ 250 0
= 3269 57
imp 3270 95
all 3271
imp 3272 95
+ 423 0
= 3274 8
imp 3275 95
all 3276
imp 3277 95
+ 57 8
= 3208 3279
imp 3280 95
all 3281
imp 3282 95
imp 3278 3283
imp 3273 3284
+ 249 0
= 3286 57
imp 3287 95
all 3288
imp 3289 95
+ 1024 0
= 3291 3279
imp 3292 95
all 3293
imp 3294 95
imp 109 3295
imp 3290 3296
all 3297
+ 552 0
= 3299 113
imp 3300 95
all 3301
imp 3302 95
+ 552 20
+ 3304 0
= 3305 136
imp 3306 95
all 3307
imp 3308 95
imp 109 3309
imp 3303 3310
all 3311
all 3312
spec 145 113 314
spec 3313 57 3314
spec 3298 329 3315
spec 3285 331 3316
mp 3268 3317 314
imp 1012 3278
spec 111 329 314
spec 3319 331 3320
mp 332 3321 314
mp 3264 3318 3322
mp 3207 3259 3323
+ 317 0
= 3325 317
imp 3326 95
all 3327
imp 3328 95
= 375 352
imp 3330 95
all 3331
imp 3332 95
= 3325 8
imp 3334 95
all 3335
imp 3336 95
* 352 8
= 3213 3338
imp 3339 95
all 3340
imp 3341 95
imp 3337 3342
imp 3333 3343
s 250
+ 3345 0
= 3346 445
imp 3347 95
all 3348
imp 3349 95
* 3345 20
+ 3351 0
* 445 8
= 3352 3353
imp 3354 95
all 3355
imp 3356 95
imp 109 3357
imp 3350 3358
all 3359
s 249
+ 3361 0
= 3362 113
imp 3363 95
all 3364
imp 3365 95
* 3361 20
+ 3367 0
= 3368 149
imp 3369 95
all 3370
imp 3371 95
imp 109 3372
imp 3366 3373
all 3374
all 3375
spec 158 160 314
spec 3376 340 3377
spec 3360 317 3378
spec 3344 317 3379
mp 372 3380 314
spec 98 317 314
mp 3329 3381 3382
mp 3202 3324 3383
mp 411 3197 3384
mp 398 402 3385
intro 3386
mp 373 387 3387
mp 351 366 3388
s 342
+ 3390 0
= 3391 113
imp 3392 95
all 3393
imp 3394 95
imp 3395 95
s 352
+ 3397 0
= 3398 8
imp 3399 95
all 3400
imp 3401 95
imp 3402 95
imp 3403 361
spec 273 340 314
spec 3404 20 3405
+ 317 403
* 113 317
+ 3407 3408
s 3409
+ 3410 0
= 3411 3409
imp 3412 95
all 3413
imp 3414 95
+ 317 329
* 20 317
+ 3416 3417
spec 173 3418 314
+ 9 389
* 3390 317
+ 3420 3421
+ 3422 0
= 3423 3409
imp 3424 95
all 3425
imp 3426 95
= 3411 3422
imp 3428 95
all 3429
imp 3430 95
+ 317 423
* 128 317
+ 3432 3433
s 3434
+ 3435 0
+ 160 417
* 3397 317
+ 3437 3438
= 3436 3439
imp 3440 95
all 3441
imp 3442 95
+ 3439 0
= 3444 8
imp 3445 95
all 3446
imp 3447 95
= 3436 8
imp 3449 95
all 3450
imp 3451 95
imp 3448 3452
imp 3443 3453
+ 317 795
* 250 317
+ 3455 3456
s 3457
+ 3458 0
= 3459 20
imp 3460 95
all 3461
imp 3462 95
= 3459 8
imp 3464 95
all 3465
imp 3466 95
imp 109 3467
imp 3463 3468
all 3469
+ 177 331
s 340
* 3472 317
+ 3471 3473
s 3418
spec 126 3475 314
spec 3470 3474 3476
spec 3454 3418 3477
+ 3475 113
= 3479 3474
spec 3429 113 314
+ 3410 128
= 3482 0
s 317
+ 473 3484
+ 330 3485
+ 328 3486
+ 61 3487
= 0 3422
= 3422 0
+ 61 2416
+ 242 486
+ 328 3492
+ 54 3493
+ 3491 3494
+ 2416 3493
= 3496 3487
+ 485 500
+ 330 3498
+ 2421 3499
+ 495 3484
+ 388 3501
+ 330 3502
= 3500 3503
+ 61 2421
+ 54 3499
+ 3505 3506
+ 61 3503
= 3507 3508
imp 3504 3509
imp 494 3510
+ 499 520
+ 388 3512
+ 2429 3513
= 3514 8
+ 61 2429
+ 54 3513
+ 3516 3517
= 3518 528
imp 3515 3519
imp 494 3520
all 3521
+ 519 539
+ 416 3523
+ 2438 3524
= 3525 8
+ 61 2438
+ 54 3524
+ 3527 3528
= 3529 260
imp 3526 3530
imp 533 3531
all 3532
all 3533
+ 61 2450
+ 3535 560
= 3536 260
imp 2452 3537
imp 533 3538
all 3539
all 3540
all 3541
spec 576 2416 589
spec 3542 3493 3543
spec 3534 57 3544
spec 3522 3487 3545
spec 3511 0 3546
mp 494 3547 595
+ 2236 3492
= 3549 3486
+ 2243 3498
= 3551 3502
+ 603 3498
+ 2471 3553
+ 603 3502
= 3554 3555
imp 3552 3556
imp 674 3557
+ 2253 3512
= 3559 8
+ 603 3512
+ 2478 3561
= 3562 616
imp 3560 3563
imp 674 3564
all 3565
+ 2264 3523
= 3567 8
+ 603 3523
+ 2486 3569
= 3570 260
imp 3568 3571
imp 693 3572
all 3573
all 3574
spec 2502 3492 2503
spec 3575 317 3576
spec 3566 3486 3577
spec 3558 8 3578
mp 674 3579 742
+ 2235 486
= 3581 3485
+ 2242 500
= 3583 3501
+ 54 500
+ 2323 3585
+ 603 3501
= 3586 3587
imp 3584 3588
imp 600 3589
+ 2252 520
= 3591 8
+ 54 520
+ 2330 3593
= 3594 616
imp 3592 3595
imp 600 3596
all 3597
+ 2263 539
= 3599 8
+ 54 539
+ 2338 3601
= 3602 260
imp 3600 3603
imp 621 3604
all 3605
all 3606
spec 2541 486 2542
spec 3607 317 3608
spec 3598 3485 3609
spec 3590 20 3610
mp 600 3611 669
+ 57 317
= 3613 3484
+ 2360 745
+ 61 3484
= 3615 3616
imp 3614 3617
imp 494 3618
= 3613 8
= 3615 528
imp 3620 3621
imp 494 3622
all 3623
= 3615 260
imp 3620 3625
imp 533 3626
all 3627
all 3628
spec 2567 317 2568
spec 3629 57 3630
spec 3624 3484 3631
spec 3619 113 3632
mp 494 3633 595
= 3613 0
+ 317 57
= 3636 0
s 599
= 3638 177
refl 3638
law 3640
subst 3639 599 317 669 3641
addS 317 1
law 3643
subst 3637 3638 3484 3642 3644
+ 0 57
= 239 3646
spec 18 57 314
spec 3647 317 3648
subst 3635 3636 3484 3645 3649
mp 3614 3634 3650
mp 3582 3612 3651
mp 3550 3580 3652
mp 3497 3548 3653
= 3473 3494
= 3471 3491
+ 781 2421
= 3420 3657
= 3421 0
+ 3657 0
= 3422 3660
imp 3659 3661
imp 3658 3662
= 3437 8
= 3438 0
= 3439 11
imp 3665 3666
imp 3664 3667
all 3668
+ 367 443
= 3670 8
+ 3670 20
= 3672 11
imp 230 3673
imp 3671 3674
all 3675
all 3676
spec 237 3471 314
spec 3677 3473 3678
spec 3669 3491 3679
spec 3663 3494 3680
= 3420 0
+ 61 1715
+ 3683 2607
+ 61 1724
+ 3685 2615
= 3686 3505
imp 2614 3687
imp 494 3688
+ 61 1736
+ 3690 2624
= 3691 528
imp 2623 3692
imp 494 3693
all 3694
+ 61 1749
+ 3696 2634
= 3697 260
imp 2633 3698
imp 533 3699
all 3700
all 3701
+ 61 1764
+ 3703 560
= 3704 260
imp 1766 3705
imp 533 3706
all 3707
all 3708
all 3709
spec 576 1715 589
spec 3710 2606 3711
spec 3702 57 3712
spec 3695 2416 3713
spec 3689 0 3714
mp 494 3715 595
mp 2610 3716 2728
= 177 3683
+ 781 1724
= 9 3719
+ 3719 0
= 3420 3721
imp 2731 3722
imp 3720 3723
= 160 8
= 3437 11
imp 2735 3726
imp 3725 3727
all 3728
= 367 8
+ 367 20
= 3731 11
imp 230 3732
imp 3730 3733
all 3734
all 3735
spec 237 177 314
spec 3736 331 3737
spec 3729 3683 3738
spec 3724 2607 3739
= 9 0
= 3279 0
+ 1716 1095
+ 1715 1094
= 3744 1715
+ 1724 1099
= 3746 1724
+ 1729 1103
= 3748 3685
imp 3747 3749
imp 819 3750
+ 1736 1108
= 3752 8
+ 1741 1112
= 3754 528
imp 3753 3755
imp 819 3756
all 3757
+ 1749 1118
= 3759 8
+ 1754 1122
= 3761 260
imp 3760 3762
imp 845 3763
all 3764
all 3765
+ 1767 864
= 3767 260
imp 1766 3768
imp 845 3769
all 3770
all 3771
all 3772
spec 879 1715 880
spec 3773 1094 3774
spec 3766 57 3775
spec 3758 1715 3776
spec 3751 0 3777
mp 819 3778 886
+ 1714 812
= 3780 1714
+ 1723 822
= 3782 1723
+ 1785 1153
= 3784 1785
imp 3783 3785
imp 934 3786
+ 1735 834
= 3788 8
+ 1793 1160
= 3790 946
imp 3789 3791
imp 934 3792
all 3793
+ 1748 848
= 3795 8
+ 1802 1168
= 3797 260
imp 3796 3798
imp 951 3799
all 3800
all 3801
spec 1819 812 1820
spec 3802 1 3803
spec 3794 1714 3804
spec 3787 8 3805
mp 934 3806 982
+ 1830 937
= 3808 1830
imp 1829 3809
imp 934 3810
+ 1838 944
= 3812 946
imp 1837 3813
imp 934 3814
all 3815
+ 1847 954
= 3817 260
imp 1846 3818
imp 951 3819
all 3820
all 3821
+ 1857 560
= 3823 260
imp 1856 3824
imp 951 3825
all 3826
all 3827
all 3828
spec 975 1565 976
spec 3829 811 3830
spec 3822 1 3831
spec 3816 1565 3832
spec 3811 20 3833
mp 934 3834 982
mp 1827 3835 1899
mp 3781 3807 3836
mp 3745 3779 3837
= 3279 1907
imp 105 3839
imp 1906 3840
spec 1922 0 1923
spec 1921 1716 3842
spec 3841 1095 3843
mp 1904 3844 1970
mp 1260 3845 1556
subst 3742 3743 3683 3838 3846
spec 240 0 314
subst 3741 239 3683 3847 3848
mp 3718 3740 3849
mp 2730 3850 3029
subst 3682 3684 3491 3717 3851
mp 3656 3681 3852
* 317 3472
* 317 3390
= 3855 0
+ 781 1714
+ 54 3857
* 317 3858
* 317 3857
= 3860 3493
+ 1292 1723
* 317 3862
= 3863 3499
+ 54 3862
* 317 3865
= 3866 3506
imp 3864 3867
imp 1291 3868
+ 473 1735
* 317 3870
= 3871 8
+ 54 3870
* 317 3873
= 3874 946
imp 3872 3875
imp 1291 3876
all 3877
+ 495 1748
* 317 3879
= 3880 8
+ 54 3879
* 317 3882
= 3883 260
imp 3881 3884
imp 1310 3885
all 3886
all 3887
spec 1327 3857 1338
spec 3888 1 3889
spec 3878 3493 3890
spec 3869 0 3891
mp 1291 3892 1343
* 317 1714
= 3894 3492
* 317 1723
= 3896 3498
+ 61 1723
* 317 3898
= 3899 3553
imp 3897 3900
imp 1348 3901
* 317 1735
= 3903 8
+ 61 1735
* 317 3905
= 3906 616
imp 3904 3907
imp 1348 3908
all 3909
* 317 1748
= 3911 8
+ 61 1748
* 317 3913
= 3914 260
imp 3912 3915
imp 1364 3916
all 3917
all 3918
spec 1380 1714 1381
spec 3919 317 3920
spec 3910 3492 3921
spec 3902 8 3922
mp 1348 3923 1386
* 317 1830
= 3925 3585
imp 1644 3926
imp 1291 3927
* 317 1838
= 3929 946
imp 1651 3930
imp 1291 3931
all 3932
* 317 1847
= 3934 260
imp 1659 3935
imp 1310 3936
all 3937
all 3938
spec 1327 1565 1338
spec 3939 1 3940
spec 3933 486 3941
spec 3928 20 3942
mp 1291 3943 1343
mp 1642 3944 1692
mp 3895 3924 3945
mp 3861 3893 3946
= 3472 3858
= 3390 0
= 3855 603
imp 3949 3950
imp 1440 3951
= 3397 0
* 317 3397
= 3954 65
imp 3953 3955
imp 1444 3956
all 3957
spec 1454 3472 1455
spec 3958 317 3959
spec 3952 3858 3960
mp 1440 3961 1460
+ 57 340
+ 57 342
= 3964 0
+ 1716 1286
+ 1715 1285
= 3967 3857
+ 1724 1293
= 3969 3862
+ 1729 1296
= 3971 3865
imp 3970 3972
imp 934 3973
+ 1736 1301
= 3975 8
+ 1741 1304
= 3977 946
imp 3976 3978
imp 934 3979
all 3980
+ 1749 1311
= 3982 8
+ 1754 1314
= 3984 260
imp 3983 3985
imp 951 3986
all 3987
all 3988
spec 1774 1285 1775
spec 3989 1 3990
spec 3981 3857 3991
spec 3974 0 3992
mp 934 3993 982
+ 1785 1351
= 3995 3898
imp 3783 3996
imp 819 3997
+ 1793 1358
= 3999 528
imp 3789 4000
imp 819 4001
all 4002
+ 1802 1367
= 4004 260
imp 3796 4005
imp 845 4006
all 4007
all 4008
+ 1812 864
= 4010 260
imp 1811 4011
imp 845 4012
all 4013
all 4014
all 4015
spec 879 1714 880
spec 4016 812 4017
spec 4009 57 4018
spec 4003 1714 4019
spec 3998 8 4020
mp 819 4021 886
mp 3781 4022 3836
mp 3968 3994 4023
= 3964 1907
imp 362 4025
imp 1906 4026
+ 57 352
= 4028 11
imp 3040 4029
imp 1911 4030
all 4031
spec 1922 340 1923
spec 4032 1716 4033
spec 4027 1286 4034
mp 1904 4035 1970
mp 3036 4036 3176
subst 3965 3966 3858 4024 4037
spec 240 340 314
subst 3949 3963 3858 4038 4039
mp 3948 3962 4040
subst 3856 3859 3494 3947 4041
* 3390 0
* 0 3390
= 4043 4044
spec 72 3472 314
spec 4045 317 4046
subst 3659 3854 3494 4042 4047
mp 3655 3853 4048
subst 3490 3495 3488 3654 4049
refl 3474
law 4051
subst 3489 3474 3488 4050 4052
+ 485 3484
+ 330 4054
+ 328 4055
+ 61 4056
+ 4057 810
+ 4056 809
= 4059 3487
+ 499 3484
+ 388 4061
+ 330 4062
+ 4063 820
= 4064 3503
+ 61 4063
+ 4066 826
= 4067 3508
imp 4065 4068
imp 494 4069
+ 519 3484
+ 416 4071
+ 388 4072
+ 4073 832
= 4074 8
+ 61 4073
+ 4076 838
= 4077 528
imp 4075 4078
imp 494 4079
all 4080
+ 538 3484
+ 442 4082
+ 416 4083
+ 4084 846
= 4085 8
+ 61 4084
+ 4087 852
= 4088 260
imp 4086 4089
imp 533 4090
all 4091
all 4092
+ 1129 3484
+ 2072 4094
+ 442 4095
+ 4096 113
= 4097 8
+ 61 4096
+ 4099 560
= 4100 260
imp 4098 4101
imp 533 4102
all 4103
all 4104
all 4105
spec 576 4056 589
spec 4106 809 4107
spec 4093 57 4108
spec 4081 3487 4109
spec 4070 0 4110
mp 494 4111 595
+ 4055 481
= 4113 3486
+ 4062 497
= 4115 3502
+ 603 4062
+ 4117 892
= 4118 3555
imp 4116 4119
imp 600 4120
+ 4072 517
= 4122 8
+ 603 4072
+ 4124 900
= 4125 616
imp 4123 4126
imp 600 4127
all 4128
+ 4083 536
= 4130 8
+ 603 4083
+ 4132 909
= 4133 260
imp 4131 4134
imp 621 4135
all 4136
all 4137
+ 4095 113
= 4139 8
+ 603 4095
+ 4141 560
= 4142 260
imp 4140 4143
imp 621 4144
all 4145
all 4146
all 4147
spec 650 4055 663
spec 4148 481 4149
spec 4138 317 4150
spec 4129 3486 4151
spec 4121 8 4152
mp 600 4153 669
+ 4054 480
= 4155 3485
+ 4061 496
= 4157 3501
+ 603 4061
+ 4159 677
= 4160 3587
imp 4158 4161
imp 600 4162
+ 4071 516
= 4164 8
+ 603 4071
+ 4166 686
= 4167 616
imp 4165 4168
imp 600 4169
all 4170
+ 4082 535
= 4172 8
+ 603 4082
+ 4174 696
= 4175 260
imp 4173 4176
imp 621 4177
all 4178
all 4179
+ 4094 113
= 4181 8
+ 603 4094
+ 4183 560
= 4184 260
imp 4182 4185
imp 621 4186
all 4187
all 4188
all 4189
spec 650 4054 663
spec 4190 480 4191
spec 4180 317 4192
spec 4171 3485 4193
spec 4163 20 4194
mp 600 4195 669
+ 3484 1
= 4197 3484
+ 54 3484
+ 4199 744
= 4200 3616
imp 4198 4201
imp 819 4202
= 4197 8
= 4200 528
imp 4204 4205
imp 819 4206
all 4207
= 4200 260
imp 4204 4209
imp 845 4210
all 4211
all 4212
+ 3484 113
= 4214 8
+ 4199 864
= 4216 260
imp 4215 4217
imp 845 4218
all 4219
all 4220
all 4221
spec 879 3484 880
spec 4222 1 4223
spec 4213 57 4224
spec 4208 3484 4225
spec 4203 113 4226
mp 819 4227 886
spec 3 3484 314
mp 4198 4228 4229
mp 4156 4196 4230
mp 4114 4154 4231
mp 4060 4112 4232
= 3475 4057
+ 781 4063
= 3410 4235
+ 4235 0
= 3482 4237
imp 1912 4238
imp 4236 4239
= 3435 8
+ 3435 250
= 4242 11
imp 2917 4243
imp 4241 4244
all 4245
= 3458 8
+ 3458 20
= 4248 11
imp 230 4249
imp 4247 4250
all 4251
all 4252
spec 237 3475 314
spec 4253 113 4254
spec 4246 4057 4255
spec 4240 810 4256
= 3410 0
+ 57 3418
+ 57 3409
= 4260 0
+ 328 487
+ 61 4262
+ 1716 4263
+ 1715 4262
= 4265 4056
+ 330 501
+ 1724 4267
= 4268 4063
+ 61 4267
+ 1729 4270
= 4271 4066
imp 4269 4272
imp 819 4273
+ 388 521
+ 1736 4275
= 4276 8
+ 61 4275
+ 1741 4278
= 4279 528
imp 4277 4280
imp 819 4281
all 4282
+ 416 540
+ 1749 4284
= 4285 8
+ 61 4284
+ 1754 4287
= 4288 260
imp 4286 4289
imp 845 4290
all 4291
all 4292
spec 3773 4262 3774
spec 4293 57 4294
spec 4283 4056 4295
spec 4274 0 4296
mp 819 4297 886
+ 1714 487
= 4299 4055
+ 1723 501
= 4301 4062
+ 603 501
+ 1785 4303
= 4304 4117
imp 4302 4305
imp 674 4306
+ 1735 521
= 4308 8
+ 603 521
+ 1793 4310
= 4311 616
imp 4309 4312
imp 674 4313
all 4314
+ 1748 540
= 4316 8
+ 603 540
+ 1802 4318
= 4319 260
imp 4317 4320
imp 693 4321
all 4322
all 4323
spec 2312 487 2313
spec 4324 317 4325
spec 4315 4055 4326
spec 4307 8 4327
mp 674 4328 742
+ 1565 486
= 4330 4054
+ 1572 500
= 4332 4061
+ 1830 678
= 4334 4159
imp 4333 4335
imp 674 4336
+ 1582 520
= 4338 8
+ 1838 687
= 4340 616
imp 4339 4341
imp 674 4342
all 4343
+ 1593 539
= 4345 8
+ 1847 697
= 4347 260
imp 4346 4348
imp 693 4349
all 4350
all 4351
spec 2351 486 2352
spec 4352 317 4353
spec 4344 4054 4354
spec 4337 20 4355
mp 674 4356 742
+ 1672 745
= 4358 4199
imp 3614 4359
imp 934 4360
= 4358 946
imp 3620 4362
imp 934 4363
all 4364
= 4358 260
imp 3620 4366
imp 951 4367
all 4368
all 4369
spec 1892 317 1893
spec 4370 1 4371
spec 4365 3484 4372
spec 4361 113 4373
mp 934 4374 982
mp 3614 4375 3650
mp 4331 4357 4376
mp 4300 4329 4377
mp 4266 4298 4378
= 3418 4263
= 3409 0
= 4260 1907
imp 4381 4382
imp 1906 4383
= 3434 0
+ 57 3434
= 4386 11
imp 4385 4387
imp 1911 4388
all 4389
spec 1922 3418 1923
spec 4390 1716 4391
spec 4384 4263 4392
mp 1904 4393 1970
+ 61 3493
+ 4395 2746
+ 3493 2745
= 4397 4262
+ 3499 2751
= 4399 4267
+ 61 3499
+ 4401 2754
= 4402 4270
imp 4400 4403
imp 494 4404
+ 3513 2760
= 4406 8
+ 61 3513
+ 4408 2763
= 4409 528
imp 4407 4410
imp 494 4411
all 4412
+ 3524 2770
= 4414 8
+ 61 3524
+ 4416 2773
= 4417 260
imp 4415 4418
imp 533 4419
all 4420
all 4421
+ 1129 317
+ 538 4423
+ 442 4424
+ 4425 113
= 4426 8
+ 61 4425
+ 4428 560
= 4429 260
imp 4427 4430
imp 533 4431
all 4432
all 4433
all 4434
spec 576 3493 589
spec 4435 2745 4436
spec 4422 57 4437
spec 4413 4262 4438
spec 4405 0 4439
mp 494 4440 595
+ 3492 2744
= 4442 487
+ 3498 2750
= 4444 501
+ 3553 2802
= 4446 4303
imp 4445 4447
imp 600 4448
+ 3512 2759
= 4450 8
+ 3561 2809
= 4452 616
imp 4451 4453
imp 600 4454
all 4455
+ 3523 2769
= 4457 8
+ 3569 2817
= 4459 260
imp 4458 4460
imp 621 4461
all 4462
all 4463
+ 4424 113
= 4465 8
+ 603 4424
+ 4467 560
= 4468 260
imp 4466 4469
imp 621 4470
all 4471
all 4472
all 4473
spec 650 3492 663
spec 4474 2744 4475
spec 4464 317 4476
spec 4456 487 4477
spec 4449 8 4478
mp 600 4479 669
+ 486 811
= 4481 486
+ 500 821
= 4483 500
+ 3585 2844
= 4485 678
imp 4484 4486
imp 674 4487
+ 520 833
= 4489 8
+ 3593 2851
= 4491 616
imp 4490 4492
imp 674 4493
all 4494
+ 539 847
= 4496 8
+ 3601 2859
= 4498 260
imp 4497 4499
imp 693 4500
all 4501
all 4502
+ 4423 113
= 4504 8
+ 54 4423
+ 4506 707
= 4507 260
imp 4505 4508
imp 693 4509
all 4510
all 4511
all 4512
spec 723 486 736
spec 4513 811 4514
spec 4503 317 4515
spec 4495 486 4516
spec 4488 20 4517
mp 674 4518 742
+ 745 984
= 4520 745
imp 600 4521
imp 934 4522
= 4520 946
imp 2178 4524
imp 934 4525
all 4526
= 4520 260
imp 2178 4528
imp 951 4529
all 4530
all 4531
+ 745 560
= 4533 260
imp 2189 4534
imp 951 4535
all 4536
all 4537
all 4538
spec 975 317 976
spec 4539 1 4540
spec 4532 1 4541
spec 4527 317 4542
spec 4523 113 4543
mp 934 4544 982
mp 600 4545 669
mp 4482 4519 4546
mp 4443 4480 4547
mp 4398 4441 4548
= 3417 2746
= 3416 4395
+ 781 3499
= 3407 4552
= 3408 0
+ 4552 0
= 3409 4555
imp 4554 4556
imp 4553 4557
= 3432 8
= 3433 0
= 3434 11
imp 4560 4561
imp 4559 4562
all 4563
= 3455 8
+ 3455 20
= 4566 11
imp 230 4567
imp 4565 4568
all 4569
all 4570
spec 237 3416 314
spec 4571 3417 4572
spec 4564 4395 4573
spec 4558 2746 4574
= 3407 0
+ 484 3492
+ 54 4577
+ 4578 814
+ 4577 813
= 4580 3493
+ 242 3498
+ 4582 823
= 4583 3499
+ 54 4582
+ 4585 827
= 4586 4401
imp 4584 4587
imp 819 4588
+ 485 3512
+ 4590 835
= 4591 8
+ 54 4590
+ 4593 839
= 4594 528
imp 4592 4595
imp 819 4596
all 4597
+ 499 3523
+ 4599 849
= 4600 8
+ 54 4599
+ 4602 853
= 4603 260
imp 4601 4604
imp 845 4605
all 4606
all 4607
+ 519 4424
+ 4609 113
= 4610 8
+ 54 4609
+ 4612 864
= 4613 260
imp 4611 4614
imp 845 4615
all 4616
all 4617
all 4618
spec 879 4577 880
spec 4619 813 4620
spec 4608 57 4621
spec 4598 3493 4622
spec 4589 0 4623
mp 819 4624 886
+ 3492 812
= 4626 3492
+ 3498 822
= 4628 3498
+ 54 3498
+ 4630 893
= 4631 3553
imp 4629 4632
imp 674 4633
+ 3512 834
= 4635 8
+ 54 3512
+ 4637 901
= 4638 616
imp 4636 4639
imp 674 4640
all 4641
+ 3523 848
= 4643 8
+ 54 3523
+ 4645 910
= 4646 260
imp 4644 4647
imp 693 4648
all 4649
all 4650
+ 54 4424
+ 4652 707
= 4653 260
imp 4466 4654
imp 693 4655
all 4656
all 4657
all 4658
spec 723 3492 736
spec 4659 812 4660
spec 4651 317 4661
spec 4642 3492 4662
spec 4634 8 4663
mp 674 4664 742
+ 3585 937
= 4666 3585
imp 4484 4667
imp 934 4668
+ 3593 944
= 4670 946
imp 4490 4671
imp 934 4672
all 4673
+ 3601 954
= 4675 260
imp 4497 4676
imp 951 4677
all 4678
all 4679
+ 4506 560
= 4681 260
imp 4505 4682
imp 951 4683
all 4684
all 4685
all 4686
spec 975 486 976
spec 4687 811 4688
spec 4680 1 4689
spec 4674 486 4690
spec 4669 20 4691
mp 934 4692 982
mp 4482 4693 4546
mp 4627 4665 4694
mp 4581 4625 4695
= 317 4578
+ 484 4582
= 317 4698
+ 4698 0
= 3407 4700
imp 1012 4701
imp 4699 4702
= 3432 11
imp 1018 4704
imp 1444 4705
all 4706
+ 317 20
= 4708 11
imp 230 4709
imp 1444 4710
all 4711
all 4712
spec 237 317 314
spec 4713 329 4714
spec 4707 4578 4715
spec 4703 814 4716
= 317 4577
= 317 0
= 317 1929
imp 4719 4720
spec 246 317 1932
spec 4721 4577 4722
= 317 3492
= 317 243
imp 4719 4725
spec 1941 317 1942
spec 4726 3492 4727
= 317 486
= 317 1938
imp 4719 4730
spec 1951 317 1952
spec 4731 486 4732
= 317 1948
imp 4719 4734
spec 1961 317 1962
spec 4735 317 4736
mp 1440 4737 1460
mp 4729 4733 4738
mp 4724 4728 4739
mp 4718 4723 4740
mp 4697 4717 4741
mp 1008 4742 1558
subst 4576 4579 4395 4696 4743
mp 4551 4575 4744
* 113 0
* 0 113
= 4746 4747
spec 72 20 314
spec 4748 317 4749
subst 4554 330 2746 3026 4750
mp 4550 4745 4751
subst 4381 4396 4263 4549 4752
mp 4380 4394 4753
subst 4261 4264 4057 4379 4754
spec 240 3418 314
subst 4258 4259 4057 4755 4756
mp 4234 4257 4757
mp 1009 4758 1091
subst 3483 4058 3488 4233 4759
subst 3483 3488 3474 4053 4760
mp 3480 3481 4761
intro 4762
mp 3431 3478 4763
+ 3421 0
= 4765 3408
imp 4766 95
all 4767
imp 4768 95
+ 3420 0
= 4770 3407
imp 4771 95
all 4772
imp 4773 95
+ 3437 0
= 4775 3432
imp 4776 95
all 4777
imp 4778 95
+ 3438 0
= 4780 8
imp 4781 95
all 4782
imp 4783 95
+ 3432 8
= 3444 4785
imp 4786 95
all 4787
imp 4788 95
imp 4784 4789
imp 4779 4790
+ 3670 0
= 4792 3455
imp 4793 95
all 4794
imp 4795 95
+ 3672 0
+ 3455 8
= 4797 4798
imp 4799 95
all 4800
imp 4801 95
imp 109 4802
imp 4796 4803
all 4804
+ 2072 552
+ 374 4806
+ 4807 0
= 4808 113
imp 4809 95
all 4810
imp 4811 95
+ 4807 20
+ 4813 0
= 4814 136
imp 4815 95
all 4816
imp 4817 95
imp 109 4818
imp 4812 4819
all 4820
all 4821
spec 145 3471 314
spec 4822 3416 4823
spec 4805 3473 4824
spec 4791 3417 4825
+ 389 0
= 4827 403
imp 4828 95
all 4829
imp 4830 95
= 161 317
imp 4832 95
all 4833
imp 4834 95
+ 417 0
= 4836 8
imp 4837 95
all 4838
imp 4839 95
+ 317 8
= 4775 4841
imp 4842 95
all 4843
imp 4844 95
imp 4840 4845
imp 4835 4846
= 368 317
imp 4848 95
all 4849
imp 4850 95
+ 3731 0
= 4852 4841
imp 4853 95
all 4854
imp 4855 95
imp 109 4856
imp 4851 4857
all 4858
= 375 113
imp 4860 95
all 4861
imp 4862 95
+ 374 20
+ 4864 0
= 4865 136
imp 4866 95
all 4867
imp 4868 95
imp 109 4869
imp 4863 4870
all 4871
all 4872
spec 145 177 314
spec 4873 317 4874
spec 4859 331 4875
spec 4847 329 4876
mp 327 4877 314
= 331 329
imp 2731 4840
spec 111 331 314
spec 4880 329 4881
= 0 403
refl 329
law 4884
subst 4883 329 331 314 4885
mp 4879 4882 4886
mp 4831 4878 4887
mp 4774 4826 4888
= 3398 128
imp 4890 95
all 4891
imp 4892 95
* 128 8
= 4780 4894
imp 4895 95
all 4896
imp 4897 95
imp 3337 4898
imp 4893 4899
s 445
+ 4901 0
= 4902 250
imp 4903 95
all 4904
imp 4905 95
* 4901 20
+ 4907 0
* 250 8
= 4908 4909
imp 4910 95
all 4911
imp 4912 95
imp 109 4913
imp 4906 4914
all 4915
s 724
+ 4917 0
= 4918 113
imp 4919 95
all 4920
imp 4921 95
* 4917 20
+ 4923 0
= 4924 149
imp 4925 95
all 4926
imp 4927 95
imp 109 4928
imp 4922 4929
all 4930
all 4931
spec 158 3472 314
spec 4932 20 4933
spec 4916 317 4934
spec 4900 317 4935
mp 3395 4936 314
mp 3329 4937 3382
mp 4769 4889 4938
mp 3427 4764 4939
mp 3415 3419 4940
intro 4941
mp 3396 3406 4942
mp 346 3389 4943
intro 4944
mp 332 314 314
intro 4946
intro 4947
mp 334 314 4948
intro 4949
dne 4950
mp 332 4945 4951
intro 4952
mp 327 314 314
intro 4954
intro 4955
mp 334 314 4956
intro 4957
dne 4958
mp 327 4953 4959
mp 341 314 4960
intro 4961
gen 4962
mp 337 314 4963
intro 4964
dne 4965
intro 4966
= 3325 1
imp 4968 95
all 4969
imp 4970 95
imp 4971 95
imp 3337 95
imp 4973 327
spec 227 317 314
spec 4974 1 4975
= 239 1
imp 4977 95
all 4978
imp 4979 95
spec 173 1 314
= 239 8
imp 4982 95
all 4983
imp 4984 95
imp 3337 4985
imp 323 4986
= 239 20
imp 4988 95
all 4989
imp 4990 95
imp 109 4985
imp 4991 4992
all 4993
spec 126 57 314
spec 4994 317 4995
spec 4987 1 4996
spec 321 57 314
+ 242 317
+ 484 4999
+ 54 5000
= 0 317
= 317 5000
spec 4721 5000 4722
= 317 4999
spec 4726 4999 4727
spec 4731 317 4732
mp 1440 5007 1460
mp 5005 5006 5008
mp 5003 5004 5009
subst 5002 317 5001 5010 1460
+ 242 57
+ 484 5012
+ 54 5013
+ 5014 5014
+ 5013 5013
= 5016 5000
+ 1714 1714
= 5018 3492
+ 54 1714
+ 5020 5020
+ 54 3492
= 5021 5022
imp 5019 5023
imp 934 5024
+ 1723 1723
= 5026 8
+ 1785 1785
= 5028 946
imp 5027 5029
imp 934 5030
all 5031
+ 1735 1735
= 5033 8
+ 1793 1793
= 5035 260
imp 5034 5036
imp 951 5037
all 5038
all 5039
+ 1748 113
= 5041 8
+ 1802 560
= 5043 260
imp 5042 5044
imp 951 5045
all 5046
all 5047
all 5048
spec 975 5013 976
spec 5049 5013 5050
spec 5040 1 5051
spec 5032 5000 5052
spec 5025 0 5053
mp 934 5054 982
+ 5012 5012
= 5056 4999
+ 1565 1565
= 5058 486
+ 54 1565
+ 5060 5060
+ 54 486
= 5061 5062
imp 5059 5063
imp 934 5064
+ 1572 1572
= 5066 8
+ 1830 1830
= 5068 946
imp 5067 5069
imp 934 5070
all 5071
+ 1582 1582
= 5073 8
+ 1838 1838
= 5075 260
imp 5074 5076
imp 951 5077
all 5078
all 5079
+ 1593 113
= 5081 8
+ 1847 560
= 5083 260
imp 5082 5084
imp 951 5085
all 5086
all 5087
all 5088
spec 975 5012 976
spec 5089 5012 5090
spec 5080 1 5091
spec 5072 4999 5092
spec 5065 8 5093
mp 934 5094 982
+ 1672 1672
= 5096 745
imp 2359 5097
imp 934 5098
= 5096 946
imp 2365 5100
imp 934 5101
all 5102
= 5096 260
imp 2365 5104
imp 951 5105
all 5106
all 5107
spec 1892 57 1893
spec 5108 1 5109
spec 5103 317 5110
spec 5099 20 5111
mp 934 5112 982
mp 2359 5113 2396
mp 5057 5095 5114
mp 5017 5055 5115
= 57 5014
+ 1715 0
= 2358 5118
imp 1928 5119
imp 1927 5120
= 2358 11
imp 1928 5122
imp 1911 5123
all 5124
spec 1922 57 1923
spec 5125 5014 5126
spec 5121 5014 5127
= 493 0
+ 242 1
+ 484 5130
+ 54 5131
+ 5014 5132
+ 5013 5131
= 5134 5013
+ 54 812
+ 5020 5136
= 5137 5020
imp 3781 5138
imp 934 5139
= 3782 8
= 3784 946
imp 5141 5142
imp 934 5143
all 5144
= 3790 260
imp 3789 5146
imp 951 5147
all 5148
all 5149
spec 5049 5131 5050
spec 5150 1 5151
spec 5145 5013 5152
spec 5140 0 5153
mp 934 5154 982
+ 5012 5130
= 5156 5012
+ 54 811
+ 5060 5158
= 5159 5060
imp 1827 5160
imp 934 5161
= 1828 8
= 3808 946
imp 5163 5164
imp 934 5165
all 5166
= 3812 260
imp 1837 5168
imp 951 5169
all 5170
all 5171
spec 5089 5130 5090
spec 5172 1 5173
spec 5167 5012 5174
spec 5162 8 5175
mp 934 5176 982
spec 1874 20 1896
mp 934 5178 982
mp 494 5179 595
mp 5157 5177 5180
mp 5135 5155 5181
= 1 5132
= 493 5118
imp 3148 5184
imp 1927 5185
= 493 11
imp 3148 5187
imp 1911 5188
all 5189
spec 1922 1 1923
spec 5190 5014 5191
spec 5186 5132 5192
= 57 5013
spec 1931 5013 1933
= 57 5012
spec 1937 5012 1943
spec 1947 57 1953
mp 1955 5198 1966
mp 5196 5197 5199
mp 5194 5195 5200
mp 5117 5193 5201
= 1 5131
spec 3150 5131 3151
= 1 5130
spec 3155 5130 3156
spec 3160 1 3161
mp 3163 5207 3169
mp 5205 5206 5208
mp 5203 5204 5209
mp 5183 5202 5210
subst 5129 5133 5014 5182 5211
spec 240 1 314
subst 1928 493 5014 5212 5213
mp 5117 5128 5214
mp 5117 5215 5201
subst 2388 5015 5001 5116 5216
subst 2388 5001 317 5011 5217
mp 2359 4998 5218
intro 5219
mp 323 4997 5220
mp 4971 5221 314
mp 4980 4981 5222
intro 5223
mp 4972 4976 5224
mp 323 314 5225
mp 338 4967 5226
intro 5227
imp 339 95
imp 319 5229
mp 339 314 314
intro 5231
intro 5232
mp 5230 314 5233
intro 5234
dne 5235
mp 339 5228 5236
intro 5237
mp 319 314 314
intro 5239
intro 5240
mp 5230 314 5241
intro 5242
dne 5243
mp 319 5238 5244
intro 5245
mp 209 314 5246
= 8 1
= 11 113
imp 5249 95
all 5250
imp 5251 95
imp 5252 230
imp 122 5253
spec 203 8 314
spec 5254 1 5255
imp 4991 95
imp 4985 95
= 11 1
imp 5259 95
all 5260
imp 5261 95
imp 5258 5262
spec 273 1 314
spec 5263 8 5264
* 1 317
+ 57 5266
+ 5267 389
+ 5268 3417
s 5269
+ 5270 0
= 5271 5269
imp 5272 95
all 5273
imp 5274 95
+ 5267 331
* 8 317
+ 5276 5277
spec 173 5278 314
+ 128 3408
+ 5280 403
* 57 317
+ 5281 5282
+ 5283 0
= 5284 5269
imp 5285 95
all 5286
imp 5287 95
= 5271 5283
imp 5289 95
all 5290
imp 5291 95
+ 5267 417
+ 5293 3408
s 5294
+ 5295 0
+ 250 3433
+ 5297 423
+ 5298 5282
= 5296 5299
imp 5300 95
all 5301
imp 5302 95
+ 5299 0
= 5304 8
imp 5305 95
all 5306
imp 5307 95
= 5296 8
imp 5309 95
all 5310
imp 5311 95
imp 5308 5312
imp 5303 5313
+ 5267 443
+ 5315 3433
s 5316
+ 5317 0
= 5318 20
imp 5319 95
all 5320
imp 5321 95
= 5318 8
imp 5323 95
all 5324
imp 5325 95
imp 109 5326
imp 5322 5327
all 5328
+ 113 3417
+ 5330 329
+ 5331 5282
s 5278
spec 126 5333 314
spec 5329 5332 5334
spec 5314 5278 5335
+ 5333 0
= 5337 5332
spec 5290 0 314
+ 5270 8
= 5340 0
= 0 5283
= 5283 0
+ 328 2605
+ 61 5344
+ 5345 4578
+ 5344 4577
= 5347 476
+ 330 2611
+ 5349 4582
= 5350 506
+ 61 5349
+ 5352 4585
= 5353 511
imp 5351 5354
imp 494 5355
+ 388 2620
+ 5357 4590
= 5358 8
+ 61 5357
+ 5360 4593
= 5361 528
imp 5359 5362
imp 494 5363
all 5364
+ 416 2630
+ 5366 4599
= 5367 8
+ 61 5366
+ 5369 4602
= 5370 260
imp 5368 5371
imp 533 5372
all 5373
all 5374
+ 2072 554
+ 442 5376
+ 5377 113
= 5378 8
+ 61 5377
+ 5380 560
= 5381 260
imp 5379 5382
imp 533 5383
all 5384
all 5385
all 5386
spec 576 5344 589
spec 5387 4577 5388
spec 5375 57 5389
spec 5365 476 5390
spec 5356 0 5391
mp 494 5392 595
+ 2605 3492
= 5394 475
+ 2611 3498
= 5396 505
+ 603 2611
+ 5398 4630
= 5399 607
imp 5397 5400
imp 600 5401
+ 2620 3512
= 5403 8
+ 603 2620
+ 5405 4637
= 5406 616
imp 5404 5407
imp 600 5408
all 5409
+ 2630 3523
= 5411 8
+ 603 2630
+ 5413 4645
= 5414 260
imp 5412 5415
imp 621 5416
all 5417
all 5418
+ 5376 113
= 5420 8
+ 603 5376
+ 5422 560
= 5423 260
imp 5421 5424
imp 621 5425
all 5426
all 5427
all 5428
spec 650 2605 663
spec 5429 3492 5430
spec 5419 317 5431
spec 5410 475 5432
spec 5402 8 5433
mp 600 5434 669
+ 2681 3585
= 5436 680
imp 676 5437
imp 600 5438
+ 2688 3593
= 5440 616
imp 685 5441
imp 600 5442
all 5443
+ 2696 3601
= 5445 260
imp 695 5446
imp 621 5447
all 5448
all 5449
+ 603 554
+ 5451 560
= 5452 260
imp 705 5453
imp 621 5454
all 5455
all 5456
all 5457
spec 650 480 663
spec 5458 486 5459
spec 5450 317 5460
spec 5444 474 5461
spec 5439 20 5462
mp 600 5463 669
mp 672 5464 775
mp 5395 5435 5465
mp 5348 5393 5466
= 5282 4578
= 5331 5345
+ 781 5349
= 5281 5470
= 5282 0
+ 5470 0
= 5283 5473
imp 5472 5474
imp 5471 5475
= 5298 8
= 5299 11
imp 5472 5478
imp 5477 5479
all 5480
+ 249 3456
+ 5482 795
= 5483 8
+ 5483 20
= 5485 11
imp 230 5486
imp 5484 5487
all 5488
all 5489
spec 237 5331 314
spec 5490 5282 5491
spec 5481 5345 5492
spec 5476 4578 5493
= 5281 0
+ 2607 814
+ 2606 813
= 5497 5344
+ 2612 823
= 5499 5349
+ 2615 827
= 5501 5352
imp 5500 5502
imp 819 5503
+ 2621 835
= 5505 8
+ 2624 839
= 5507 528
imp 5506 5508
imp 819 5509
all 5510
+ 2631 849
= 5512 8
+ 2634 853
= 5514 260
imp 5513 5515
imp 845 5516
all 5517
all 5518
+ 519 5376
+ 5520 113
= 5521 8
+ 54 5520
+ 5523 864
= 5524 260
imp 5522 5525
imp 845 5526
all 5527
all 5528
all 5529
spec 879 2606 880
spec 5530 813 5531
spec 5519 57 5532
spec 5511 5344 5533
spec 5504 0 5534
mp 819 5535 886
+ 2605 812
= 5537 2605
+ 2611 822
= 5539 2611
+ 2650 893
= 5541 5398
imp 5540 5542
imp 674 5543
+ 2620 834
= 5545 8
+ 2657 901
= 5547 616
imp 5546 5548
imp 674 5549
all 5550
+ 2630 848
= 5552 8
+ 2665 910
= 5554 260
imp 5553 5555
imp 693 5556
all 5557
all 5558
+ 54 5376
+ 5560 707
= 5561 260
imp 5421 5562
imp 693 5563
all 5564
all 5565
all 5566
spec 723 2605 736
spec 5567 812 5568
spec 5559 317 5569
spec 5551 2605 5570
spec 5544 8 5571
mp 674 5572 742
+ 2681 937
= 5574 2681
imp 936 5575
imp 600 5576
+ 2688 944
= 5578 616
imp 943 5579
imp 600 5580
all 5581
+ 2696 954
= 5583 260
imp 953 5584
imp 621 5585
all 5586
all 5587
spec 5458 811 5459
spec 5588 317 5589
spec 5582 480 5590
spec 5577 20 5591
mp 600 5592 669
mp 932 5593 1004
mp 5538 5573 5594
mp 5498 5536 5595
= 5330 2607
+ 484 2612
= 5280 5598
+ 5598 0
= 5281 5600
imp 1012 5601
imp 5599 5602
= 5297 8
= 5298 11
imp 1018 5605
imp 5604 5606
all 5607
= 5482 8
+ 5482 20
= 5610 11
imp 230 5611
imp 5609 5612
all 5613
all 5614
spec 237 5330 314
spec 5615 329 5616
spec 5608 2607 5617
spec 5603 814 5618
= 5280 0
+ 810 2746
+ 809 2745
= 5622 2606
+ 820 2751
= 5624 2612
+ 826 2754
= 5626 2615
imp 5625 5627
imp 934 5628
+ 832 2760
= 5630 8
+ 838 2763
= 5632 946
imp 5631 5633
imp 934 5634
all 5635
+ 846 2770
= 5637 8
+ 852 2773
= 5639 260
imp 5638 5640
imp 951 5641
all 5642
all 5643
+ 863 560
= 5645 260
imp 862 5646
imp 951 5647
all 5648
all 5649
all 5650
spec 975 809 976
spec 5651 2745 5652
spec 5644 1 5653
spec 5636 2606 5654
spec 5629 0 5655
mp 934 5656 982
+ 481 2744
= 5658 2605
+ 497 2750
= 5660 2611
+ 892 2802
= 5662 2650
imp 5661 5663
imp 934 5664
+ 517 2759
= 5666 8
+ 900 2809
= 5668 946
imp 5667 5669
imp 934 5670
all 5671
+ 536 2769
= 5673 8
+ 909 2817
= 5675 260
imp 5674 5676
imp 951 5677
all 5678
all 5679
+ 917 560
= 5681 260
imp 633 5682
imp 951 5683
all 5684
all 5685
all 5686
spec 975 481 976
spec 5687 2744 5688
spec 5680 1 5689
spec 5672 2605 5690
spec 5665 8 5691
mp 934 5692 982
+ 677 2844
= 5694 2681
imp 936 5695
imp 674 5696
+ 686 2851
= 5698 616
imp 943 5699
imp 674 5700
all 5701
+ 696 2859
= 5703 260
imp 953 5704
imp 693 5705
all 5706
all 5707
spec 714 811 737
spec 5708 317 5709
spec 5702 480 5710
spec 5697 20 5711
mp 674 5712 742
mp 932 5713 1004
mp 5659 5693 5714
mp 5623 5657 5715
= 5280 1013
imp 4554 5717
imp 1011 5718
= 5297 11
imp 4560 5720
imp 1017 5721
all 5722
spec 1029 3417 1030
spec 5723 810 5724
spec 5719 2746 5725
mp 1009 5726 1091
mp 4550 5727 4751
subst 5620 5621 2607 5716 5728
mp 5597 5619 5729
mp 1008 5730 1558
subst 5495 5496 5345 5596 5731
mp 5469 5494 5732
* 57 4578
* 57 4577
= 5735 4577
* 57 1
= 5737 1
* 57 4582
= 5739 4582
* 57 4585
= 5741 4585
imp 5740 5742
imp 5738 5743
* 57 4590
= 5745 8
* 57 4593
= 5747 946
imp 5746 5748
imp 5738 5749
all 5750
= 5737 20
* 57 4599
= 5753 8
* 57 4602
= 5755 260
imp 5754 5756
imp 5752 5757
all 5758
all 5759
= 473 8
* 57 560
= 5762 260
imp 5761 5763
imp 5752 5764
all 5765
all 5766
all 5767
= 495 20
* 57 288
= 5770 260
imp 5761 5771
imp 5769 5772
all 5773
all 5774
all 5775
all 5776
spec 297 57 314
spec 5777 1 5778
spec 5768 4577 5779
spec 5760 1 5780
spec 5751 4577 5781
spec 5744 0 5782
spec 52 57 314
mp 5738 5783 5784
* 57 3492
= 5786 3492
* 57 3498
= 5788 3498
* 57 4630
= 5790 4630
imp 5789 5791
imp 5738 5792
* 57 3512
= 5794 8
* 57 4637
= 5796 946
imp 5795 5797
imp 5738 5798
all 5799
* 57 3523
= 5801 8
* 57 4645
= 5803 260
imp 5802 5804
imp 5752 5805
all 5806
all 5807
spec 5768 3492 5779
spec 5808 1 5809
spec 5800 3492 5810
spec 5793 8 5811
mp 5738 5812 5784
* 57 486
= 5814 486
* 57 500
= 5816 500
* 57 3585
= 5818 3585
imp 5817 5819
imp 5738 5820
* 57 520
= 5822 8
* 57 3593
= 5824 946
imp 5823 5825
imp 5738 5826
all 5827
* 57 539
= 5829 8
* 57 3601
= 5831 260
imp 5830 5832
imp 5752 5833
all 5834
all 5835
spec 5768 486 5779
spec 5836 1 5837
spec 5828 486 5838
spec 5821 20 5839
mp 5738 5840 5784
= 5282 317
* 57 745
= 5843 745
imp 5842 5844
imp 5738 5845
= 5282 8
= 5843 946
imp 5847 5848
imp 5738 5849
all 5850
= 5843 260
imp 5847 5852
imp 5752 5853
all 5854
all 5855
spec 5768 317 5779
spec 5856 1 5857
spec 5851 317 5858
spec 5846 113 5859
mp 5738 5860 5784
spec 62 317 314
mp 5842 5861 5862
mp 5815 5841 5863
mp 5787 5813 5864
mp 5736 5785 5865
= 5282 61
imp 4719 5867
imp 1955 5868
= 5282 65
imp 4719 5870
imp 1911 5871
all 5872
= 1292 65
imp 230 5874
imp 1911 5875
all 5876
all 5877
spec 281 57 314
spec 5878 317 5879
spec 5873 57 5880
spec 5869 4578 5881
= 0 57
subst 5883 57 1716 1970 1966
+ 1716 3050
+ 1729 3056
= 5886 1729
imp 3747 5887
imp 934 5888
+ 1741 3063
= 5890 946
imp 3753 5891
imp 934 5892
all 5893
+ 1754 3071
= 5895 260
imp 3760 5896
imp 951 5897
all 5898
all 5899
spec 1774 1094 1775
spec 5900 1 5901
spec 5894 1715 5902
spec 5889 0 5903
mp 934 5904 982
mp 3745 5905 3837
= 493 1907
imp 3148 5907
imp 1906 5908
spec 5190 1716 5191
spec 5909 3050 5910
mp 1904 5911 1970
mp 3126 5912 3173
subst 5129 5885 1716 5906 5913
subst 1928 493 1716 5914 5213
subst 1928 1716 57 5884 5915
mp 1955 5882 5916
mp 4697 5917 4741
subst 5472 5734 4578 5866 5918
mp 5468 5733 5919
subst 5343 5346 477 5467 5920
refl 5332
law 5922
subst 5342 5332 477 5921 5923
= 5333 2038
= 5270 2208
= 5340 2210
imp 105 5927
imp 5926 5928
= 5295 8
+ 5295 20
= 5931 11
imp 230 5932
imp 5930 5933
all 5934
= 5317 8
+ 5317 20
= 5937 11
imp 230 5938
imp 5936 5939
all 5940
all 5941
spec 237 5333 314
spec 5942 0 5943
spec 5935 2038 5944
spec 5929 1095 5945
= 5270 0
+ 57 5278
+ 57 5269
= 5949 0
= 5278 2238
= 5269 0
= 5949 1907
imp 5952 5953
imp 1906 5954
= 5294 0
+ 57 5294
= 5957 11
imp 5956 5958
imp 1911 5959
all 5960
spec 1922 5278 1923
spec 5961 1716 5962
spec 5955 2238 5963
mp 1904 5964 1970
= 5277 1093
= 5276 2417
= 5268 2580
= 3417 0
= 5269 2583
imp 5969 5970
imp 5968 5971
= 5293 8
= 5294 11
imp 4554 5974
imp 5973 5975
all 5976
= 5315 8
+ 5315 20
= 5979 11
imp 230 5980
imp 5978 5981
all 5982
all 5983
spec 237 5276 314
spec 5984 5277 5985
spec 5977 2417 5986
spec 5972 1093 5987
= 5268 0
= 5267 1716
= 5267 1905
= 5268 1907
imp 2731 5992
imp 5991 5993
= 5267 8
= 5293 11
imp 2735 5996
imp 5995 5997
all 5998
+ 5267 20
= 6000 11
imp 230 6001
imp 5995 6002
all 6003
all 6004
spec 237 5267 314
spec 6005 331 6006
spec 5999 1716 6007
spec 5994 2607 6008
= 5267 0
= 5266 3050
= 5266 0
= 5267 1907
imp 6012 6013
imp 1906 6014
= 5267 11
imp 6012 6016
imp 1911 6017
all 6018
spec 1922 5266 1923
spec 6019 1716 6020
spec 6015 3050 6021
mp 1904 6022 1970
* 1 4578
* 1 4577
= 6025 1094
* 1 1
= 6027 1
* 1 4582
= 6029 1099
* 1 4585
= 6031 3056
imp 6030 6032
imp 6028 6033
* 1 4590
= 6035 8
* 1 4593
= 6037 946
imp 6036 6038
imp 6028 6039
all 6040
= 6027 20
* 1 4599
= 6043 8
* 1 4602
= 6045 260
imp 6044 6046
imp 6042 6047
all 6048
all 6049
= 485 8
* 1 560
= 6052 260
imp 6051 6053
imp 6042 6054
all 6055
all 6056
all 6057
= 499 20
* 1 288
= 6060 260
imp 6051 6061
imp 6059 6062
all 6063
all 6064
all 6065
all 6066
spec 297 1 314
spec 6067 1 6068
spec 6058 4577 6069
spec 6050 1 6070
spec 6041 1094 6071
spec 6034 0 6072
spec 52 1 314
mp 6028 6073 6074
* 1 3492
= 6076 812
* 1 3498
= 6078 822
* 1 4630
= 6080 1153
imp 6079 6081
imp 6028 6082
* 1 3512
= 6084 8
* 1 4637
= 6086 946
imp 6085 6087
imp 6028 6088
all 6089
* 1 3523
= 6091 8
* 1 4645
= 6093 260
imp 6092 6094
imp 6042 6095
all 6096
all 6097
spec 6058 3492 6069
spec 6098 1 6099
spec 6090 812 6100
spec 6083 8 6101
mp 6028 6102 6074
* 1 486
= 6104 811
* 1 500
= 6106 821
* 1 3585
= 6108 937
imp 6107 6109
imp 6028 6110
* 1 520
= 6112 8
* 1 3593
= 6114 946
imp 6113 6115
imp 6028 6116
all 6117
* 1 539
= 6119 8
* 1 3601
= 6121 260
imp 6120 6122
imp 6042 6123
all 6124
all 6125
spec 6058 486 6069
spec 6126 1 6127
spec 6118 811 6128
spec 6111 20 6129
mp 6028 6130 6074
= 5266 1
* 1 745
= 6133 984
imp 6132 6134
imp 6028 6135
= 5266 8
= 6133 946
imp 6137 6138
imp 6028 6139
all 6140
= 6133 260
imp 6137 6142
imp 6042 6143
all 6144
all 6145
spec 6058 317 6069
spec 6146 1 6147
spec 6141 1 6148
spec 6136 113 6149
mp 6028 6150 6074
spec 55 317 314
mp 6132 6151 6152
mp 6105 6131 6153
mp 6077 6103 6154
mp 6026 6075 6155
= 5266 54
imp 4719 6157
imp 3163 6158
= 5266 65
imp 4719 6160
imp 3133 6161
all 6162
= 242 65
imp 230 6164
imp 3133 6165
all 6166
all 6167
spec 281 1 314
spec 6168 317 6169
spec 6163 1 6170
spec 6159 4578 6171
mp 3163 6172 3169
mp 4697 6173 4741
subst 6012 6024 3050 6156 6174
mp 6011 6023 6175
subst 6010 5885 1716 5906 6176
mp 5990 6009 6177
mp 2730 6178 3029
subst 5989 2608 2417 2729 6179
mp 5967 5988 6180
* 0 20
= 76 6182
spec 72 8 314
spec 6183 317 6184
subst 5969 328 1093 1522 6185
mp 5966 6181 6186
subst 5952 2418 2238 2577 6187
mp 5951 5965 6188
subst 5950 2239 2038 2400 6189
spec 240 5278 314
subst 5947 5948 2038 6190 6191
mp 5925 5946 6192
mp 1260 6193 1556
subst 5341 2039 477 2206 6194
subst 5341 477 5332 5924 6195
mp 5338 5339 6196
intro 6197
mp 5292 5336 6198
+ 5282 0
= 6200 3417
imp 6201 95
all 6202
imp 6203 95
+ 5281 0
= 6205 5268
imp 6206 95
all 6207
imp 6208 95
+ 5298 0
= 6210 5293
imp 6211 95
all 6212
imp 6213 95
= 6200 8
imp 6215 95
all 6216
imp 6217 95
+ 5293 8
= 5304 6219
imp 6220 95
all 6221
imp 6222 95
imp 6218 6223
imp 6214 6224
+ 5483 0
= 6226 5315
imp 6227 95
all 6228
imp 6229 95
+ 5485 0
+ 5315 8
= 6231 6232
imp 6233 95
all 6234
imp 6235 95
imp 109 6236
imp 6230 6237
all 6238
* 249 317
+ 552 6240
+ 6241 3239
+ 6242 0
= 6243 113
imp 6244 95
all 6245
imp 6246 95
+ 6242 20
+ 6248 0
= 6249 136
imp 6250 95
all 6251
imp 6252 95
imp 109 6253
imp 6247 6254
all 6255
all 6256
spec 145 5331 314
spec 6257 5276 6258
spec 6239 5282 6259
spec 6225 5277 6260
+ 5280 0
= 6262 5267
imp 6263 95
all 6264
imp 6265 95
+ 5297 0
= 6267 5267
imp 6268 95
all 6269
imp 6270 95
+ 5267 8
= 6210 6272
imp 6273 95
all 6274
imp 6275 95
imp 3278 6276
imp 6271 6277
+ 5482 0
= 6279 5267
imp 6280 95
all 6281
imp 6282 95
+ 5610 0
= 6284 6272
imp 6285 95
all 6286
imp 6287 95
imp 109 6288
imp 6283 6289
all 6290
+ 6241 0
= 6292 113
imp 6293 95
all 6294
imp 6295 95
+ 6241 20
+ 6297 0
= 6298 136
imp 6299 95
all 6300
imp 6301 95
imp 109 6302
imp 6296 6303
all 6304
all 6305
spec 145 5330 314
spec 6306 5267 6307
spec 6291 329 6308
spec 6278 331 6309
+ 3408 0
= 6311 5266
imp 6312 95
all 6313
imp 6314 95
+ 3433 0
= 6316 8
imp 6317 95
all 6318
imp 6319 95
= 6267 3279
imp 6321 95
all 6322
imp 6323 95
imp 6320 6324
imp 3273 6325
spec 3298 3417 3315
spec 6326 5266 6327
mp 3268 6328 314
= 129 1
imp 6330 95
all 6331
imp 6332 95
= 6316 484
imp 6334 95
all 6335
imp 6336 95
imp 3337 6337
imp 6333 6338
= 3269 1
imp 6340 95
all 6341
imp 6342 95
* 250 20
+ 6344 0
= 6345 484
imp 6346 95
all 6347
imp 6348 95
imp 109 6349
imp 6343 6350
all 6351
= 3286 113
imp 6353 95
all 6354
imp 6355 95
* 249 20
+ 6357 0
= 6358 149
imp 6359 95
all 6360
imp 6361 95
imp 109 6362
imp 6356 6363
all 6364
all 6365
spec 158 20 314
spec 6366 1 6367
spec 6352 317 6368
spec 6339 317 6369
mp 307 6370 314
mp 3329 6371 3382
mp 6315 6329 6372
mp 6266 6310 6373
mp 3264 6374 3322
mp 6209 6261 6375
= 239 113
imp 6377 95
all 6378
imp 6379 95
= 6200 149
imp 6381 95
all 6382
imp 6383 95
imp 3337 6384
imp 6380 6385
= 239 128
imp 6387 95
all 6388
imp 6389 95
+ 1292 0
= 6391 4894
imp 6392 95
all 6393
imp 6394 95
imp 109 6395
imp 6390 6396
all 6397
= 6391 149
imp 6399 95
all 6400
imp 6401 95
imp 109 6402
imp 6380 6403
all 6404
all 6405
spec 158 57 314
spec 6406 8 6407
spec 6398 317 6408
spec 6386 317 6409
mp 4991 6410 314
mp 3329 6411 3382
mp 6204 6376 6412
mp 5288 6199 6413
mp 5275 5279 6414
intro 6415
mp 5257 5265 6416
mp 213 5256 6417
= 161 1
imp 6419 95
all 6420
imp 6421 95
imp 6422 95
= 368 8
imp 6424 95
all 6425
imp 6426 95
imp 6427 95
imp 6428 5252
spec 273 8 314
spec 6429 1 6430
= 239 160
imp 6432 95
all 6433
imp 6434 95
= 239 367
imp 6436 95
all 6437
imp 6438 95
imp 6427 4985
imp 6439 6440
spec 4994 9 4995
spec 6441 1 6442
= 3279 9
spec 6433 8 314
= 1711 0
= 0 160
= 160 0
= 1711 1907
imp 230 6449
imp 1906 6450
= 1712 11
imp 1445 6452
imp 1911 6453
all 6454
spec 1922 8 1923
spec 6455 1716 6456
spec 6451 1286 6457
mp 1904 6458 1970
mp 1439 6459 1520
subst 6446 3966 3858 4024 6460
spec 240 8 314
subst 6448 3279 3858 6461 6462
refl 9
law 6464
subst 6447 9 3858 6463 6465
mp 1904 6458 5915
mp 1439 6467 1520
subst 6446 3966 3858 4024 6468
subst 6446 3858 9 6466 6469
mp 6444 6445 6470
intro 6471
mp 6435 6443 6472
mp 6422 6473 314
mp 4980 4981 6474
intro 6475
mp 6423 6431 6476
mp 208 6418 6477
intro 6478
mp 332 6479 4951
intro 6480
mp 327 6481 4959
mp 5248 314 6482
intro 6483
gen 6484
mp 337 314 6485
intro 6486
dne 6487
intro 6488
mp 338 6489 5226
intro 6490
mp 339 6491 5236
intro 6492
mp 319 6493 5244
intro 6494
mp 214 5247 6495
intro 6496
mp 217 316 6497
intro 6498
gen 6499
intro 6500
gen 6501
gen 6502
intro 6503
+ 4909 128
* 249 6505
= 6506 0
* 283 0
+ 6508 285
* 249 250
* 6510 8
* 249 128
+ 6511 6512
= 6513 0
+ 76 285
+ 149 6512
+ 149 0
= 6516 6517
refl 6515
law 6519
subst 6518 285 8 314 6520
+ 70 6512
= 6513 6522
refl 6509
law 6524
subst 6523 283 20 314 6525
subst 6514 6515 260 6521 6526
* 128 250
* 0 6528
* 113 250
+ 6529 6530
= 0 6513
+ 6529 285
* 250 249
* 8 6534
+ 6535 6512
+ 6535 0
= 6536 6537
* 0 249
= 255 6539
spec 72 250 314
spec 6540 113 6541
refl 6533
law 6543
subst 6538 285 6530 6542 6544
+ 0 6512
= 6513 6546
= 6511 0
* 6528 0
* 6534 8
= 6550 0
* 0 250
* 128 6552
* 8 249
* 250 6554
= 6555 0
* 0 128
* 6557 250
* 8 250
* 6559 0
* 8 257
= 6560 6561
spec 92 0 314
spec 91 128 6563
spec 6562 250 6564
* 287 250
* 4909 249
= 6567 6539
= 257 6552
spec 72 128 314
spec 6569 0 6570
refl 6566
law 6572
subst 6568 287 6557 6571 6573
= 0 6567
* 4909 0
* 250 65
= 6576 6577
* 249 8
* 6579 0
* 249 65
= 6580 6581
all 6582
spec 92 128 314
spec 6583 0 6584
spec 6578 250 6585
subst 6575 6566 6553 6586 6573
subst 6556 6566 6558 6574 6587
subst 6556 6558 6529 6565 6588
* 128 257
* 250 6579
= 6591 257
spec 6540 0 6541
refl 6590
law 6594
subst 6592 257 6552 6593 6595
* 6534 0
* 250 255
= 6597 6598
spec 6583 250 6584
spec 6599 0 6600
subst 6551 6590 6553 6596 6601
subst 6551 6553 6529 6589 6602
= 6511 70
spec 6540 128 6541
refl 6508
law 6606
subst 6604 283 6528 6605 6607
subst 6548 6549 6529 6603 6608
subst 6547 6508 6529 6609 6525
subst 6514 6533 6531 6545 6610
subst 6532 6509 6531 6611 6525
+ 6557 113
* 250 6613
+ 6559 128
* 249 6615
= 6616 0
* 250 6557
+ 6618 285
* 249 6559
+ 6620 6512
= 6621 0
= 6621 6546
= 6620 0
* 0 283
* 8 6510
= 6626 65
refl 6625
law 6628
subst 6627 283 6528 6605 6629
* 6552 128
* 6554 0
* 8 255
= 6632 6633
spec 91 250 6563
spec 6634 128 6635
* 257 128
* 6579 250
= 6638 6552
refl 6637
law 6640
subst 6639 257 6552 6593 6641
= 0 6638
* 552 8
* 6644 0
* 552 65
= 6645 6646
all 6647
spec 92 250 314
spec 6648 0 6649
spec 6582 128 6650
subst 6643 6637 6618 6651 6641
subst 6624 6637 6631 6642 6652
subst 6624 6631 6625 6636 6653
subst 6624 6625 6529 6630 6654
refl 6619
law 6656
subst 6623 6618 6529 6655 6657
subst 6622 6533 6531 6545 6658
+ 6559 0
* 249 6660
+ 6620 255
= 6661 6662
* 552 11
* 552 0
+ 6644 6665
= 6664 6666
all 6667
spec 80 250 314
spec 6668 6557 6669
spec 6663 113 6670
subst 6617 6619 6531 6659 6671
= 6506 255
+ 0 128
= 6505 6674
refl 288
law 6676
subst 6675 287 6557 6571 6677
refl 289
law 6679
subst 6673 288 6613 6678 6680
subst 6507 6614 6531 6672 6681
subst 6507 6531 6509 6612 6682
subst 6507 6509 260 6527 6683
intro 6684
intro 6685
gen 6686
gen 6687
gen 6688
gen 6689
gen 6690
gen 6691
mp 298 6504 6692
intro 6693
* 128 113
= 6695 0
* 8 20
* 20 113
= 6698 76
refl 6697
law 6700
subst 6699 20 0 314 6701
= 6695 4747
refl 275
law 6704
subst 6703 113 8 314 6705
subst 6696 6697 65 6702 6706
intro 6707
intro 6708
gen 6709
gen 6710
gen 6711
gen 6712
mp 282 6694 6713
intro 6714
imp 188 95
spec 227 0 314
spec 226 8 6717
mp 6716 6718 314
mp 196 314 6719
intro 6720
dne 6721
intro 6722
gen 6723
gen 6724
mp 274 6715 6725
intro 6726
+ 6644 250
+ 6579 128
+ 6728 6729
= 6730 0
* 251 0
+ 6732 253
+ 552 249
* 6734 8
+ 250 128
+ 6735 6736
= 6737 0
+ 76 253
+ 149 6736
= 6740 6517
refl 6739
law 6742
subst 6741 253 8 314 6743
+ 70 6736
= 6737 6745
refl 6733
law 6747
subst 6746 251 20 314 6748
subst 6738 6739 260 6744 6749
+ 113 128
+ 6539 6751
+ 6552 6752
= 0 6737
+ 6552 6539
+ 6755 6751
* 8 552
+ 6554 6757
+ 6758 0
+ 6757 0
+ 6554 6760
= 6759 6761
* 20 552
+ 6763 8
+ 6764 0
+ 6763 11
= 6765 6766
all 6767
spec 26 6552 314
spec 6768 6539 6769
spec 6762 6751 6770
+ 6755 253
+ 6758 6736
= 6773 6759
+ 0 250
= 3269 6775
spec 18 128 314
spec 6776 113 6777
refl 6772
law 6779
subst 6774 253 6751 6778 6780
+ 0 6736
= 6737 6782
= 6735 0
+ 250 249
* 6785 0
+ 249 552
* 6787 8
= 6788 0
+ 257 255
+ 6579 6644
= 6791 0
+ 6552 255
+ 6554 6644
+ 6554 0
= 6794 6795
* 0 552
= 6665 6797
spec 72 249 314
spec 6798 0 6799
refl 6793
law 6801
subst 6796 255 6539 6800 6802
+ 0 6644
= 6791 6804
refl 6790
law 6806
subst 6805 257 6552 6593 6807
subst 6792 6793 6755 6803 6808
* 6787 0
+ 255 6665
= 6810 6811
+ 552 8
* 6813 0
+ 6665 65
= 6814 6815
all 6816
spec 86 250 314
spec 6817 249 6818
spec 6812 0 6819
subst 6789 6790 6755 6809 6820
= 6735 70
+ 0 552
= 3299 6823
spec 18 249 314
spec 6824 250 6825
refl 6732
law 6827
subst 6822 251 6785 6826 6828
subst 6784 6786 6755 6821 6829
subst 6783 6732 6755 6830 6748
subst 6738 6772 6756 6781 6831
subst 6738 6756 6753 6771 6832
subst 6754 6733 6753 6833 6748
+ 6539 128
+ 6552 113
+ 6835 6836
+ 6757 250
+ 6554 128
+ 6838 6839
= 6840 0
+ 6552 6751
+ 6539 6842
+ 6757 6795
= 6844 6761
v n8
* 20 6846
+ 6847 11
+ 6847 0
+ 8 6849
= 6848 6850
all 6851
spec 37 6539 314
spec 6852 6552 6853
spec 6845 6751 6854
+ 128 6836
+ 6539 6856
+ 250 6839
+ 6757 6858
= 6859 6760
= 6858 0
+ 6552 253
+ 6554 6736
= 6863 6795
refl 6862
law 6865
subst 6864 253 6751 6778 6866
+ 250 6795
+ 6554 3269
= 6868 6869
+ 249 11
+ 8 3286
= 6871 6872
all 6873
spec 37 128 314
spec 6874 6552 6875
spec 6870 113 6876
subst 6861 6862 6842 6867 6877
refl 6857
law 6879
subst 6860 6856 6842 6878 6880
+ 6838 0
+ 6757 3269
= 6882 6883
+ 6847 8
+ 6885 0
= 6886 6848
all 6887
spec 26 6539 314
spec 6888 128 6889
spec 6884 6836 6890
subst 6841 6857 6843 6881 6891
subst 6841 6843 6753 6855 6892
+ 6835 258
+ 6838 6729
= 6895 6882
= 6729 6674
refl 258
law 6898
subst 6897 257 6552 6593 6899
refl 6894
law 6901
subst 6896 258 6836 6900 6902
+ 0 6729
= 6730 6904
= 6728 6775
refl 256
law 6907
subst 6906 255 6539 6800 6908
refl 259
law 6910
subst 6905 256 6835 6909 6911
subst 6731 6894 6837 6903 6912
subst 6731 6837 6753 6893 6913
subst 6731 6753 6733 6834 6914
subst 6731 6733 260 6750 6915
intro 6916
intro 6917
gen 6918
gen 6919
gen 6920
gen 6921
gen 6922
gen 6923
gen 6924
mp 270 6727 6925
intro 6926
+ 485 8
= 0 6928
= 6928 0
spec 6 0 314
= 6928 16
refl 243
law 6933
subst 6932 242 1 1063 6934
subst 6930 5 0 6931 6935
subst 6929 243 0 6936 6934
subst 230 0 243 6937 314
intro 6938
gen 6939
gen 6940
gen 6941
mp 248 6927 6942
intro 6943
spec 18 0 314
spec 17 57 6945
+ 8 57
= 0 6947
= 6947 0
s 2
s 1470
= 6951 177
refl 6950
law 6953
subst 6952 2 0 1528 6954
addS 0 1
law 6956
subst 6949 6950 177 6955 6957
refl 3646
law 6959
subst 6948 3646 177 6958 6960
subst 3741 3646 239 6946 6961
gen 6962
mp 241 6944 6963
intro 6964
= 253 0
+ 8 20
+ 20 113
= 6968 28
refl 6967
law 6970
subst 6969 20 0 314 6971
+ 0 113
= 253 6973
refl 231
law 6975
subst 6974 113 8 314 6976
subst 6966 6967 11 6972 6977
intro 6978
intro 6979
gen 6980
gen 6981
gen 6982
gen 6983
mp 238 6965 6984
intro 6985
imp 218 95
spec 199 0 314
spec 198 8 6988
imp 122 95
imp 6990 5252
spec 190 8 314
spec 6991 0 6992
mp 184 6993 314
mp 188 6989 6994
imp 230 122
spec 111 8 314
spec 6996 0 6997
refl 0
law 6999
subst 218 0 8 314 7000
mp 105 6998 7001
mp 109 314 7002
intro 7003
mp 6987 6995 7004
intro 7005
gen 7006
gen 7007
mp 228 6986 7008
intro 7009
mp 209 314 314
intro 7011
intro 7012
mp 216 314 7013
intro 7014
dne 7015
spec 103 8 314
mp 208 7016 7017
= 0 340
refl 5
law 7020
subst 7019 5 0 6931 7021
subst 105 5 8 7018 7022
intro 7023
gen 7024
gen 7025
mp 221 7010 7026
intro 7027
= 161 20
imp 7029 95
all 7030
imp 7031 95
spec 173 8 314
= 368 20
imp 7034 95
all 7035
imp 7036 95
imp 109 6427
imp 7037 7038
= 375 20
imp 7040 95
all 7041
imp 7042 95
imp 109 379
imp 7043 7044
all 7045
spec 126 9 314
spec 7046 0 7047
spec 7039 8 7048
imp 230 95
imp 7050 6427
imp 122 7051
spec 199 8 314
spec 7052 0 7053
mp 109 7054 314
mp 192 7055 314
mp 196 7049 7056
mp 188 7057 314
mp 7032 7033 7058
intro 7059
dne 7060
intro 7061
intro 7062
gen 7063
gen 7064
mp 204 7028 7065
intro 7066
spec 182 0 314
mp 176 7068 314
spec 4861 0 314
+ 374 8
= 7071 0
= 0 113
= 0 134
refl 136
law 7075
subst 7074 136 20 314 7076
refl 20
law 7078
subst 7073 20 136 7077 7079
= 7071 129
refl 8
law 7082
subst 312 8 177 314 7083
+ 57 6973
+ 113 177
+ 128 9
= 0 7087
= 7087 0
+ 113 239
+ 128 3279
= 7091 0
+ 57 114
+ 128 8
+ 57 7094
= 7095 239
= 129 6674
spec 18 113 314
spec 7097 0 7098
refl 7093
law 7100
subst 7096 114 6973 7099 7101
+ 128 239
+ 57 129
= 7103 7104
+ 250 11
+ 8 3269
= 7106 7107
all 7108
spec 37 113 314
spec 7109 57 7110
spec 7105 0 7111
subst 7092 7093 7085 7102 7112
= 7087 129
refl 7086
law 7115
subst 7114 177 239 6962 7116
subst 7089 7090 7085 7113 7117
subst 7088 7086 7085 7118 7116
+ 1712 0
+ 1913 8
= 7121 0
+ 1913 0
= 7123 7104
+ 3279 0
+ 57 11
= 7125 7126
all 7127
spec 26 57 314
spec 7128 113 7129
spec 7124 0 7130
subst 7122 7093 7085 7102 7131
= 7071 16
+ 113 57
spec 7097 57 7098
+ 128 57
= 0 7136
= 7136 0
s 1049
+ 128 1
s 7140
= 7141 177
refl 7139
law 7143
subst 7142 1049 113 1051 7144
addS 113 1
law 7146
subst 7138 7139 367 7145 7147
refl 7134
law 7149
subst 7137 7134 367 7148 7150
subst 1701 7134 1712 7135 7151
refl 368
law 7153
subst 7133 367 1712 7152 7154
subst 7072 7120 7085 7132 7155
subst 7072 7085 7086 7119 7156
subst 7081 177 8 7084 7157
subst 7072 136 20 7080 7158
mp 7034 7070 7159
intro 7160
mp 4863 314 7161
intro 7162
gen 7163
mp 180 7069 7164
intro 7165
dne 7166
mp 7037 314 7167
intro 7168
= 113 114
subst 218 0 1 314 7000
= 0 1049
refl 1984
law 7173
subst 7172 1984 20 1986 7174
subst 7170 1 0 7171 7175
subst 1445 28 8 314 7176
mp 40 314 7177
intro 7178
dne 7179
mp 7037 314 7180
intro 7181
mp 176 7169 7182
intro 7183
dne 7184
mp 7037 314 7185
intro 7186
gen 7187
mp 108 314 7188
intro 7189
dne 7190
intro 7191
intro 7192
gen 7193
gen 7194
mp 200 7067 7195
intro 7196
= 11 160
imp 7198 95
all 7199
imp 7200 95
imp 271 7201
all 7202
imp 190 7203
all 7204
imp 103 95
imp 7206 5262
all 7207
ind 190
spec 103 0 314
mp 103 314 7210
intro 7211
dne 7212
intro 7213
gen 7214
mp 7208 7209 7215
= 28 367
imp 7217 95
all 7218
imp 7219 95
= 11 374
imp 7221 95
all 7222
imp 7223 95
spec 167 0 314
spec 166 20 7225
= 129 8
imp 7227 95
all 7228
imp 7229 95
imp 7230 95
imp 7231 384
spec 7232 0 314
= 375 9
imp 7234 95
all 7235
imp 7236 95
imp 7230 7237
spec 167 20 314
spec 7238 0 7239
mp 122 7240 314
subst 379 177 8 7084 7241
mp 7037 314 7242
intro 7243
mp 6990 7233 7244
mp 5252 7226 7245
subst 7224 177 8 7084 7246
mp 7220 314 7247
intro 7248
gen 7249
mp 180 7069 7250
intro 7251
dne 7252
mp 7201 314 7253
intro 7254
= 11 367
imp 7256 95
all 7257
imp 7258 95
spec 103 9 314
subst 7259 1 0 7171 7260
mp 7201 314 7261
intro 7262
mp 176 7255 7263
intro 7264
dne 7265
intro 7266
gen 7267
intro 7268
gen 7269
mp 7205 7216 7270
mp 191 7197 7271
intro 7272
= 177 1
imp 7274 95
= 9 177
imp 7276 95
all 7277
imp 7278 95
imp 7275 7279
imp 182 7280
all 7281
imp 3163 95
= 1 177
imp 7284 95
all 7285
imp 7286 95
imp 7283 7287
ind 182
mp 3163 314 3169
intro 7290
dne 7291
intro 7292
mp 7288 7289 7293
= 177 177
spec 7277 0 314
refl 177
law 7297
mp 7295 7296 7298
intro 7299
intro 7300
intro 7301
gen 7302
mp 7282 7294 7303
mp 183 7273 7304
intro 7305
nz 0
law 7307
+ 8 177
= 7309 1470
+ 0 9
= 7311 2
= 9 1
imp 7312 7313
+ 0 160
= 7315 16
imp 7316 3725
all 7317
spec 49 177 314
spec 7318 1 7319
spec 7314 8 7320
+ 20 9
= 7322 0
+ 160 8
= 7324 0
= 0 1984
refl 1470
law 7327
subst 7326 1470 8 1472 7328
subst 7325 8 1470 7329 314
+ 57 16
= 0 7324
+ 1711 8
= 7333 0
+ 57 21
= 7335 239
= 28 45
spec 18 8 314
spec 7337 0 7338
refl 7126
law 7340
subst 7336 11 16 7339 7341
+ 1711 0
+ 57 28
= 7343 7344
spec 7128 8 7129
spec 7345 0 7346
subst 7334 7126 7331 7342 7347
= 7324 16
spec 7337 57 7338
+ 20 57
= 0 7351
= 7351 0
s 1984
= 7354 177
refl 6951
law 7356
subst 7355 1470 8 1472 7357
addS 8 1
law 7359
subst 7353 6951 9 7358 7360
refl 6947
law 7362
subst 7352 6947 9 7361 7363
subst 6448 6947 3279 7350 7364
refl 10
law 7366
subst 7349 9 3279 7365 7367
subst 7325 7125 7331 7348 7368
subst 7332 10 7331 7369 7367
+ 8 239
+ 20 3279
= 7372 0
+ 20 239
= 7374 7344
+ 113 11
+ 8 114
= 7376 7377
all 7378
spec 37 8 314
spec 7379 57 7380
spec 7375 0 7381
subst 7373 7126 7331 7342 7382
= 7322 28
refl 7309
law 7385
subst 7384 177 239 6962 7386
subst 7323 7371 7331 7383 7387
subst 7323 7331 10 7370 7388
subst 7323 10 1470 7330 7389
mp 7310 7321 7390
mp 7274 7308 7391
mp 95 314 7392
intro 7393
gen 7394
mp 171 314 7395
intro 7396
dne 7397
intro 7398
gen 7399
mp 174 7306 7400
intro 7401
= 368 160
imp 7403 95
all 7404
imp 7405 95
spec 7404 0 314
+ 367 8
= 7408 177
= 0 136
refl 28
law 7411
subst 7410 28 8 314 7412
subst 312 8 28 7413 7083
= 7408 0
+ 57 45
s 28
s 136
= 0 7418
= 7418 0
+ 45 57
+ 8 113
+ 7422 57
= 7423 0
+ 0 1711
= 7371 7126
spec 37 0 314
spec 36 57 7427
spec 7426 20 7428
+ 0 7351
+ 8 7134
= 7431 11
= 114 6973
spec 18 20 314
spec 7433 57 7434
refl 7430
law 7436
subst 7432 7351 1711 7435 7437
+ 7422 0
= 7439 7377
spec 26 0 314
spec 25 20 7441
spec 7440 57 7442
subst 7424 7430 7425 7438 7443
subst 7424 7425 7416 7429 7444
s 45
= 0 7423
+ 45 1
s 7448
+ 7422 1
s 7450
= 7451 177
add0 45
law 7453
refl 7449
law 7455
subst 7452 7448 45 7454 7456
addS 45 1
law 7458
subst 7424 7449 7446 7457 7459
refl 7421
law 7461
subst 7447 7421 7446 7460 7462
= 7418 177
spec 7433 0 7434
refl 7417
law 7466
subst 7464 28 45 7465 7467
subst 7420 7446 7421 7463 7468
subst 7420 7421 7416 7445 7469
subst 7419 7417 7416 7470 7467
+ 1712 8
= 7472 0
+ 57 136
= 7474 239
refl 7344
law 7476
subst 7475 28 45 7465 7477
= 7120 7093
spec 7128 20 7129
spec 7479 0 7480
subst 7473 7344 7416 7478 7481
= 7408 16
= 0 7134
= 7134 0
= 7139 177
refl 7354
law 7487
subst 7486 1984 20 1986 7488
addS 20 1
law 7490
subst 7485 7354 160 7489 7491
refl 7351
law 7493
subst 7484 7351 160 7492 7494
subst 1697 7351 1711 7435 7495
refl 161
law 7497
subst 7483 160 1711 7496 7498
subst 7415 7343 7416 7482 7499
subst 7415 7416 7417 7471 7500
subst 7409 28 8 7414 7501
mp 162 7407 7502
intro 7503
mp 7406 314 7504
intro 7505
gen 7506
mp 108 314 7507
intro 7508
dne 7509
intro 7510
gen 7511
gen 7512
mp 168 7402 7513
intro 7514
+ 285 0
= 7516 147
imp 7517 95
all 7518
imp 7519 95
+ 6512 0
= 7521 285
imp 7522 95
all 7523
imp 7524 95
* 8 113
+ 7526 287
+ 285 7527
= 7528 147
spec 7523 7527 314
* 20 128
+ 7531 70
+ 6512 7532
= 7533 4747
+ 250 8
= 0 250
= 0 1024
refl 7535
law 7538
subst 7537 7535 128 314 7539
refl 128
law 7541
subst 7536 128 7535 7540 7542
* 1024 8
+ 7531 7544
+ 6512 7545
* 1024 0
= 7546 7547
= 0 7094
refl 114
law 7550
subst 7549 114 20 314 7551
subst 7073 20 114 7552 7079
= 7546 0
+ 7526 6530
+ 6552 7555
+ 70 7556
* 7535 114
* 1024 7094
= 0 7559
= 7559 0
+ 8 250
* 7562 6973
+ 20 249
+ 8 128
* 7564 7565
= 7566 0
+ 70 7526
+ 6552 6530
+ 7568 7569
+ 6697 7531
* 128 249
+ 6554 7572
+ 7571 7573
= 7574 0
+ 7526 7569
+ 70 7576
+ 7531 7573
+ 6697 7578
+ 6697 0
= 7579 7580
+ 7531 6795
+ 7531 0
+ 6554 7583
= 7582 7584
+ 6530 11
+ 6530 0
+ 8 7587
= 7586 7588
all 7589
spec 37 7526 314
spec 7590 6552 7591
spec 7585 6530 7592
refl 7577
law 7594
subst 7581 7576 7556 7593 7595
+ 7571 0
+ 6697 7583
= 7597 7598
+ 6698 8
+ 7600 0
+ 6698 11
= 7601 7602
all 7603
spec 26 70 314
spec 7604 7526 7605
spec 7599 7569 7606
subst 7575 7577 7557 7596 7607
* 8 6973
* 250 6973
+ 7609 7610
* 20 7565
* 249 7565
+ 7612 7613
= 7614 0
+ 7568 7610
+ 7571 7613
= 7617 7597
= 7613 0
+ 257 285
+ 6579 6512
= 7621 0
+ 6552 285
+ 6554 6512
= 7624 6795
refl 7623
law 7626
subst 7625 285 6530 6542 7627
= 7621 6546
refl 7620
law 7630
subst 7629 257 6552 6593 7631
subst 7622 7623 7569 7628 7632
* 249 11
+ 6579 255
= 7634 7635
spec 6668 0 6669
spec 7636 113 7637
subst 7619 7620 7569 7633 7638
refl 7616
law 7640
subst 7618 7610 7569 7639 7641
+ 0 7613
= 7614 7643
= 7612 0
+ 65 7526
+ 75 7531
+ 0 7531
= 7647 7648
spec 6183 0 6184
refl 7646
law 7651
subst 7649 65 70 7650 7652
* 113 11
+ 149 4746
= 7654 7655
all 7656
spec 80 8 314
spec 7657 0 7658
spec 78 113 7659
subst 7645 7646 7568 7653 7660
refl 7611
law 7662
subst 7644 7609 7568 7661 7663
subst 7615 7616 7570 7642 7664
* 7564 0
+ 76 255
= 7666 7667
* 136 0
+ 4746 65
= 7669 7670
all 7671
spec 86 8 314
spec 7672 250 7673
spec 7668 6973 7674
subst 7567 7611 7570 7665 7675
subst 7567 7570 7557 7608 7676
* 7562 114
* 7564 7094
= 7679 7666
refl 7678
law 7681
subst 7680 114 6973 7099 7682
* 0 7094
= 7559 7684
+ 0 249
= 3286 7686
spec 18 250 314
spec 7687 8 7688
refl 7558
law 7690
subst 7685 7535 7562 7689 7691
subst 7561 7678 7563 7683 7692
subst 7561 7563 7557 7677 7693
subst 7560 7558 7557 7694 7691
+ 6552 7526
+ 70 7696
+ 6530 7697
+ 6554 7531
+ 6697 7699
+ 7572 7700
= 7701 0
+ 6530 7696
+ 70 7703
+ 7572 7699
+ 6697 7705
= 7706 7580
= 7705 0
+ 6530 7526
+ 6552 7709
+ 7572 7531
+ 6554 7711
= 7712 6795
+ 7572 0
+ 0 7572
= 7714 7715
spec 18 6530 314
spec 7716 7526 7717
refl 7710
law 7719
subst 7713 7709 7555 7718 7720
+ 7572 6795
+ 6554 7714
= 7722 7723
* 250 552
+ 7725 11
+ 7725 0
+ 8 7727
= 7726 7728
all 7729
spec 37 6530 314
spec 7730 6552 7731
spec 7724 7526 7732
subst 7708 7710 7556 7721 7733
refl 7704
law 7735
subst 7707 7703 7556 7734 7736
+ 7572 7580
+ 6697 7714
= 7738 7739
spec 7730 70 7731
spec 7740 7696 7741
subst 7702 7704 7557 7737 7742
* 7535 0
+ 7526 7744
+ 6530 7745
+ 7572 7545
= 7747 7714
= 7545 0
+ 70 6552
+ 7526 7750
+ 6697 6554
+ 7531 7752
= 7753 0
+ 7526 6552
+ 70 7755
+ 7531 6554
+ 6697 7757
= 7758 7580
= 7583 7648
spec 18 7526 314
spec 7760 6552 7761
refl 7756
law 7763
subst 7759 7755 7696 7762 7764
+ 7531 7580
= 7766 7598
spec 7590 70 7591
spec 7767 6552 7768
subst 7754 7756 7697 7765 7769
= 7545 7583
= 7544 0
* 7562 0
* 7564 8
= 7774 0
+ 65 257
+ 75 6579
= 7777 0
+ 70 257
+ 6697 6579
= 7780 7580
refl 7779
law 7782
subst 7781 257 6552 6593 7783
+ 0 6579
= 7777 7785
refl 7776
law 7787
subst 7786 65 70 7650 7788
subst 7778 7779 7750 7784 7789
spec 7668 0 7674
subst 7775 7776 7750 7790 7791
= 7544 70
refl 7744
law 7794
subst 7793 7535 7562 7689 7795
subst 7772 7773 7750 7792 7796
refl 7745
law 7798
subst 7771 7744 7750 7797 7799
subst 7749 7751 7697 7770 7800
refl 7746
law 7802
subst 7748 7745 7697 7801 7803
+ 0 7545
= 7546 7805
+ 285 7745
refl 7807
law 7808
subst 7806 285 6530 6542 7809
subst 7554 7746 7698 7804 7810
subst 7554 7698 7557 7743 7811
subst 7554 7557 7558 7695 7812
subst 7548 114 20 7553 7813
subst 7534 7535 128 7543 7814
mp 7529 7530 7815
intro 7816
mp 7525 314 7817
intro 7818
gen 7819
mp 117 314 7820
intro 7821
dne 7822
mp 7520 314 7823
intro 7824
gen 7825
mp 132 314 7826
intro 7827
dne 7828
intro 7829
intro 7830
gen 7831
gen 7832
gen 7833
gen 7834
mp 159 7515 7835
intro 7836
+ 250 113
+ 7838 0
= 7839 134
imp 7840 95
all 7841
imp 7842 95
+ 249 128
+ 7844 0
= 7845 7838
imp 7846 95
all 7847
imp 7848 95
+ 7838 11
= 7850 134
spec 7847 11 314
+ 7844 21
= 7853 6973
= 7853 3291
= 7853 0
+ 113 250
+ 8 7857
+ 0 7858
+ 7535 114
+ 1024 7094
= 0 7861
= 7861 0
+ 7562 6973
+ 7564 7565
= 7865 0
+ 0 7857
+ 8 7867
spec 7379 0 7380
spec 35 7857 7869
+ 250 6973
+ 8 7871
+ 249 7565
+ 20 7873
= 7874 28
= 7873 0
+ 0 7838
+ 8 7844
= 7878 11
spec 7687 113 7688
refl 7877
law 7881
subst 7879 7838 7857 7880 7882
+ 552 11
+ 8 3299
= 7884 7885
all 7886
spec 37 250 314
spec 7887 0 7888
spec 6873 113 7889
subst 7876 7877 7867 7883 7890
refl 7872
law 7892
subst 7875 7871 7867 7891 7893
+ 7564 0
+ 20 3286
= 7895 7896
+ 136 0
= 7898 7376
all 7899
spec 26 8 314
spec 7900 250 7901
spec 7897 6973 7902
subst 7866 7872 7868 7894 7903
subst 7866 7868 7859 7870 7904
+ 7562 114
+ 7564 7094
= 7907 7895
refl 7906
law 7909
subst 7908 114 6973 7099 7910
+ 0 7094
= 7861 7912
refl 7860
law 7914
subst 7913 7535 7562 7689 7915
subst 7863 7906 7864 7911 7916
subst 7863 7864 7859 7905 7917
subst 7862 7860 7859 7918 7915
+ 7857 16
+ 128 249
+ 7921 6967
= 7922 0
+ 0 7562
+ 113 7924
+ 8 7564
+ 128 7926
= 7927 0
+ 113 7562
+ 0 7929
+ 128 7564
+ 8 7931
= 7932 11
+ 128 28
+ 20 129
= 7934 7935
spec 7109 8 7110
spec 7936 250 7937
refl 7930
law 7939
subst 7933 7929 7858 7938 7940
+ 128 11
+ 8 129
= 7942 7943
spec 7109 0 7110
spec 7944 7562 7945
subst 7928 7930 7859 7941 7946
+ 250 16
+ 113 7948
+ 249 6967
+ 128 7950
= 7951 129
= 7950 0
+ 0 7535
+ 8 1024
= 7955 11
refl 7954
law 7957
subst 7956 7535 7562 7689 7958
spec 6873 8 7889
subst 7953 7954 7924 7959 7960
refl 7949
law 7962
subst 7952 7948 7924 7961 7963
+ 7921 0
+ 128 3286
= 7965 7966
+ 7535 0
= 7968 7106
all 7969
spec 26 113 314
spec 7970 250 7971
spec 7967 16 7972
subst 7923 7949 7925 7964 7973
subst 7923 7925 7859 7947 7974
+ 7857 11
+ 7921 21
= 7977 7965
refl 7976
law 7979
subst 7978 11 16 7339 7980
+ 0 21
= 7853 7982
refl 7850
law 7984
subst 7983 7838 7857 7880 7985
subst 7856 7976 7920 7981 7986
subst 7856 7920 7859 7975 7987
subst 7856 7859 7860 7919 7988
subst 7855 114 20 7553 7989
subst 7854 7535 128 7543 7990
mp 7851 7852 7991
intro 7992
mp 7849 314 7993
intro 7994
gen 7995
mp 117 314 7996
intro 7997
dne 7998
mp 7843 314 7999
intro 8000
gen 8001
mp 132 314 8002
intro 8003
dne 8004
intro 8005
intro 8006
gen 8007
gen 8008
gen 8009
gen 8010
mp 146 7837 8011
intro 8012
= 129 20
imp 8014 95
all 8015
imp 8016 95
= 3269 113
imp 8018 95
all 8019
imp 8020 95
= 7942 20
spec 8019 11 314
+ 250 21
= 8024 0
= 8024 16
= 0 128
+ 250 20
= 0 8028
refl 7094
law 8030
subst 8029 7094 113 314 8031
refl 113
law 8033
subst 8027 113 7094 8032 8034
+ 0 7565
+ 7094 0
+ 8028 8
= 0 8038
= 8038 0
+ 7565 0
+ 20 250
+ 8042 8
= 8043 0
+ 8 6674
spec 35 128 7869
+ 20 7535
= 8047 28
spec 6776 0 6777
refl 7943
law 8050
subst 8048 129 6674 8049 8051
+ 8042 0
+ 20 3269
= 8053 8054
spec 7900 128 7901
spec 8055 0 8056
subst 8044 7943 8045 8052 8057
subst 8044 8045 8036 8046 8058
= 8038 16
spec 6776 8 6777
refl 8037
law 8062
subst 8060 7094 7565 8061 8063
subst 8040 8041 8036 8059 8064
subst 8039 8037 8036 8065 8063
+ 128 16
+ 250 6967
= 8068 0
+ 8 8028
= 8070 11
refl 7912
law 8072
subst 8071 7094 7565 8061 8073
spec 6874 0 6875
spec 7108 8 8075
subst 8069 7912 8036 8074 8076
= 8024 3269
refl 7942
law 8079
subst 8078 11 16 7339 8080
subst 8025 8067 8036 8077 8081
subst 8025 8036 8037 8066 8082
subst 8026 7094 113 8035 8083
subst 8025 114 20 7553 8084
mp 8022 8023 8085
intro 8086
mp 8021 314 8087
intro 8088
gen 8089
mp 117 314 8090
intro 8091
dne 8092
mp 8017 314 8093
intro 8094
gen 8095
mp 117 314 8096
intro 8097
dne 8098
intro 8099
intro 8100
gen 8101
gen 8102
gen 8103
mp 127 8013 8104
intro 8105
= 1470 0
spec 107 1 314
= 1984 0
subst 8109 8 0 314 1472
mp 8107 8108 8110
intro 8111
intro 8112
gen 8113
gen 8114
mp 112 8106 8115
intro 8116
spec 101 0 314
mp 6 8118 6931
intro 8119
gen 8120
mp 104 8117 8121
intro 8122
spec 96 1 314
mp 3 8124 1528
intro 8125
gen 8126
mp 99 8123 8127
intro 8128
* 75 177
* 8 177
* 20 8131
= 8130 8132
imp 90 8133
all 8134
* 65 1
* 8 51
= 8136 8137
ind 90
* 75 1
= 8140 0
* 8 1
* 20 1
= 8143 76
= 0 8142
mul0 0
law 8146
refl 51
law 8148
subst 8145 51 1 8147 8149
refl 8142
law 8151
subst 8144 1 51 8150 8152
= 0 8143
mul0 8
law 8155
subst 8154 8142 1 8156 8152
subst 3148 8142 8137 8153 8157
mul0 65
law 8159
subst 8141 1 8137 8158 8160
mp 8138 8139 8161
* 275 9
= 8163 0
+ 88 75
* 275 8
+ 8166 275
= 8167 0
+ 89 75
* 113 75
+ 8170 275
= 8171 0
+ 65 8
* 20 8173
+ 75 20
* 113 8175
= 8176 4746
* 20 9
= 0 8178
mulS 8 0
law 8180
refl 8131
law 8182
subst 8179 8131 8173 8181 8183
refl 8174
law 8185
subst 8177 8173 8131 8184 8186
= 0 8176
+ 75 0
* 113 8189
+ 8170 4746
= 8190 8191
* 128 11
+ 4894 287
= 8193 8194
all 8195
spec 80 20 314
spec 8196 65 8197
spec 8192 8 8198
subst 8188 8174 8169 8199 8186
subst 8172 8174 8132 8187 8200
+ 0 275
= 8167 8202
refl 8165
law 8204
subst 8203 88 89 314 8205
subst 8168 8169 8132 8201 8206
mulS 75 0
law 8208
subst 8164 8165 8132 8207 8209
intro 8210
gen 8211
mp 8135 8162 8212
gen 8213
gen 8214
mp 93 8129 8215
intro 8216
* 231 8
= 8218 0
* 0 21
* 8 231
= 8221 0
+ 6182 70
+ 7526 6697
= 8224 0
+ 76 70
+ 149 6697
= 8227 6517
spec 72 0 314
spec 71 8 8229
refl 8226
law 8231
subst 8228 70 65 8230 8232
+ 0 6697
= 8224 8234
spec 71 20 8229
refl 8223
law 8237
subst 8235 6182 76 8236 8238
subst 8225 8226 83 8233 8239
* 8 114
+ 7526 65
= 8241 8242
spec 80 0 314
spec 79 20 8244
spec 8243 8 8245
subst 8222 8223 83 8240 8246
* 231 0
* 0 231
= 8248 8249
spec 72 21 314
spec 8250 0 8251
subst 8219 8220 83 8247 8252
gen 8253
gen 8254
gen 8255
mp 87 8217 8256
intro 8257
* 20 7309
* 20 177
+ 75 8260
= 8259 8261
imp 78 8262
all 8263
* 8 2
+ 65 8142
= 8265 8266
ind 78
* 20 1470
= 8269 0
= 75 0
+ 65 1
+ 75 1
= 8273 8189
refl 8272
law 8275
subst 8274 1 8142 8157 8276
= 0 8273
add0 65
law 8279
subst 8278 8272 65 8280 8276
subst 8271 8272 8266 8277 8281
= 8269 76
refl 8265
law 8284
subst 8283 2 0 1528 8285
subst 8270 65 8266 8282 8286
mp 8267 8268 8287
* 113 7322
= 8289 0
* 20 12
s 21
* 113 8292
= 8293 0
+ 74 20
* 113 21
+ 8296 113
= 8297 0
+ 77 20
+ 275 149
+ 8300 113
= 8301 0
+ 76 20
+ 75 8303
+ 149 113
+ 275 8305
+ 275 0
= 8306 8307
* 113 9
= 0 8309
mulS 20 0
law 8311
refl 8260
law 8313
subst 8310 8260 8303 8312 8314
refl 8304
law 8316
subst 8308 8303 8260 8315 8317
+ 8300 0
+ 275 6517
= 8319 8320
+ 6695 8
+ 8322 0
+ 6695 11
= 8323 8324
all 8325
spec 26 75 314
spec 8326 76 8327
spec 8321 20 8328
subst 8302 8304 8261 8318 8329
= 8297 6973
refl 8295
law 8332
subst 8331 74 77 314 8333
subst 8298 8299 8261 8330 8334
mulS 20 11
law 8336
subst 8294 8295 8261 8335 8337
= 8289 4746
addS 8 0
law 8340
refl 8259
law 8342
subst 8339 7309 12 8341 8343
subst 8290 8291 8261 8338 8344
intro 8345
gen 8346
mp 8264 8288 8347
gen 8348
gen 8349
mp 81 8258 8350
intro 8351
* 177 8
= 8131 8353
imp 71 8354
all 8355
= 51 54
ind 71
= 8142 0
= 0 484
refl 54
law 8361
subst 8360 54 1 1085 8362
subst 8359 1 54 8363 8147
mp 8357 8358 8364
= 8178 0
= 8175 0
+ 70 8
* 9 20
= 0 8369
spec 68 0 314
spec 67 8 8371
refl 8353
law 8373
subst 8370 8353 8368 8372 8374
= 8175 45
refl 8173
law 8377
subst 8376 65 70 314 8378
subst 8367 8368 8353 8375 8379
subst 8366 8173 8353 8380 8181
intro 8381
gen 8382
mp 8356 8365 8383
gen 8384
mp 73 8352 8385
intro 8386
* 9 177
+ 8131 177
= 8388 8389
imp 67 8390
all 8391
* 177 1
+ 51 1
= 8393 8394
ind 67
* 9 1
= 8397 0
+ 8142 1
= 0 8399
add0 51
law 8401
refl 8394
law 8403
subst 8400 8394 51 8402 8404
subst 3148 51 8394 8405 8150
mul0 177
law 8407
subst 8398 1 8394 8406 8408
mp 8395 8396 8409
* 160 9
= 8411 0
+ 64 9
* 160 8
+ 8414 160
= 8415 0
+ 66 9
+ 75 8
+ 8418 160
= 8419 0
+ 66 8
s 8421
+ 8418 20
s 8423
= 8424 0
+ 8173 0
s 8426
+ 8175 8
s 8428
= 8429 0
+ 8173 177
+ 8175 9
= 8432 7311
refl 8431
law 8434
subst 8433 8173 8131 8184 8435
= 0 8432
addS 8173 0
law 8438
subst 8437 8431 8427 8439 8435
subst 8430 8431 8389 8436 8440
= 8424 177
+ 8418 0
+ 8189 8
= 8443 8444
+ 275 8
+ 8446 0
+ 8307 8
= 8447 8448
all 8449
spec 32 65 314
spec 8450 0 8451
spec 8445 8 8452
refl 8422
law 8454
subst 8442 8421 8426 8453 8455
subst 8425 8427 8389 8441 8456
addS 66 8
law 8458
subst 8420 8422 8389 8457 8459
= 8415 7315
refl 8413
law 8462
subst 8461 64 66 314 8463
subst 8416 8417 8389 8460 8464
mulS 9 0
law 8466
subst 8412 8413 8389 8465 8467
intro 8468
gen 8469
mp 8392 8410 8470
gen 8471
mp 69 8387 8472
intro 8473
* 57 177
= 8475 177
imp 62 8476
all 8477
ind 62
mul0 57
law 8480
mp 5738 8479 8481
* 57 9
= 8483 0
+ 781 57
= 8485 0
s 744
+ 781 1
s 8488
= 8489 0
s 61
s 781
= 8492 177
refl 8491
law 8494
subst 8493 61 0 314 8495
= 8489 177
add0 61
law 8498
refl 8487
law 8500
subst 8497 744 61 8499 8501
subst 8490 8491 177 8496 8502
addS 61 1
law 8504
subst 8486 8487 177 8503 8505
mulS 57 0
law 8507
subst 8484 2360 177 8506 8508
intro 8509
gen 8510
mp 8478 8482 8511
mp 63 8474 8512
intro 8513
* 8 57
= 8515 0
+ 51 0
+ 8142 8
= 8518 0
= 8518 16
refl 8517
law 8521
subst 8520 51 1 8147 8522
subst 8519 5 0 6931 8523
mulS 0 1
law 8525
subst 8516 8517 0 8524 8526
gen 8527
mp 60 8514 8528
intro 8529
* 1 177
= 8531 1
imp 55 8532
all 8533
ind 55
mul0 1
law 8536
mp 6028 8535 8537
* 1 9
= 8539 0
+ 484 1
= 8541 0
add0 54
law 8543
subst 8542 54 1 314 8544
mulS 1 0
law 8546
subst 8540 984 1 8545 8547
intro 8548
gen 8549
mp 8534 8538 8550
mp 56 8530 8551
intro 8552
gen 8147
mp 53 8553 8554
intro 8555
= 114 28
= 113 20
imp 8557 8558
= 129 11
= 128 8
imp 8560 8561
all 8562
spec 43 20 314
spec 8563 8 8564
spec 8559 0 8565
= 136 0
= 7422 0
spec 17 8 6945
subst 8568 16 11 8569 314
subst 8567 45 11 8570 7465
mp 39 8566 8571
intro 8572
gen 8573
gen 8574
gen 8575
mp 50 8556 8576
intro 8577
+ 20 177
= 8579 7309
imp 8580 40
imp 41 8581
all 8582
= 1470 2
imp 8584 105
ind 41
subst 8109 2 0 1528 314
subst 230 1470 0 8587 7329
intro 8588
mp 8585 8586 8589
= 7417 12
inj 28 11
law 8592
+ 113 9
= 8594 0
subst 8595 7309 12 8341 314
= 0 8594
addS 20 0
law 8598
refl 8579
law 8600
subst 8597 8579 7417 8599 8601
subst 7420 8579 12 8596 8602
mp 8591 8593 8603
mp 39 314 8604
intro 8605
intro 8606
gen 8607
mp 8583 8590 8608
gen 8609
gen 8610
mp 44 8578 8611
intro 8612
+ 113 21
= 8614 0
+ 231 8
= 8616 0
+ 6967 0
+ 6968 0
+ 20 114
= 8619 8620
spec 7900 20 7901
spec 8621 0 8622
= 8616 16
spec 7433 8 7434
refl 22
law 8626
subst 8624 21 6967 8625 8627
subst 8617 8618 34 8623 8628
= 0 8616
+ 231 0
+ 113 28
= 8631 8632
= 8037 7942
all 8634
spec 26 20 314
spec 8635 8 8636
spec 8633 0 8637
subst 8630 22 23 8638 8627
subst 8615 22 34 8629 8639
gen 8640
gen 8641
gen 8642
mp 38 8613 8643
intro 8644
+ 20 16
+ 136 20
= 0 8647
spec 8635 0 8636
spec 7899 8 8649
refl 29
law 8651
subst 8648 29 8646 8650 8652
= 8614 114
refl 23
law 8655
subst 8654 11 16 7339 8656
subst 8615 8646 29 8653 8657
subst 8617 23 29 8658 8638
gen 8659
gen 8660
gen 8661
mp 33 8645 8662
intro 8663
+ 21 177
+ 20 7309
= 8665 8666
imp 24 8667
all 8668
+ 11 1
+ 8 2
= 8670 8671
ind 24
+ 21 1
= 8674 0
= 21 28
= 0 1470
refl 2
law 8678
subst 8677 2 0 1528 8679
refl 11
law 8681
subst 8676 0 2 8680 8682
add0 11
law 8684
subst 8675 11 8671 8683 8685
mp 8672 8673 8686
+ 231 9
= 8688 0
s 22
s 8616
= 8691 0
s 23
s 8614
= 8694 0
+ 20 12
+ 113 8292
= 8697 114
= 0 7322
subst 8699 7309 12 8341 7386
refl 8696
law 8701
subst 8698 12 7309 8700 8702
= 0 8697
addS 20 11
law 8705
subst 8704 8696 8693 8706 8702
subst 8695 8696 8666 8703 8707
= 8691 177
refl 8690
law 8710
subst 8709 22 23 314 8711
subst 8692 8693 8666 8708 8712
addS 21 0
law 8714
subst 8689 8690 8666 8713 8715
intro 8716
gen 8717
mp 8669 8687 8718
gen 8719
gen 8720
mp 27 8664 8721
intro 8722
+ 177 8
= 7309 8724
imp 17 8725
all 8726
= 2 5
ind 17
subst 8107 0 5 7022 1528
mp 8728 8729 8730
= 8292 0
s 16
+ 9 20
= 0 8734
spec 14 0 314
spec 13 8 8736
refl 8724
law 8738
subst 8735 8724 8733 8737 8739
= 8292 177
refl 12
law 8742
subst 8741 11 16 314 8743
subst 8732 8733 8724 8740 8744
subst 7323 12 8724 8745 8341
intro 8746
gen 8747
mp 8727 8731 8748
gen 8749
mp 19 8723 8750
intro 8751
+ 9 177
s 7309
= 8753 8754
imp 13 8755
all 8756
+ 177 1
= 8758 6950
ind 13
+ 9 1
= 8761 0
subst 7276 0 2 8680 7298
add0 177
law 8764
subst 8762 177 6950 8763 8765
mp 8759 8760 8766
+ 160 9
= 8768 0
s 10
s 7324
= 8771 0
s 12
s 8292
= 8774 177
refl 8773
law 8776
subst 8775 12 7309 8700 8777
= 8771 177
refl 8770
law 8780
subst 8779 10 12 314 8781
subst 8772 8773 8754 8778 8782
addS 9 0
law 8784
subst 8769 8770 8754 8783 8785
intro 8786
gen 8787
mp 8757 8767 8788
gen 8789
mp 15 8752 8790
intro 8791
+ 1 177
= 8793 177
imp 6 8794
all 8795
ind 6
mp 934 8797 1478
+ 1 9
= 8799 0
s 5
= 3472 177
refl 8801
law 8803
subst 8802 5 0 314 8804
addS 1 0
law 8806
subst 8800 8801 177 8805 8807
intro 8808
gen 8809
mp 8796 8798 8810
mp 7 8792 8811
intro 8812
gen 1528
mp 4 8813 8814"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n2 = n1)))))) :=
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
