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
  peanis_table% "v n3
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
v n2
* 1 14
+ 20 4
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 1
v n6
+ 31 4
= 30 32
imp 33 6
all 34
imp 35 6
s 12
+ 37 1
* 29 0
s 39
= 38 40
imp 41 6
all 42
imp 43 6
v n4
* 1 40
+ 46 12
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
* 12 10
s 55
+ 56 1
s 29
* 58 0
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 1 60
+ 65 55
= 45 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 54 73
imp 36 74
all 75
all 76
s 0
+ 78 1
+ 45 4
s 80
* 81 12
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 1 83
+ 88 0
= 19 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 77 97
imp 98 6
imp 99 6
imp 28 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
* 10 0
+ 109 45
s 110
+ 111 1
= 112 12
imp 113 6
all 114
imp 115 6
imp 108 116
all 117
= 30 31
imp 119 6
all 120
imp 121 6
imp 122 74
all 123
all 124
s 45
* 126 12
s 127
= 79 128
imp 129 6
all 130
imp 131 6
* 1 128
+ 133 0
= 19 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 132 139
imp 140 6
imp 141 6
imp 125 142
imp 143 6
imp 144 6
imp 28 145
imp 146 6
imp 147 6
all 148
imp 149 6
imp 150 6
all 151
imp 152 6
= 79 12
imp 154 6
all 155
imp 156 6
imp 153 157
all 158
imp 118 159
imp 159 118
imp 161 6
imp 160 162
imp 163 6
imp 9 164
all 165
all 166
all 167"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
s 148
+ 894 1
= 895 69
imp 896 89
all 897
imp 898 89
= 722 17
imp 900 89
all 901
imp 902 89
imp 899 903
all 904
all 905
all 906
* 5 569
s 908
+ 909 1
= 910 258
imp 911 89
all 912
imp 913 89
+ 263 908
= 127 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 914 920
imp 921 89
imp 251 922
imp 236 923
all 924
all 925
= 722 219
imp 927 89
all 928
imp 929 89
+ 224 112
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 938 89
imp 926 939
imp 940 89
imp 941 89
imp 232 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
= 1 51
imp 950 951
all 952
all 953
= 722 859
imp 955 89
all 956
imp 957 89
+ 864 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 958 964
imp 965 89
imp 966 89
imp 853 967
imp 968 89
imp 969 89
imp 232 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 169 576
imp 979 89
all 980
imp 981 89
* 5 747
s 983
+ 984 1
= 985 258
imp 986 89
all 987
imp 988 89
+ 263 983
= 127 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 251 997
imp 982 998
all 999
all 1000
* 620 5
s 1002
= 722 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 112
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1016 89
imp 1001 1017
imp 1018 89
imp 1019 89
imp 232 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
* 1 112
= 5 1029
imp 1030 89
imp 1028 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 978 1036
all 1037
all 1038
all 1039
= 619 1003
imp 1041 89
all 1042
imp 1043 89
+ 1008 127
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 1001 1053
imp 1054 89
imp 1055 89
imp 232 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1028 104
imp 1064 1065
all 1066
all 1067
all 1068
all 1069
s 576
= 169 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 998
all 1076
all 1077
s 620
* 1079 5
s 1080
= 722 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 112
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1094 89
imp 1078 1095
imp 1096 89
imp 1097 89
imp 232 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
* 5 112
= 1 1107
imp 1106 1108
imp 1064 1109
all 1110
all 1111
all 1112
all 1113
* 5 216
s 1115
+ 1116 1
= 1117 258
imp 1118 89
all 1119
imp 1120 89
+ 263 1115
= 127 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
imp 251 1129
imp 740 1130
all 1131
all 1132
imp 1133 834
imp 1134 89
imp 1135 89
imp 232 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
= 722 5
imp 1145 89
all 1146
imp 1147 89
imp 1144 1148
all 1149
+ 569 51
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 1130
all 1156
all 1157
+ 127 51
s 1159
* 1160 5
s 1161
= 722 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 112
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1158 1176
imp 1177 89
imp 1178 89
imp 232 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
* 216 112
+ 1188 127
s 1189
+ 1190 1
= 1191 5
imp 1192 89
all 1193
imp 1194 89
imp 1187 1195
all 1196
imp 1150 1197
imp 1197 1150
hyp
+ 576 51
= 169 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 1130
all 1206
all 1207
+ 252 51
s 1209
* 1210 5
s 1211
= 722 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 112
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 89
imp 1208 1226
imp 1227 89
imp 1228 89
imp 232 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1144 89
all 1240
imp 1241 89
+ 5 51
spec 892 216 1200
spec 1242 1243 1244
= 619 17
imp 1246 89
all 1247
imp 1248 89
* 127 216
s 1250
+ 1251 1
* 17 216
= 1252 1253
imp 1254 89
all 1255
imp 1256 89
* 252 5
s 1258
+ 1259 1
= 1260 148
imp 1261 89
all 1262
imp 1263 89
+ 620 1
= 1265 112
imp 1266 89
all 1267
imp 1268 89
imp 1264 1269
* 569 5
s 1271
+ 1272 1
= 1273 69
imp 1274 89
all 1275
imp 1276 89
+ 846 1
= 1278 17
imp 1279 89
all 1280
imp 1281 89
imp 1277 1282
all 1283
spec 906 112 1200
spec 1284 5 1285
spec 1270 216 1286
* 216 127
s 1288
+ 1289 1
= 1290 1253
imp 1291 89
all 1292
imp 1293 89
= 1252 1289
imp 1295 89
all 1296
imp 1297 89
* 252 216
s 1299
+ 1300 1
* 216 252
s 1302
= 1301 1303
imp 1304 89
all 1305
imp 1306 89
+ 1303 1
= 1308 5
imp 1309 89
all 1310
imp 1311 89
= 1301 5
imp 1313 89
all 1314
imp 1315 89
imp 1312 1316
imp 1307 1317
* 569 216
s 1319
+ 1320 1
= 1321 17
imp 1322 89
all 1323
imp 1324 89
= 1321 5
imp 1326 89
all 1327
imp 1328 89
imp 108 1329
imp 1325 1330
all 1331
s 1188
* 112 216
s 1334
spec 125 1335 1200
spec 1332 1333 1336
spec 1318 1115 1337
= 1335 1333
= 1251 1
imp 1340 1316
spec 110 1335 1200
spec 1341 1333 1342
+ 112 112
+ 51 1344
= 1 1289
= 1289 1
+ 1344 51
+ 127 127
+ 1349 51
= 1350 1
+ 51 112
+ 112 1352
+ 127 289
+ 51 128
= 1354 1355
+ 252 8
+ 252 1
+ 5 1358
= 1357 1359
all 1360
spec 34 112 1200
spec 1361 51 1362
spec 1356 112 1363
+ 112 51
+ 112 1365
+ 127 1159
= 1367 128
+ 1 127
= 128 1369
spec 15 112 1200
spec 1370 51 1371
refl 1366
law 1373
subst 1368 1365 1352 1372 1374
+ 1349 1
+ 127 128
= 1376 1377
+ 532 1
= 1379 1357
all 1380
spec 23 112 1200
spec 1381 112 1382
spec 1378 51 1383
subst 1351 1366 1353 1375 1384
subst 1351 1353 1345 1364 1385
s 1344
= 1 1350
+ 1344 0
s 1389
+ 1349 0
s 1391
= 1392 193
add0 1344
law 1394
refl 1390
law 1396
subst 1393 1389 1344 1395 1397
addS 1344 0
law 1399
subst 1351 1390 1387 1398 1400
refl 1348
law 1402
subst 1388 1348 1387 1401 1403
= 1289 193
= 1288 1
+ 51 51
* 1407 112
* 1407 127
= 1409 1
* 51 112
+ 1411 1411
* 51 127
+ 1413 1413
= 1414 1
+ 112 1411
+ 127 1413
= 1417 128
spec 56 112 1200
refl 1416
law 1420
subst 1418 1411 112 1419 1421
+ 1 1413
= 1414 1423
refl 1412
law 1425
subst 1424 1411 112 1419 1426
subst 1415 1416 1344 1422 1427
* 1407 1
+ 55 55
= 1429 1430
+ 51 5
* 1432 1
+ 55 59
= 1433 1434
all 1435
spec 80 51 1200
spec 1436 51 1437
spec 1431 112 1438
subst 1410 1412 1344 1428 1439
* 1 127
= 1288 1441
= 1 1407
= 1407 1
+ 51 0
s 1445
= 1446 193
add0 51
law 1448
refl 1446
law 1450
subst 1447 1445 51 1449 1451
addS 51 0
law 1453
subst 1444 1446 216 1452 1454
refl 1407
law 1456
subst 1443 1407 216 1455 1457
refl 1188
law 1459
subst 1442 216 1407 1458 1460
subst 1406 1408 1344 1440 1461
refl 1333
law 1463
subst 1405 1188 1344 1462 1464
subst 1347 1387 1348 1404 1465
subst 1347 1348 1345 1386 1466
subst 1346 1333 1345 1467 1464
= 1251 193
= 1250 1
* 112 1407
* 127 1407
= 1472 1
* 112 51
+ 1474 1474
* 127 51
+ 1476 1476
= 1477 1
+ 112 1474
+ 127 1476
= 1480 128
spec 53 112 1200
refl 1479
law 1483
subst 1481 1474 112 1482 1484
+ 1 1476
= 1477 1486
refl 1475
law 1488
subst 1487 1474 112 1482 1489
subst 1478 1479 1344 1485 1490
* 127 289
* 127 1
+ 1476 1493
= 1492 1494
* 252 8
* 252 1
+ 1258 1497
= 1496 1498
all 1499
spec 74 112 1200
spec 1500 51 1501
spec 1495 51 1502
subst 1473 1475 1344 1491 1503
= 1250 1493
refl 1334
law 1506
subst 1505 216 1407 1458 1507
subst 1470 1471 1344 1504 1508
refl 1335
law 1510
subst 1469 1334 1344 1509 1511
subst 1340 1387 1348 1404 1512
subst 1340 1348 1345 1386 1513
subst 1340 1345 1333 1468 1514
mp 1339 1343 1515
mp 1298 1338 1516
= 8 1253
imp 1518 89
all 1519
imp 1520 89
= 1290 5
imp 1522 89
all 1523
imp 1524 89
= 1308 17
imp 1526 89
all 1527
imp 1528 89
imp 108 1312
imp 1529 1530
* 216 569
s 1532
+ 1533 1
= 1534 17
imp 1535 89
all 1536
imp 1537 89
= 1534 5
imp 1539 89
all 1540
imp 1541 89
imp 108 1542
imp 1538 1543
all 1544
spec 125 1333 1200
spec 1545 1 1546
spec 1531 1115 1547
+ 1288 252
s 1549
+ 1550 1
= 1551 5
imp 1552 89
all 1553
imp 1554 89
= 1290 1550
imp 1556 89
all 1557
imp 1558 89
+ 1302 569
s 1560
= 1308 1561
imp 1562 89
all 1563
imp 1564 89
+ 1561 1
= 1566 5
imp 1567 89
all 1568
imp 1569 89
imp 1570 1312
imp 1565 1571
spec 1545 1190 1546
spec 1572 1 1573
+ 1288 1
= 1575 1549
imp 1576 89
all 1577
imp 1578 89
+ 1302 1
= 1580 5
imp 1581 89
all 1582
imp 1583 89
= 1308 6
imp 1585 89
all 1586
imp 1587 89
imp 1584 1588
spec 175 1188 1200
spec 1589 1189 1590
+ 1288 0
+ 1592 1
= 1593 1549
imp 1594 89
all 1595
imp 1596 89
= 1575 1592
imp 1598 89
all 1599
imp 1600 89
+ 1302 0
= 1580 1602
imp 1603 89
all 1604
imp 1605 89
+ 1602 1
= 1607 5
imp 1608 89
all 1609
imp 1610 89
imp 1611 1584
imp 1606 1612
+ 1532 1
= 1614 17
imp 1615 89
all 1616
imp 1617 89
= 1614 5
imp 1619 89
all 1620
imp 1621 89
imp 108 1622
imp 1618 1623
all 1624
+ 1188 0
spec 125 1188 1200
spec 1625 1626 1627
spec 1613 1189 1628
= 1188 1626
imp 1406 1584
spec 110 1188 1200
spec 1631 1626 1632
= 1 1592
= 1592 1
+ 1 0
= 1592 1636
refl 1626
law 1638
subst 1637 1188 1344 1462 1639
subst 1635 1389 1344 1395 1640
subst 1634 1626 1344 1641 1639
subst 1406 1344 1626 1642 1462
mp 1630 1633 1643
mp 1601 1629 1644
+ 1549 1
= 1646 1549
imp 1647 89
all 1648
imp 1649 89
= 1607 1560
imp 1651 89
all 1652
imp 1653 89
+ 1560 1
= 1655 5
imp 1656 89
all 1657
imp 1658 89
imp 1659 1611
imp 1654 1660
+ 1532 0
+ 1662 1
= 1663 17
imp 1664 89
all 1665
imp 1666 89
= 1663 5
imp 1668 89
all 1669
imp 1670 89
imp 108 1671
imp 1667 1672
all 1673
spec 125 1626 1200
spec 1674 1189 1675
spec 1661 1189 1676
= 2 252
imp 1678 89
all 1679
imp 1680 89
= 1575 1288
imp 1682 89
all 1683
imp 1684 89
= 1580 1302
imp 1686 89
all 1687
imp 1688 89
+ 1302 5
= 1607 1690
imp 1691 89
all 1692
imp 1693 89
imp 97 1694
imp 1689 1695
= 1614 1532
imp 1697 89
all 1698
imp 1699 89
+ 1532 17
+ 1701 1
+ 1532 5
= 1702 1703
imp 1704 89
all 1705
imp 1706 89
imp 108 1707
imp 1700 1708
all 1709
* 216 576
+ 1711 1
= 1712 112
imp 1713 89
all 1714
imp 1715 89
+ 1711 17
+ 1717 1
= 1718 135
imp 1719 89
all 1720
imp 1721 89
imp 108 1722
imp 1716 1723
all 1724
all 1725
spec 144 1188 1200
spec 1726 1188 1727
spec 1710 0 1728
spec 1696 127 1729
spec 92 1188 1200
mp 1685 1730 1731
spec 97 127 1200
mp 1681 1732 1733
mp 1597 1677 1734
= 1189 1189
= 1549 1
imp 1737 1659
spec 110 1189 1200
spec 1738 1189 1739
refl 1189
law 1741
mp 1736 1740 1742
mp 1650 1735 1743
mp 1597 1645 1744
mp 1579 1591 1745
mp 1559 1574 1746
+ 747 51
= 169 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 1130
all 1753
all 1754
s 1151
* 1756 5
s 1757
= 722 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 112
= 17 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 89
imp 1755 1772
imp 1773 89
imp 1774 89
imp 232 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 1570
spec 1784 1 1200
mp 1237 1785 1200
mp 1555 1747 1786
mp 1525 1548 1787
= 1 1115
spec 110 1 1200
spec 109 1115 1790
imp 1075 1130
all 1792
all 1793
imp 1794 1095
imp 1795 89
imp 1796 89
imp 232 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 982 1130
all 1806
all 1807
imp 1808 1053
imp 1809 89
imp 1810 89
imp 232 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
= 169 747
imp 1820 89
all 1821
imp 1822 89
imp 1823 1130
all 1824
all 1825
* 846 5
s 1827
= 1265 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 252
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
imp 1841 89
imp 1826 1842
imp 1843 89
imp 1844 89
imp 232 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
s 747
= 169 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 1130
all 1859
all 1860
s 846
* 1862 5
s 1863
= 722 1864
imp 1865 89
all 1866
imp 1867 89
* 1 1864
+ 1869 112
= 17 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
imp 1877 89
imp 1861 1878
imp 1879 89
imp 1880 89
imp 232 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
= 1 1253
imp 1889 1890
imp 1853 1891
= 169 780
imp 1893 89
all 1894
imp 1895 89
imp 1896 1130
all 1897
all 1898
* 1071 5
s 1900
= 619 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 127
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 89
imp 1899 1915
imp 1916 89
imp 1917 89
imp 232 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
s 780
= 169 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 1130
all 1932
all 1933
s 1071
* 1935 5
s 1936
= 722 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 112
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1934 1951
imp 1952 89
imp 1953 89
imp 232 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 1789
imp 1926 1963
all 1964
imp 1805 1789
imp 1819 1966
all 1967
all 1968
spec 1113 216 1200
spec 1969 17 1970
spec 1965 5 1971
spec 1892 1 1972
mp 1819 1973 1200
imp 568 1130
all 1975
all 1976
* 356 5
s 1978
= 619 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 127
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
imp 1992 89
imp 1977 1993
imp 1994 89
imp 1995 89
imp 232 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
+ 17 51
= 1365 1
+ 51 17
= 1 356
= 356 1
+ 1 112
= 113 2010
spec 15 17 1200
spec 2011 51 2012
= 1 1365
+ 17 0
s 2015
+ 112 0
s 2017
= 2018 193
add0 17
law 2020
refl 2016
law 2022
subst 2019 2015 17 2021 2023
addS 17 0
law 2025
subst 2006 2016 168 2024 2026
refl 2005
law 2028
subst 2014 2005 168 2027 2029
subst 2009 2005 2007 2013 2030
refl 168
law 2032
subst 2008 168 2007 2031 2033
subst 2006 2007 168 2034 2013
subst 2004 2005 168 2035 1200
mp 1805 1974 2036
mp 1789 1791 2037
mp 1521 1788 2038
mp 1294 1517 2039
mp 1257 1287 2040
mp 1249 1200 2041
intro 2042
gen 2043
mp 1239 1245 2044
intro 2045
dne 2046
intro 2047
gen 2048
intro 2049
mp 1199 1200 2050
imp 1808 1017
imp 2052 89
imp 2053 89
imp 232 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
spec 1242 5 1244
= 1551 17
imp 2066 89
all 2067
imp 2068 89
* 216 618
+ 2070 1
= 2071 17
imp 2072 89
all 2073
imp 2074 89
= 1551 2070
imp 2076 89
all 2077
imp 2078 89
* 216 620
= 1566 2080
imp 2081 89
all 2082
imp 2083 89
+ 2080 1
= 2085 5
imp 2086 89
all 2087
imp 2088 89
imp 2089 1570
imp 2084 2090
+ 1532 576
s 2092
+ 2093 1
= 2094 17
imp 2095 89
all 2096
imp 2097 89
= 2094 5
imp 2099 89
all 2100
imp 2101 89
imp 108 2102
imp 2098 2103
all 2104
* 216 356
spec 125 1190 1200
spec 2105 2106 2107
spec 2091 5 2108
+ 1288 620
+ 2110 1
= 2111 2070
imp 2112 89
all 2113
imp 2114 89
= 1551 2110
imp 2116 89
all 2117
imp 2118 89
+ 1302 846
= 1566 2120
imp 2121 89
all 2122
imp 2123 89
+ 2120 1
= 2125 5
imp 2126 89
all 2127
imp 2128 89
imp 2129 1570
imp 2124 2130
+ 1188 618
spec 2105 2132 2107
spec 2131 2106 2133
= 1190 2132
= 1550 1
imp 2136 1570
spec 110 1190 1200
spec 2137 2132 2138
+ 112 127
+ 112 2140
+ 51 2141
= 1 2110
= 2110 1
+ 51 127
+ 1344 2145
+ 51 252
+ 1349 2147
= 2148 1
+ 51 2140
+ 112 2150
spec 1356 2140 1363
+ 112 2145
+ 112 2153
+ 127 2147
+ 127 2155
= 2156 128
spec 1356 127 1363
refl 2154
law 2159
subst 2157 2153 2150 2158 2160
spec 1378 2145 1383
subst 2149 2154 2151 2161 2162
subst 2149 2151 2142 2152 2163
+ 1344 618
+ 1349 620
= 2166 1376
= 620 1
+ 1 252
= 1358 2169
spec 15 127 1200
spec 2170 51 2171
= 1 1209
= 1209 1
+ 127 0
s 2175
+ 252 0
s 2177
= 2178 193
add0 127
law 2180
refl 2176
law 2182
subst 2179 2175 127 2181 2183
addS 127 0
law 2185
subst 2174 2176 618 2184 2186
refl 1159
law 2188
subst 2173 1159 618 2187 2189
subst 2168 1159 2145 2172 2190
refl 2165
law 2192
subst 2167 618 2145 2191 2193
+ 1 620
= 2110 2195
refl 2132
law 2197
subst 2196 1188 1344 1462 2198
subst 2144 2165 2146 2194 2199
subst 2144 2146 2142 2164 2200
subst 2143 2132 2142 2201 2198
+ 2141 51
+ 127 252
+ 127 2204
+ 2205 51
= 2206 1
+ 2140 51
+ 112 2208
+ 2204 51
+ 127 2210
= 2211 128
= 2210 1
+ 112 1159
+ 127 1209
= 2215 128
refl 2214
law 2217
subst 2216 1159 2145 2172 2218
+ 2204 1
+ 127 1358
= 2220 2221
spec 1381 127 1382
spec 2222 51 2223
subst 2213 2214 2153 2219 2224
subst 2213 2153 2150 2158 2225
refl 2209
law 2227
subst 2212 2208 2150 2226 2228
+ 2205 1
+ 127 2220
= 2230 2231
spec 1381 2140 1382
spec 2232 51 2233
subst 2207 2209 2151 2229 2234
subst 2207 2151 2142 2152 2235
s 2141
= 1 2206
+ 2141 0
s 2239
+ 2205 0
s 2241
= 2242 193
add0 2141
law 2244
refl 2240
law 2246
subst 2243 2239 2141 2245 2247
addS 2141 0
law 2249
subst 2207 2240 2237 2248 2250
refl 2203
law 2252
subst 2238 2203 2237 2251 2253
= 1550 193
+ 1344 127
spec 1378 127 1383
= 1549 2169
subst 2258 1188 1344 1462 1742
subst 1737 2256 2141 2257 2259
refl 1190
law 2261
subst 2255 1189 2141 2260 2262
subst 2136 2237 2203 2254 2263
subst 2136 2203 2142 2236 2264
subst 2136 2142 2132 2202 2265
mp 2135 2139 2266
mp 2119 2134 2267
+ 1288 216
+ 2269 1
= 2270 2070
imp 2271 89
all 2272
imp 2273 89
= 2111 2269
imp 2275 89
all 2276
imp 2277 89
+ 1302 216
= 2125 2279
imp 2280 89
all 2281
imp 2282 89
+ 2279 1
= 2284 5
imp 2285 89
all 2286
imp 2287 89
imp 2288 2129
imp 2283 2289
+ 1532 1071
+ 2291 1
= 2292 17
imp 2293 89
all 2294
imp 2295 89
= 2292 5
imp 2297 89
all 2298
imp 2299 89
imp 108 2300
imp 2296 2301
all 2302
+ 1188 216
spec 125 2132 1200
spec 2303 2304 2305
spec 2290 2106 2306
= 1265 216
imp 2308 89
all 2309
imp 2310 89
= 1278 5
imp 2312 89
all 2313
imp 2314 89
= 2125 1690
imp 2316 89
all 2317
imp 2318 89
imp 2315 2319
imp 1689 2320
spec 1710 618 1728
spec 2321 216 2322
mp 1685 2323 1731
= 1358 51
imp 2325 89
all 2326
imp 2327 89
+ 569 1
= 2329 5
imp 2330 89
all 2331
imp 2332 89
= 1278 6
imp 2334 89
all 2335
imp 2336 89
imp 2333 2337
spec 175 127 1200
spec 2338 51 2339
mp 2328 2340 1200
mp 2311 2324 2341
mp 2278 2307 2342
= 2304 2106
= 2269 1
imp 2345 2288
spec 110 2304 1200
spec 2346 2106 2347
+ 51 1345
= 1 2070
= 2070 1
* 1407 1352
* 1407 2145
= 2353 1
+ 1352 1352
+ 2145 2145
= 2356 1
+ 51 1353
+ 127 2145
+ 51 2359
= 2360 289
refl 2358
law 2362
subst 2361 1353 1345 1364 2363
+ 2145 1
= 2365 1355
+ 1432 1
+ 51 8
= 2367 2368
all 2369
spec 23 51 1200
spec 2370 112 2371
spec 2366 1352 2372
subst 2357 2358 2349 2364 2373
* 51 1352
+ 2375 2375
* 51 2145
+ 2377 2377
= 2378 1
+ 1352 2375
+ 2145 2377
= 2381 2365
= 2377 1
* 51 51
+ 2384 1411
+ 2384 1413
= 2386 1
+ 51 1411
+ 51 1413
= 2389 289
refl 2388
law 2391
subst 2390 1411 112 1419 2392
= 2386 1423
spec 56 51 1200
refl 2385
law 2396
subst 2394 2384 51 2395 2397
subst 2387 2388 1352 2393 2398
* 51 289
+ 2384 55
= 2400 2401
* 51 8
+ 218 55
= 2403 2404
all 2405
spec 74 51 1200
spec 2406 51 2407
spec 2402 112 2408
subst 2383 2385 1352 2399 2409
refl 2380
law 2411
subst 2382 2375 1352 2410 2412
+ 1 2377
= 2378 2414
refl 2376
law 2416
subst 2415 2375 1352 2410 2417
subst 2379 2380 2355 2413 2418
spec 1431 1352 1438
subst 2354 2376 2355 2419 2420
subst 2354 2355 2349 2374 2421
* 1407 356
* 1407 618
= 2424 1429
= 618 1
= 1 1159
= 1159 1
= 2176 193
add0 112
law 2430
refl 2018
law 2432
subst 2429 2017 112 2431 2433
addS 112 0
law 2435
subst 2428 2018 356 2434 2436
refl 1365
law 2438
subst 2427 1365 356 2437 2439
subst 2426 1365 1352 1372 2440
refl 2423
law 2442
subst 2425 356 1352 2441 2443
* 1 618
= 2070 2445
refl 2106
law 2447
subst 2446 216 1407 1458 2448
subst 2351 2423 2352 2444 2449
subst 2351 2352 2349 2422 2450
subst 2350 2106 2349 2451 2448
+ 1344 1407
+ 1349 1407
= 2454 1
+ 51 1352
+ 112 2456
+ 51 2145
+ 127 2458
= 2459 1
spec 1356 1352 1363
subst 2460 2358 2349 2364 2461
+ 112 1407
+ 112 2463
+ 127 1407
+ 127 2465
= 2466 128
= 2465 1
+ 51 1365
+ 51 1159
= 2470 289
refl 2469
law 2472
subst 2471 1365 1352 1372 2473
spec 1356 51 1363
subst 2468 2469 2456 2474 2475
refl 2464
law 2477
subst 2467 2463 2456 2476 2478
spec 1378 1407 1383
subst 2455 2464 2457 2479 2480
subst 2455 2457 2349 2462 2481
+ 1344 216
+ 1349 216
= 2484 1376
refl 2483
law 2486
subst 2485 216 1407 1458 2487
+ 1 216
= 2269 2489
refl 2304
law 2491
subst 2490 1188 1344 1462 2492
subst 2345 2483 2453 2488 2493
subst 2345 2453 2349 2482 2494
subst 2345 2349 2106 2452 2495
mp 2344 2348 2496
mp 2274 2343 2497
mp 2115 2268 2498
mp 2079 2109 2499
= 2071 2070
imp 2501 89
all 2502
imp 2503 89
= 2085 2080
imp 2505 89
all 2506
imp 2507 89
imp 2089 2089
imp 2508 2509
* 216 846
+ 2511 1
= 2512 17
imp 2513 89
all 2514
imp 2515 89
= 2512 5
imp 2517 89
all 2518
imp 2519 89
imp 108 2520
imp 2516 2521
all 2522
spec 125 2106 1200
spec 2523 2106 2524
spec 2510 5 2525
= 2106 2106
imp 2351 2089
spec 110 2106 1200
spec 2528 2106 2529
mp 2527 2530 2448
mp 2504 2526 2531
* 216 5
+ 2533 1
= 2534 17
imp 2535 89
all 2536
imp 2537 89
= 2071 2533
imp 2539 89
all 2540
imp 2541 89
* 216 17
= 2085 2543
imp 2544 89
all 2545
imp 2546 89
+ 2543 1
= 2548 5
imp 2549 89
all 2550
imp 2551 89
imp 2552 2089
imp 2547 2553
* 216 1
spec 2523 2555 2524
spec 2554 5 2556
= 619 5
imp 2558 89
all 2559
imp 2560 89
= 217 216
imp 2562 89
all 2563
imp 2564 89
= 1265 5
imp 2566 89
all 2567
imp 2568 89
= 2085 2533
imp 2570 89
all 2571
imp 2572 89
imp 2569 2573
imp 2565 2574
= 2548 2533
imp 2576 89
all 2577
imp 2578 89
imp 108 2579
imp 2565 2580
all 2581
= 217 112
imp 2583 89
all 2584
imp 2585 89
= 2548 148
imp 2587 89
all 2588
imp 2589 89
imp 108 2590
imp 2586 2591
all 2592
all 2593
spec 157 216 1200
spec 2594 216 2595
spec 2582 356 2596
spec 2575 1 2597
spec 92 216 1200
mp 2565 2598 2599
= 722 1828
imp 2601 89
all 2602
imp 2603 89
+ 1833 112
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2612 89
imp 1826 2613
imp 2614 89
imp 2615 89
imp 232 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 2569
spec 2625 1 1200
mp 2062 2626 1200
mp 2561 2600 2627
mp 2542 2557 2628
= 2555 5
= 2533 1
imp 2631 2552
spec 110 2555 1200
spec 2632 5 2633
* 1 216
= 1 17
= 619 1081
imp 2637 89
all 2638
imp 2639 89
+ 1086 127
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 89
imp 1794 2649
imp 2650 89
imp 2651 89
imp 232 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
= 619 1828
imp 2661 89
all 2662
imp 2663 89
+ 1833 127
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2664 2670
imp 2671 89
imp 2672 89
imp 1826 2673
imp 2674 89
imp 2675 89
imp 232 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 1889 1789
imp 2684 2685
spec 1965 1 1971
spec 2686 5 2687
mp 2062 2688 1200
= 1265 1979
imp 2690 89
all 2691
imp 2692 89
+ 1984 252
= 17 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2693 2699
imp 2700 89
imp 2701 89
imp 1977 2702
imp 2703 89
imp 2704 89
imp 232 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
subst 2713 2005 168 2035 1200
mp 2660 2689 2714
refl 5
law 2716
subst 2636 5 2635 2715 2717
+ 1 1
= 1115 1
* 1 1407
* 5 1407
= 2722 1
+ 52 52
* 5 51
+ 2725 2725
= 2726 1
+ 1 52
+ 5 2725
= 2729 8
spec 53 1 1200
refl 2728
law 2732
subst 2730 52 1 2731 2733
+ 1 2725
= 2726 2735
refl 2724
law 2737
subst 2736 52 1 2731 2738
subst 2727 2728 2719 2734 2739
* 5 289
+ 2725 59
= 2741 2742
spec 74 1 1200
spec 73 51 2744
spec 2743 51 2745
subst 2723 2724 2719 2740 2746
= 1115 59
refl 2635
law 2749
subst 2748 216 1407 1458 2750
subst 2720 2721 2719 2747 2751
subst 1789 2635 2719 2752 2750
* 1407 5
= 2754 1
+ 218 218
= 2756 1
+ 1 55
+ 5 218
= 2759 8
spec 56 1 1200
refl 2758
law 2762
subst 2760 55 1 2761 2763
+ 1 218
= 2756 2765
refl 1430
law 2767
subst 2766 55 1 2761 2768
subst 2757 2758 2719 2764 2769
spec 1431 1 1438
subst 2755 1430 2719 2770 2771
= 2533 64
refl 2555
law 2774
subst 2773 216 1407 1458 2775
subst 2631 1429 2719 2772 2776
subst 2631 2719 2635 2753 2777
subst 2631 2635 5 2718 2778
mp 2630 2634 2779
mp 2538 2629 2780
mp 2075 2532 2781
mp 2075 2500 2782
mp 2069 1200 2783
intro 2784
gen 2785
mp 2064 2065 2786
intro 2787
dne 2788
intro 2789
gen 2790
intro 2791
mp 1198 2051 2792
intro 2793
intro 2794
gen 2795
gen 2796
gen 2797
intro 2798
* 127 569
s 2800
+ 2801 1
= 2802 1081
imp 2803 89
all 2804
imp 2805 89
+ 1086 2800
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
imp 2814 89
imp 1078 2815
imp 2816 89
imp 2817 89
imp 232 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
* 5 780
s 2827
+ 2828 1
= 2829 258
imp 2830 89
all 2831
imp 2832 89
+ 263 2827
= 127 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 251 2841
imp 1858 2842
all 2843
all 2844
= 619 1864
imp 2846 89
all 2847
imp 2848 89
+ 1869 127
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2845 2858
imp 2859 89
imp 2860 89
imp 232 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2845 1878
imp 2870 89
imp 2871 89
imp 232 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 104
imp 2869 2881
v n10
* 5 2883
s 2884
+ 2885 1
= 2886 258
imp 2887 89
all 2888
imp 2889 89
+ 263 2884
= 127 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 251 2898
imp 1931 2899
all 2900
all 2901
= 619 1937
imp 2903 89
all 2904
imp 2905 89
+ 1942 127
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2906 2912
imp 2913 89
imp 2914 89
imp 2902 2915
imp 2916 89
imp 2917 89
imp 232 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2902 1951
imp 2927 89
imp 2928 89
imp 232 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 104
imp 2926 2938
all 2939
v n11
* 5 2941
s 2942
+ 2943 1
= 2944 258
imp 2945 89
all 2946
imp 2947 89
+ 263 2942
= 127 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2948 2954
imp 2955 89
imp 251 2956
imp 982 2957
all 2958
all 2959
imp 2960 1053
imp 2961 89
imp 2962 89
imp 232 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2960 1017
imp 2972 89
imp 2973 89
imp 232 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 104
imp 2971 2983
all 2984
all 2985
spec 1069 112 1200
spec 2986 168 2987
spec 2940 1 2988
spec 2882 1107 2989
mp 1106 2990 1200
imp 1823 2842
all 2992
all 2993
imp 2994 2613
imp 2995 89
imp 2996 89
imp 232 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
* 112 576
s 3006
+ 3007 1
= 3008 1864
imp 3009 89
all 3010
imp 3011 89
+ 1869 3006
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 89
imp 2845 3021
imp 3022 89
imp 3023 89
imp 232 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3005 3032
imp 740 2899
all 3034
all 3035
imp 3036 834
imp 3037 89
imp 3038 89
imp 232 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 850 2899
all 3048
all 3049
* 112 747
s 3051
+ 3052 1
= 3053 859
imp 3054 89
all 3055
imp 3056 89
+ 864 3051
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 89
imp 3050 3066
imp 3067 89
imp 3068 89
imp 232 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3047 3077
all 3078
spec 887 112 1200
spec 3079 17 3080
spec 3033 5 3081
mp 1064 3082 1200
mp 2826 2991 3083
intro 3084
intro 3085
gen 3086
gen 3087
gen 3088
gen 3089
mp 1114 2799 3090
intro 3091
imp 1078 2649
imp 3093 89
imp 3094 89
imp 232 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 1106 104
imp 3103 3104
all 3105
all 3106
imp 1068 3107
all 3108
imp 236 830
all 3110
all 3111
= 619 219
imp 3113 89
all 3114
imp 3115 89
+ 224 127
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
imp 3112 3125
imp 3126 89
imp 3127 89
imp 232 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3112 939
imp 3137 89
imp 3138 89
imp 232 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 104
imp 3136 3148
all 3149
all 3150
ind 1068
= 17 1
= 1 5
imp 236 998
all 3155
all 3156
imp 3157 939
imp 3158 89
imp 3159 89
imp 232 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 951
spec 953 17 1200
spec 3169 1 3170
mp 3147 3171 1200
refl 1
law 3173
subst 3154 1 51 3172 3174
spec 3169 5 3170
mp 3136 3176 1200
subst 3153 51 1 3175 3177
intro 3178
intro 3179
gen 3180
gen 3181
mp 3151 3152 3182
= 17 1441
imp 3184 89
imp 3005 3185
imp 3186 89
imp 3187 89
all 3188
imp 1896 2899
all 3190
all 3191
= 722 1901
imp 3193 89
all 3194
imp 3195 89
+ 1906 112
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
imp 3204 89
imp 3192 3205
imp 3206 89
imp 3207 89
imp 232 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
* 1 252
= 5 3217
imp 3218 89
imp 3216 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 2880 3224
imp 3050 967
imp 3226 89
imp 3227 89
imp 232 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
* 1 569
= 5 3237
imp 3238 89
imp 2982 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3236 3244
all 3245
spec 1039 112 1200
spec 3246 17 3247
spec 3225 5 3248
mp 3103 3249 1200
= 17 3217
imp 3251 89
imp 3216 3252
imp 3253 89
imp 3254 89
all 3255
= 169 2883
imp 3257 89
all 3258
imp 3259 89
imp 3260 2957
all 3261
all 3262
* 1854 5
s 3264
= 722 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 112
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 89
imp 3263 3279
imp 3280 89
imp 3281 89
imp 232 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 3239
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 2937 3295
imp 850 2957
all 3297
all 3298
imp 3299 967
imp 3300 89
imp 3301 89
imp 232 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
v n12
* 5 3311
s 3312
+ 3313 1
= 3314 258
imp 3315 89
all 3316
imp 3317 89
+ 263 3312
= 127 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 251 3326
imp 982 3327
all 3328
all 3329
imp 3330 1017
imp 3331 89
imp 3332 89
imp 232 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
* 1 576
= 5 3342
imp 3343 89
imp 3341 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3310 3349
all 3350
spec 1039 127 1200
spec 3351 112 3352
spec 3296 5 3353
mp 2869 3354 1200
= 112 17
= 127 1
* 17 569
= 3358 1
= 1 112
mp 3251 1200 1200
intro 3361
intro 3362
mp 3253 1200 3363
intro 3364
dne 3365
refl 17
law 3367
subst 3360 17 3217 3366 3368
= 3358 3237
imp 3192 1915
imp 3371 89
imp 3372 89
imp 232 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
= 1265 3265
imp 3382 89
all 3383
imp 3384 89
+ 3270 252
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 3263 3394
imp 3395 89
imp 3396 89
imp 232 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3290 3153
imp 3405 3406
= 169 2941
imp 3408 89
all 3409
imp 3410 89
imp 3411 3327
all 3412
all 3413
* 1927 5
s 3415
= 619 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 127
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 3429 89
imp 3414 3430
imp 3431 89
imp 3432 89
imp 232 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
= 722 3416
imp 3442 89
all 3443
imp 3444 89
+ 3421 112
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
imp 3414 3454
imp 3455 89
imp 3456 89
imp 232 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 104
imp 3441 3466
all 3467
spec 3468 5 1200
spec 3407 1 3469
= 112 253
imp 3471 89
imp 3381 3472
mp 3381 1200 1200
intro 3474
intro 3475
mp 3473 1200 3476
intro 3477
dne 3478
mp 3381 3470 3479
mp 3216 1200 1200
intro 3481
intro 3482
mp 3253 1200 3483
intro 3484
dne 3485
mp 3216 3480 3486
refl 253
law 3488
subst 3370 5 1 3487 3489
subst 3359 3217 17 3369 3490
mp 3471 1200 1200
intro 3492
intro 3493
mp 3473 1200 3494
intro 3495
dne 3496
subst 3357 253 17 3491 3497
mp 3356 1200 3498
intro 3499
gen 3500
mp 3256 3355 3501
intro 3502
dne 3503
mp 37 1200 3504
intro 3505
gen 3506
mp 3189 3250 3507
intro 3508
dne 3509
intro 3510
intro 3511
gen 3512
gen 3513
intro 3514
gen 3515
mp 3109 3183 3516
gen 3517
mp 1070 3092 3518
intro 3519
imp 3189 89
= 112 3217
imp 3522 89
imp 3216 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
* 620 17
s 3529
= 7 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 5
= 112 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
imp 3543 89
all 3544
= 252 244
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 242 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
all 3555
spec 393 5 1200
spec 3556 1 3557
spec 391 112 3558
= 127 3237
imp 3560 89
imp 3290 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
spec 3564 1 1200
= 127 225
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 223 3572
imp 3573 89
= 569 244
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 242 3579
imp 3580 89
= 569 2834
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 2833 3586
imp 3587 89
imp 3581 3588
imp 1823 3589
all 3590
all 3591
= 169 1828
imp 3593 89
all 3594
imp 3595 89
+ 1833 17
= 127 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3592 3605
imp 3606 89
imp 3607 89
imp 3574 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
spec 3214 17 1200
* 51 17
s 3615
= 217 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 51
= 112 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
* 256 127
s 3630
= 985 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 983
= 252 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 804 3644
imp 982 3645
all 3646
all 3647
imp 3648 3544
imp 3649 89
imp 3650 89
imp 3629 3651
imp 3652 89
spec 3611 5 1200
mp 3629 1200 1200
= 722 1854
imp 3656 89
all 3657
imp 3658 89
= 7 441
imp 3660 89
all 3661
imp 3662 89
* 1 441
+ 3664 5
= 569 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
s 356
* 3673 252
s 3674
= 2829 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 2827
= 569 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3672 3688
imp 3659 3689
* 256 569
s 3691
= 2886 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 2884
= 576 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 585 3705
imp 1931 3706
all 3707
spec 3708 5 1200
spec 3690 1 3709
+ 576 1
= 3711 1071
imp 3712 89
all 3713
imp 3714 89
= 722 747
imp 3716 89
all 3717
imp 3718 89
+ 747 1
= 3720 5
imp 3721 89
all 3722
imp 3723 89
imp 3724 1148
imp 3719 3725
imp 108 2561
imp 1249 3727
all 3728
spec 125 6 1200
spec 3729 569 3730
spec 3726 846 3731
mp 982 3732 1200
spec 102 569 1200
mp 3715 3733 3734
mp 1075 3710 3735
mp 804 3736 1200
intro 3737
intro 3738
gen 3739
gen 3740
mp 3648 1200 3741
mp 3543 3742 1200
intro 3743
mp 3650 3655 3744
intro 3745
mp 3653 3654 3746
intro 3747
mp 3613 3614 3748
intro 3749
mp 3216 1200 3750
* 1079 17
s 3752
= 910 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 908
= 112 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
= 619 3753
imp 3767 89
all 3768
imp 3769 89
+ 3758 127
= 112 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
* 1862 112
s 3779
= 1265 3780
imp 3781 89
all 3782
imp 3783 89
* 1 3780
+ 3785 252
= 127 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
= 7 3780
imp 3794 89
all 3795
imp 3796 89
+ 3785 5
= 127 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 3357
imp 3793 3806
* 1935 127
s 3808
= 169 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 17
= 252 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
= 7 3809
imp 3823 89
all 3824
imp 3825 89
+ 3814 5
= 252 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 3834 104
imp 3822 3835
all 3836
= 169 441
imp 3838 89
all 3839
imp 3840 89
+ 3664 17
= 569 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3672 104
imp 3849 3850
all 3851
all 3852
= 576 519
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 517 3858
imp 3859 89
= 576 674
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 673 3865
imp 3866 89
imp 3867 104
imp 3860 3868
all 3869
all 3870
all 3871
spec 687 17 1200
spec 3872 5 3873
spec 3853 618 3874
spec 3837 112 3875
spec 3807 3217 3876
mp 3778 3877 1200
= 1265 620
imp 3879 89
all 3880
imp 3881 89
= 1278 846
imp 3883 89
all 3884
imp 3885 89
* 846 112
s 3887
= 7 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 5
= 127 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
= 817 3780
imp 3902 89
all 3903
imp 3904 89
+ 3785 815
= 127 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3901 3913
imp 3886 3914
imp 1075 3645
all 3916
spec 3917 127 1200
spec 3915 1 3918
spec 92 618 1200
mp 3882 3919 3920
mp 3543 3921 1200
mp 3766 3878 3922
mp 3522 3751 3923
intro 3924
mp 3525 3567 3925
intro 3926
mp 3566 1200 3927
intro 3928
gen 3929
mp 3545 3559 3930
intro 3931
dne 3932
intro 3933
mp 966 1200 1200
intro 3935
intro 3936
mp 968 1200 3937
intro 3938
dne 3939
mp 966 3934 3940
intro 3941
mp 853 1200 1200
intro 3943
intro 3944
mp 968 1200 3945
intro 3946
dne 3947
mp 853 3942 3948
intro 3949
mp 969 1200 1200
intro 3951
intro 3952
mp 971 1200 3953
intro 3954
dne 3955
mp 969 3950 3956
intro 3957
mp 232 1200 1200
intro 3959
intro 3960
mp 971 1200 3961
intro 3962
dne 3963
mp 232 3958 3964
intro 3965
mp 972 3966 1200
mp 3528 1200 3967
intro 3968
gen 3969
mp 974 1200 3970
intro 3971
dne 3972
mp 3521 1200 3973
intro 3974
gen 3975
mp 977 1200 3976
intro 3977
dne 3978
intro 3979
gen 3980
gen 3981
gen 3982
mp 1040 3520 3983
intro 3984
= 5 51
= 17 51
= 619 3616
imp 3988 89
all 3989
imp 3990 89
+ 3621 127
= 112 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
= 7 3616
imp 4000 89
all 4001
imp 4002 89
+ 3621 5
= 112 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
= 112 1
imp 4011 4012
imp 3999 4013
s 1411
= 169 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 17
= 127 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
= 7 4015
imp 4029 89
all 4030
imp 4031 89
+ 4020 5
= 127 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 4040 104
imp 4028 4041
all 4042
= 569 519
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 517 4048
imp 4049 89
= 569 674
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 673 4055
imp 4056 89
imp 4057 104
imp 4050 4058
all 4059
all 4060
all 4061
spec 687 5 1200
spec 4062 1 4063
spec 685 0 4064
spec 4043 17 4065
spec 4014 51 4066
mp 938 4067 1200
mp 232 4068 1200
intro 4069
mp 938 1200 1200
intro 4071
intro 4072
mp 940 1200 4073
intro 4074
dne 4075
mp 938 4070 4076
intro 4077
mp 926 1200 1200
intro 4079
intro 4080
mp 940 1200 4081
intro 4082
dne 4083
mp 926 4078 4084
intro 4085
mp 941 1200 1200
intro 4087
intro 4088
mp 943 1200 4089
intro 4090
dne 4091
mp 941 4086 4092
intro 4093
mp 943 1200 3961
intro 4095
dne 4096
mp 232 4094 4097
intro 4098
mp 944 4099 1200
mp 3987 1200 4100
intro 4101
gen 4102
mp 946 1200 4103
intro 4104
dne 4105
mp 3986 1200 4106
intro 4107
gen 4108
mp 949 1200 4109
intro 4110
dne 4111
intro 4112
gen 4113
gen 4114
mp 954 3985 4115
intro 4116
imp 432 89
imp 345 480
spec 616 5 1200
spec 4119 17 4120
= 895 148
imp 4122 89
all 4123
imp 4124 89
spec 181 70 1200
+ 69 1
= 4127 148
imp 4128 89
all 4129
imp 4130 89
s 146
+ 4132 1
= 4133 406
imp 4134 89
all 4135
imp 4136 89
+ 406 1
= 4138 5
imp 4139 89
all 4140
imp 4141 89
= 4133 5
imp 4143 89
all 4144
imp 4145 89
imp 4142 4146
imp 4137 4147
* 252 112
s 4149
+ 4150 1
= 4151 17
imp 4152 89
all 4153
imp 4154 89
= 4151 5
imp 4156 89
all 4157
imp 4158 89
imp 108 4159
imp 4155 4160
all 4161
spec 125 459 1200
spec 4162 59 4163
spec 4148 70 4164
mp 899 4165 1200
= 113 127
imp 4167 89
all 4168
imp 4169 89
* 127 5
= 4138 4171
imp 4172 89
all 4173
imp 4174 89
imp 108 4175
imp 4170 4176
= 128 252
imp 4178 89
all 4179
imp 4180 89
= 147 1258
imp 4182 89
all 4183
imp 4184 89
imp 108 4185
imp 4181 4186
all 4187
= 1358 112
imp 4189 89
all 4190
imp 4191 89
* 252 17
+ 4193 1
= 4194 148
imp 4195 89
all 4196
imp 4197 89
imp 108 4198
imp 4192 4199
all 4200
all 4201
spec 157 5 1200
spec 4202 17 4203
spec 4188 1 4204
spec 4177 1 4205
mp 432 4206 1200
spec 92 1 1200
mp 92 4207 4208
mp 4131 4166 4209
mp 4125 4126 4210
intro 4211
mp 4118 4121 4212
intro 4213
gen 4214
gen 4215
gen 4216
mp 907 4117 4217
intro 4218
imp 978 89
all 4220
imp 4221 89
imp 891 4222
all 4223
imp 950 89
all 4225
imp 4226 89
ind 891
spec 4225 51 1200
spec 287 1 1200
mp 287 4229 4230
intro 4231
mp 4227 4228 4232
imp 1106 89
all 4234
imp 4235 89
* 1 17
spec 4234 4237 1200
* 112 569
s 4239
+ 4240 1
= 4241 1081
imp 4242 89
all 4243
imp 4244 89
+ 1086 4239
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 89
imp 1078 4254
imp 4255 89
imp 4256 89
imp 232 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 1028 4265
imp 740 2842
all 4267
all 4268
imp 4269 834
imp 4270 89
imp 4271 89
imp 232 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 850 2842
all 4281
all 4282
= 3008 859
imp 4284 89
all 4285
imp 4286 89
+ 864 3006
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 89
imp 4283 4296
imp 4297 89
imp 4298 89
imp 232 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4280 4307
all 4308
spec 887 17 1200
spec 4309 5 4310
spec 4266 1 4311
mp 845 4312 1200
mp 884 4238 4313
intro 4314
mp 4236 1200 4315
intro 4316
gen 4317
mp 890 1200 4318
intro 4319
dne 4320
intro 4321
gen 4322
mp 4224 4233 4323
gen 4324
mp 893 4219 4325
intro 4326
* 252 576
s 4328
+ 4329 1
= 4330 1864
imp 4331 89
all 4332
imp 4333 89
+ 1869 4328
= 17 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4334 4340
imp 4341 89
imp 4342 89
imp 2845 4343
imp 4344 89
imp 4345 89
imp 232 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
= 7 438
imp 4355 89
all 4356
imp 4357 89
* 1 438
+ 4359 5
= 569 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
imp 4367 251
imp 1858 4368
all 4369
all 4370
imp 4371 89
imp 4342 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 585 251
imp 1931 4380
all 4381
all 4382
imp 4383 89
imp 1950 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
* 17 127
= 780 749
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 746 4398
imp 4399 89
imp 4400 251
imp 740 4401
all 4402
all 4403
imp 4404 89
imp 736 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
all 4413
all 4414
spec 772 5 1200
spec 4415 1 4416
spec 770 356 4417
spec 4392 4393 4418
* 569 747
s 4420
+ 4421 1
= 4422 1937
imp 4423 89
all 4424
imp 4425 89
+ 1942 4420
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4434 89
imp 2902 4435
imp 4436 89
imp 4437 89
imp 232 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
s 2883
= 169 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 2957
all 4452
all 4453
* 576 780
s 4455
+ 4456 1
s 1854
* 4458 5
s 4459
= 4457 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 4455
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4473 89
imp 4454 4474
imp 4475 89
imp 4476 89
imp 232 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
= 112 225
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 223 4490
imp 4491 89
= 252 2891
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 2890 4497
imp 4498 89
imp 3552 4499
imp 1931 4500
all 4501
all 4502
= 112 4427
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4426 4508
imp 4509 89
imp 4510 89
imp 4503 4511
imp 4512 89
imp 4513 89
imp 4492 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
spec 4483 5 1200
spec 4517 1 1200
= 217 4015
imp 4522 89
all 4523
imp 4524 89
+ 4020 51
= 127 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4525 4531
imp 4532 89
= 289 846
imp 4534 89
all 4535
imp 4536 89
= 289 1071
imp 4538 89
all 4539
imp 4540 89
s 1413
= 7 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 5
= 252 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 4011
imp 4541 4556
spec 4370 0 1200
spec 4557 51 4558
spec 293 252 1200
mp 4537 4559 4560
mp 4533 4561 1200
mp 232 1200 4562
= 5 576
imp 4564 89
* 256 252
s 4566
= 2829 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 2827
= 569 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
+ 256 1
= 4581 1854
imp 4582 89
all 4583
imp 4584 89
+ 3673 1
= 4586 1927
imp 4587 89
all 4588
imp 4589 89
* 3673 569
s 4591
= 7 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 5
= 576 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
* 3673 127
s 4606
= 7 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 5
= 252 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
imp 4605 4620
imp 4590 4621
* 1 747
imp 756 4367
imp 4451 4624
all 4625
spec 4626 6 1200
spec 4622 4623 4627
= 4586 6
imp 4629 89
all 4630
imp 4631 89
imp 1148 4632
spec 175 6 1200
spec 4633 576 4634
mp 1823 4635 1200
mp 4585 4628 4636
= 722 780
imp 4638 89
all 4639
imp 4640 89
* 356 569
s 4642
= 7 4643
imp 4644 89
all 4645
imp 4646 89
* 1 4643
+ 4648 5
= 576 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4647 4654
imp 4655 89
= 2886 4592
imp 4657 89
all 4658
imp 4659 89
+ 4597 2884
= 576 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4660 4666
imp 4667 89
imp 4656 4668
imp 4641 4669
* 256 576
s 4671
= 2944 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 2942
= 747 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 756 4685
imp 3260 4686
all 4687
spec 4688 5 1200
spec 4670 1 4689
mp 1823 4690 1200
all 4626
s 2941
= 169 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 790
all 4698
all 4699
= 722 1927
imp 4701 89
all 4702
imp 4703 89
imp 681 4656
imp 4704 4705
imp 4700 4706
s 3311
= 169 4708
imp 4709 89
all 4710
imp 4711 89
* 168 780
s 4713
= 7 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 5
= 2883 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 756
imp 4712 4728
all 4729
all 4730
imp 4367 756
imp 4451 4732
imp 4731 4733
all 4734
* 168 2883
s 4736
= 7 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 5
= 2941 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
imp 4750 789
imp 568 4751
all 4752
all 4753
imp 585 789
imp 797 4755
imp 4754 4756
all 4757
all 4758
* 168 2941
s 4760
= 7 4761
imp 4762 89
all 4763
imp 4764 89
* 1 4761
+ 4766 5
= 3311 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4765 4772
imp 4773 89
= 2883 578
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 575 4779
imp 4780 89
imp 4774 4781
imp 568 4782
all 4783
all 4784
= 747 700
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 698 4790
imp 4791 89
imp 4792 4727
imp 797 4793
imp 4785 4794
all 4795
all 4796
all 4797
* 168 3311
s 4799
= 7 4800
imp 4801 89
all 4802
imp 4803 89
v n13
* 1 4800
+ 4806 5
= 4805 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4804 4812
imp 4813 89
imp 4814 585
imp 568 4815
all 4816
all 4817
imp 804 4750
imp 797 4819
imp 4818 4820
all 4821
all 4822
all 4823
all 4824
v n14
= 4826 782
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 779 4831
imp 4832 89
imp 4833 585
imp 568 4834
all 4835
all 4836
= 3311 578
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 575 4842
imp 4843 89
imp 804 4844
imp 797 4845
imp 4837 4846
all 4847
all 4848
all 4849
all 4850
all 4851
spec 813 252 1200
spec 4852 127 4853
spec 4825 112 4854
spec 4798 17 4855
spec 4759 1071 4856
spec 4735 5 4857
spec 4707 1 4858
mp 4692 4859 1200
mp 1858 4860 1200
mp 251 4861 1200
mp 4367 4691 4862
mp 4580 4637 4863
intro 4864
= 25 747
imp 4866 89
all 4867
imp 4868 89
imp 3153 89
imp 4870 1148
imp 121 4871
spec 210 5 1200
spec 4872 576 4873
= 722 6
imp 4875 89
all 4876
imp 4877 89
imp 4878 121
spec 325 5 1200
spec 4879 576 4880
mp 1858 4881 1200
mp 4869 4874 4882
mp 4565 4883 1200
mp 1823 4865 4884
mp 2841 1200 4885
intro 4886
* 17 2883
s 4888
+ 4889 1
s 6
* 4891 127
s 4892
= 4890 4893
imp 4894 89
all 4895
imp 4896 89
* 1 4893
+ 4898 4888
= 252 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4897 4904
imp 4905 89
subst 2636 5 576 1200 2717
s 1927
* 4908 127
s 4909
= 2886 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 2884
= 252 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
* 1854 112
s 4924
= 7 4925
imp 4926 89
all 4927
imp 4928 89
* 1 4925
+ 4930 5
= 127 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4929 4936
imp 4937 89
+ 1071 1
= 4939 4925
imp 4940 89
all 4941
imp 4942 89
+ 4930 576
= 127 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
+ 1854 1
* 1927 127
s 4953
= 4952 4954
imp 4955 89
all 4956
imp 4957 89
* 1 4954
+ 4959 747
= 252 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4958 4965
imp 4966 89
= 7 4954
imp 4968 89
all 4969
imp 4970 89
+ 4959 5
= 252 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4971 4977
imp 4978 89
= 576 1
imp 4979 4980
imp 4967 4981
* 4447 252
s 4983
= 169 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 17
= 569 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
= 7 4984
imp 4998 89
all 4999
imp 5000 89
+ 4989 5
= 569 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5001 5007
imp 5008 89
imp 5009 104
imp 4997 5010
all 5011
= 169 4643
imp 5013 89
all 5014
imp 5015 89
+ 4648 17
= 576 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
imp 4656 104
imp 5024 5025
all 5026
all 5027
= 747 519
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 517 5033
imp 5034 89
= 747 674
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 673 5040
imp 5041 89
imp 5042 104
imp 5035 5043
all 5044
all 5045
all 5046
spec 687 112 1200
spec 5047 17 5048
spec 5028 576 5049
spec 5012 569 5050
spec 4982 1 5051
* 1854 252
s 5053
= 4939 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 576
= 569 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
= 4952 1854
imp 5068 89
all 5069
imp 5070 89
+ 1927 1
= 5072 1927
imp 5073 89
all 5074
imp 5075 89
* 1927 569
s 5077
= 7 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 5
= 576 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
imp 5091 4979
imp 5076 5092
spec 4626 576 1200
spec 5093 569 5094
spec 92 1071 1200
mp 5071 5095 5096
mp 5067 5097 1200
mp 4951 5052 5098
= 169 482
imp 5100 89
all 5101
imp 5102 89
* 1 482
+ 5104 17
= 252 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
subst 5112 5 576 1200 1200
mp 4938 5099 5113
subst 4923 569 1 5114 1200
subst 4906 576 5 4907 5115
mp 2841 1200 5116
intro 5117
mp 4565 4887 5118
intro 5119
dne 5120
intro 5121
intro 5122
gen 5123
gen 5124
mp 2845 1200 5125
mp 4342 5126 1200
intro 5127
mp 4345 4563 5128
intro 5129
mp 4348 4521 5130
intro 5131
mp 4519 4520 5132
intro 5133
intro 5134
mp 4371 1200 1200
intro 5136
intro 5137
mp 4373 1200 5138
intro 5139
dne 5140
mp 4371 5135 5141
intro 5142
mp 4342 1200 1200
intro 5144
intro 5145
mp 4373 1200 5146
intro 5147
dne 5148
mp 4342 5143 5149
intro 5150
mp 4374 5151 1200
mp 4485 1200 5152
intro 5153
gen 5154
mp 4376 1200 5155
intro 5156
dne 5157
mp 4446 1200 5158
intro 5159
gen 5160
mp 4379 4419 5161
intro 5162
dne 5163
intro 5164
mp 736 1200 1200
intro 5166
intro 5167
mp 835 1200 5168
intro 5169
dne 5170
mp 736 5165 5171
intro 5172
mp 833 1200 1200
intro 5174
intro 5175
mp 835 1200 5176
intro 5177
dne 5178
mp 833 5173 5179
intro 5180
mp 836 1200 1200
intro 5182
intro 5183
mp 838 1200 5184
intro 5185
dne 5186
mp 836 5181 5187
intro 5188
mp 838 1200 3961
intro 5190
dne 5191
mp 232 5189 5192
intro 5193
mp 839 5194 1200
mp 4354 1200 5195
intro 5196
gen 5197
mp 841 1200 5198
intro 5199
dne 5200
mp 2826 1200 5201
intro 5202
gen 5203
mp 844 1200 5204
intro 5205
dne 5206
intro 5207
gen 5208
gen 5209
gen 5210
mp 888 4327 5211
intro 5212
* 356 576
s 5214
= 7 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 5
= 747 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 89
all 5229
imp 789 89
all 5231
imp 5232 89
= 2883 244
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 242 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
all 5243
spec 393 569 1200
spec 5244 252 5245
spec 5233 5 5246
= 169 5215
imp 5248 89
all 5249
imp 5250 89
+ 5220 17
= 747 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
* 618 747
s 5260
= 7 5261
imp 5262 89
all 5263
imp 5264 89
* 1 5261
+ 5266 5
= 780 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5265 5272
imp 5273 89
* 618 569
s 5275
= 169 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 17
= 576 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
= 7 5276
imp 5290 89
all 5291
imp 5292 89
+ 5281 5
= 576 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5293 5299
imp 5300 89
imp 5301 104
imp 5289 5302
* 620 576
s 5304
= 169 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 17
= 747 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
= 7 5305
imp 5319 89
all 5320
imp 5321 89
+ 5310 5
= 747 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 104
imp 5318 5331
all 5332
* 356 747
s 5334
= 169 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 17
= 780 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
= 7 5335
imp 5349 89
all 5350
imp 5351 89
+ 5340 5
= 780 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 104
imp 5348 5361
all 5362
all 5363
= 2883 519
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 517 5369
imp 5370 89
= 2883 674
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 673 5376
imp 5377 89
imp 5378 104
imp 5371 5379
all 5380
all 5381
all 5382
spec 687 252 1200
spec 5383 127 5384
spec 5364 17 5385
spec 5333 1 5386
spec 5303 5 5387
= 722 127
imp 5389 89
all 5390
imp 5391 89
= 619 252
imp 5393 89
all 5394
imp 5395 89
imp 5274 5301
imp 5396 5397
imp 740 4728
all 5399
spec 5400 17 1200
spec 5398 1 5401
mp 5392 5402 1200
mp 5228 5403 1200
mp 3672 5388 5404
mp 3849 5405 1200
subst 5274 1 5 5406 1200
mp 5259 1200 5407
intro 5408
gen 5409
mp 5230 5247 5410
intro 5411
dne 5412
intro 5413
intro 5414
intro 5415
gen 5416
gen 5417
gen 5418
gen 5419
gen 5420
gen 5421
gen 5422
mp 814 5213 5423
intro 5424
imp 421 341
imp 302 5426
all 5427
+ 252 17
+ 5429 1
= 5430 5
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
imp 5437 89
imp 302 5438
imp 5439 89
imp 5440 89
all 5441
+ 569 112
+ 5443 1
= 5444 5
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 344 5449
imp 5450 89
imp 5451 89
imp 302 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
spec 354 113 1200
spec 5457 5 5458
imp 789 251
imp 982 5460
all 5461
all 5462
imp 5463 89
imp 1052 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 756 707
imp 740 5473
all 5474
all 5475
imp 5476 89
all 5477
= 1358 5
imp 5479 89
all 5480
imp 5481 89
= 8 252
imp 5483 89
all 5484
imp 5485 89
imp 5486 341
imp 302 5487
all 5488
imp 789 707
imp 982 5490
all 5491
all 5492
imp 5493 89
all 5494
imp 5495 89
imp 2333 5496
imp 5489 5497
imp 302 5498
= 3711 5
imp 5500 89
all 5501
imp 5502 89
imp 4727 707
imp 568 5504
all 5505
all 5506
imp 5507 89
all 5508
imp 5509 89
imp 5503 5510
imp 344 5511
imp 302 5512
all 5513
= 2941 578
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 575 5519
imp 5520 89
imp 5521 707
imp 568 5522
all 5523
all 5524
imp 5525 89
all 5526
imp 5527 89
imp 3724 5528
imp 344 5529
imp 302 5530
all 5531
all 5532
spec 720 127 1200
spec 5533 112 5534
spec 5514 17 5535
spec 5499 1 5536
mp 302 5537 1200
mp 5428 5538 1200
= 1358 5429
imp 5540 89
all 5541
imp 5542 89
= 2329 5443
imp 5544 89
all 5545
imp 5546 89
imp 5448 2333
imp 5547 5548
= 3711 17
imp 5550 89
all 5551
imp 5552 89
imp 108 5503
imp 5553 5554
all 5555
+ 127 5
spec 125 127 1200
spec 5556 5557 5558
spec 5549 1 5559
= 5557 5557
spec 5541 5 1200
refl 5557
law 5563
mp 5561 5562 5564
intro 5565
mp 5543 5560 5566
mp 5434 5567 1200
mp 5482 5539 5568
imp 4727 251
imp 1823 5570
all 5571
all 5572
imp 5573 89
imp 1841 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
* 620 112
s 5583
= 619 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 127
= 5 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
= 127 4360
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 4358 5602
imp 5603 89
= 112 4360
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 4358 5609
imp 5610 89
imp 5604 5611
imp 982 5612
all 5613
all 5614
imp 5615 89
imp 5597 5616
imp 5617 89
imp 5618 89
all 5619
imp 5486 473
imp 302 5621
all 5622
= 8 569
imp 5624 89
all 5625
imp 5626 89
imp 5627 554
imp 302 5628
all 5629
* 846 127
s 5631
= 169 5632
imp 5633 89
all 5634
imp 5635 89
* 1 5632
+ 5637 17
= 5 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5636 5643
imp 5644 89
= 252 578
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 575 5650
imp 5651 89
imp 5652 592
imp 1823 5653
all 5654
all 5655
imp 5656 89
imp 5645 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 337 5662
imp 5630 5663
imp 550 5664
imp 337 425
imp 302 5666
all 5667
= 5 3842
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 3841 5673
imp 5674 89
= 569 749
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 746 5680
imp 5681 89
= 112 749
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 746 5687
imp 5688 89
imp 5682 5689
imp 568 5690
all 5691
all 5692
imp 5693 89
imp 5675 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 421 5699
imp 5668 5700
imp 417 5701
all 5702
spec 608 1 1200
spec 607 5 5704
spec 5703 112 5705
spec 5665 17 5706
mp 298 5707 1200
mp 5623 5708 1200
= 5444 17
imp 5710 89
all 5711
imp 5712 89
= 113 5443
imp 5714 89
all 5715
imp 5716 89
+ 576 127
= 128 5718
imp 5719 89
all 5720
imp 5721 89
+ 5718 1
= 5723 5
imp 5724 89
all 5725
imp 5726 89
imp 5727 692
imp 5722 5728
= 1358 17
imp 5730 89
all 5731
imp 5732 89
imp 108 5482
imp 5733 5734
all 5735
spec 125 17 1200
spec 5736 5429 5737
spec 5729 5 5738
+ 17 252
= 5740 5429
spec 5715 252 1200
spec 2011 252 2012
mp 5741 5742 5743
intro 5744
mp 5717 5739 5745
mp 5713 5746 1200
mp 117 5709 5747
= 1278 1901
imp 5749 89
all 5750
imp 5751 89
+ 1906 569
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
imp 4750 251
imp 1896 5761
all 5762
all 5763
imp 5764 89
imp 5760 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
spec 5771 1 1200
imp 789 5611
imp 982 5775
all 5776
all 5777
imp 5778 89
imp 5597 5779
imp 5780 89
spec 5577 17 1200
mp 5597 1200 1200
= 252 4649
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 4647 5788
imp 5789 89
= 127 4649
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 4647 5795
imp 5796 89
imp 5790 5797
imp 3719 5798
= 252 749
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 746 5804
imp 5805 89
imp 5682 5806
imp 1896 5807
all 5808
spec 5809 5 1200
spec 5799 1 5810
mp 982 5811 1200
* 356 780
s 5813
= 7 5814
imp 5815 89
all 5816
imp 5817 89
* 1 5814
+ 5819 5
= 2883 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
imp 5827 5790
imp 3719 5828
imp 4750 5682
imp 1896 5830
all 5831
spec 5832 5 1200
spec 5829 1 5833
mp 982 5834 1200
mp 789 5835 1200
mp 5604 5812 5836
intro 5837
intro 5838
gen 5839
gen 5840
mp 5778 5783 5841
intro 5842
mp 5781 5782 5843
intro 5844
mp 5579 5774 5845
intro 5846
intro 5847
mp 5615 1200 1200
intro 5849
intro 5850
mp 5617 1200 5851
intro 5852
dne 5853
mp 5615 5848 5854
intro 5855
intro 5783
intro 5857
mp 5617 1200 5858
intro 5859
dne 5860
mp 5597 5856 5861
intro 5862
mp 5618 5863 1200
mp 5773 1200 5864
intro 5865
gen 5866
mp 5620 5748 5867
intro 5868
dne 5869
mp 5582 1200 5870
intro 5871
gen 5872
mp 5478 5569 5873
intro 5874
dne 5875
intro 5876
mp 5434 1200 1200
intro 5878
intro 5879
mp 5436 1200 5880
intro 5881
dne 5882
mp 5434 5877 5883
intro 5884
mp 5428 1200 1200
intro 5886
intro 5887
mp 5436 1200 5888
intro 5889
dne 5890
mp 5428 5885 5891
intro 5892
mp 5437 1200 1200
intro 5894
intro 5895
mp 5439 1200 5896
intro 5897
dne 5898
mp 5437 5893 5899
intro 5900
mp 302 1200 1200
intro 5902
intro 5903
mp 5439 1200 5904
intro 5905
dne 5906
mp 302 5901 5907
intro 5908
mp 5440 5909 1200
mp 5472 1200 5910
intro 5911
gen 5912
mp 5442 5459 5913
intro 5914
dne 5915
gen 5916
gen 5917
gen 5918
gen 5919
mp 773 5425 5920
intro 5921
= 169 127
imp 5923 89
all 5924
imp 5925 89
imp 756 5611
imp 5926 5927
all 5928
all 5929
imp 5930 89
all 5931
imp 5932 89
imp 337 5933
all 5934
= 25 17
imp 5936 89
all 5937
imp 5938 89
spec 5934 5 1200
spec 92 5 1200
mp 5939 5940 5941
intro 5942
= 169 618
imp 5944 89
all 5945
imp 5946 89
imp 5947 5927
all 5948
all 5949
imp 5950 89
all 5951
imp 5952 89
imp 480 5953
imp 5934 5954
all 5955
= 2 17
imp 5957 89
all 5958
imp 5959 89
imp 236 708
all 5961
all 5962
imp 5963 89
all 5964
imp 5965 89
imp 5960 5966
ind 5934
= 0 244
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 242 5973
imp 5974 89
imp 4367 5975
imp 236 5976
all 5977
all 5978
spec 5964 0 1200
= 169 17
imp 5981 89
all 5982
imp 5983 89
spec 181 5 1200
= 722 0
imp 5986 89
all 5987
imp 5988 89
imp 97 1148
imp 5989 5990
spec 3729 0 3730
spec 5991 5 5992
mp 236 5993 1200
spec 97 5 1200
mp 5960 5994 5995
mp 5984 5985 5996
intro 5997
dne 5998
intro 5999
intro 6000
gen 6001
gen 6002
mp 5979 5980 6003
intro 6004
intro 6005
mp 5967 5968 6006
mp 337 1200 1200
= 169 620
imp 6009 89
all 6010
imp 6011 89
imp 789 592
imp 6012 6013
all 6014
all 6015
imp 6016 89
all 6017
imp 6018 89
imp 4656 89
all 6020
imp 756 89
all 6022
imp 6023 89
= 780 244
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 242 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
all 6034
spec 393 252 1200
spec 6035 127 6036
spec 6024 5 6037
imp 4727 5689
imp 850 6039
all 6040
all 6041
imp 6042 89
all 6043
imp 6044 89
* 618 252
s 6046
= 169 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 17
= 5 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
imp 5806 5689
imp 740 6061
all 6062
all 6063
imp 6064 89
imp 6060 6065
imp 6066 89
imp 6067 89
all 6068
= 289 252
imp 6070 89
all 6071
imp 6072 89
= 59 569
imp 6074 89
all 6075
imp 6076 89
imp 5486 6077
imp 302 6078
all 6079
* 620 569
s 6081
= 169 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 17
= 5 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
= 569 782
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 779 6100
imp 6101 89
= 112 782
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 779 6107
imp 6108 89
imp 6102 6109
imp 982 6110
all 6111
all 6112
imp 6113 89
imp 6095 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 5486 6119
imp 6080 6120
imp 6073 6121
= 289 569
imp 6123 89
all 6124
imp 6125 89
= 59 576
imp 6127 89
all 6128
imp 6129 89
imp 337 6130
imp 302 6131
all 6132
= 5 5252
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 5251 6138
imp 6139 89
= 576 4720
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 4718 6145
imp 6146 89
= 112 4720
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 4718 6152
imp 6153 89
imp 6147 6154
imp 568 6155
all 6156
all 6157
imp 6158 89
imp 6140 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 5627 6164
imp 6133 6165
imp 6126 6166
all 6167
= 747 578
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 575 6173
imp 6174 89
imp 6175 592
imp 568 6176
all 6177
all 6178
imp 6179 89
imp 564 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 337 6185
imp 557 6186
imp 550 6187
all 6188
all 6189
spec 608 5 1200
spec 6190 112 6191
spec 6168 17 6192
spec 6122 1 6193
mp 417 6194 1200
= 8 576
imp 6196 89
all 6197
imp 6198 89
imp 6199 6077
imp 302 6200
spec 6201 1 1200
mp 302 6202 1200
= 128 569
imp 6204 89
all 6205
imp 6206 89
= 25 252
imp 6208 89
all 6209
imp 6210 89
imp 5482 108
imp 6211 6212
spec 125 1 1200
spec 124 112 6214
spec 6213 252 6215
mp 421 6216 1200
mp 6207 6217 1200
mp 5627 6203 6218
intro 6219
intro 6220
gen 6221
mp 428 6195 6222
= 3711 127
imp 6224 89
all 6225
imp 6226 89
imp 3724 108
imp 4869 6228
spec 124 569 6214
spec 6229 112 6230
* 618 576
s 6232
= 7 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 5
= 747 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
= 8 747
imp 6247 89
all 6248
imp 6249 89
imp 6246 6250
= 8 780
imp 6252 89
all 6253
imp 6254 89
imp 789 6255
all 6256
= 8 2883
imp 6258 89
all 6259
imp 6260 89
imp 5240 6261
all 6262
all 6263
spec 613 569 1200
spec 6264 252 6265
spec 6257 17 6266
spec 6251 1 6267
mp 4656 6268 1200
mp 6199 6231 6269
mp 6227 6270 1200
mp 421 6223 6271
imp 4750 6109
imp 1075 6273
all 6274
all 6275
imp 6276 89
all 6277
imp 6278 89
spec 6277 1 1200
= 5 252
imp 6281 89
= 722 576
imp 6283 89
all 6284
imp 6285 89
= 569 5353
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 5352 6291
imp 6292 89
= 127 5353
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 5352 6298
imp 6299 89
imp 6293 6300
imp 6286 6301
= 252 4720
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 4718 6307
imp 6308 89
imp 6147 6309
imp 1823 6310
all 6311
spec 6312 5 1200
spec 6302 1 6313
mp 740 6314 1200
* 356 2883
s 6316
= 7 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 5
= 2941 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
imp 6330 6293
imp 6286 6331
imp 4774 6147
imp 1823 6333
all 6334
spec 6335 5 1200
spec 6332 1 6336
mp 740 6337 1200
mp 4727 6338 1200
mp 5806 6315 6339
intro 6340
= 25 569
imp 6342 89
all 6343
imp 6344 89
spec 4872 252 4873
spec 4879 252 4880
mp 850 6347 1200
mp 6345 6346 6348
mp 6282 6349 1200
mp 740 6341 6350
mp 5689 1200 6351
intro 6352
* 6 747
s 6354
= 169 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 17
= 127 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
subst 2636 5 252 1200 2717
* 846 780
s 6370
= 7 6371
imp 6372 89
all 6373
imp 6374 89
* 1 6371
+ 6376 5
= 2883 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6375 6382
imp 6383 89
* 1071 747
s 6385
= 7 6386
imp 6387 89
all 6388
imp 6389 89
* 1 6386
+ 6391 5
= 127 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
= 619 6371
imp 6400 89
all 6401
imp 6402 89
+ 6376 127
= 2883 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
* 1071 2883
s 6412
= 1265 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 252
= 2941 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
= 7 6413
imp 6427 89
all 6428
imp 6429 89
+ 6418 5
= 2941 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
imp 6438 3357
imp 6426 6439
* 1854 2941
s 6441
= 169 6442
imp 6443 89
all 6444
imp 6445 89
* 1 6442
+ 6447 17
= 3311 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6446 6453
imp 6454 89
= 7 6442
imp 6456 89
all 6457
imp 6458 89
+ 6447 5
= 3311 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
imp 6467 104
imp 6455 6468
all 6469
* 356 3311
s 6471
= 169 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 17
= 4805 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
= 7 6472
imp 6486 89
all 6487
imp 6488 89
+ 6477 5
= 4805 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6489 6495
imp 6496 89
imp 6497 104
imp 6485 6498
all 6499
all 6500
= 4826 519
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 517 6506
imp 6507 89
= 4826 674
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 673 6513
imp 6514 89
imp 6515 104
imp 6508 6516
all 6517
all 6518
all 6519
spec 687 780 1200
spec 6520 747 6521
spec 6501 252 6522
spec 6470 112 6523
spec 6440 1 6524
mp 6411 6525 1200
mp 6384 6526 1200
subst 6399 112 1 6527 1200
intro 6528
* 6 2883
s 6530
= 169 6531
imp 6532 89
all 6533
imp 6534 89
* 1 6531
+ 6536 17
= 2941 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6535 6542
imp 6543 89
= 1 569
refl 252
law 6546
subst 6545 252 5 6369 6547
subst 6544 5 252 6548 1200
mp 6384 6529 6549
subst 6368 252 5 6369 6550
mp 5689 1200 6551
intro 6552
mp 6282 6353 6553
intro 6554
dne 6555
intro 6556
intro 6557
gen 6558
gen 6559
mp 6042 6280 6560
intro 6561
intro 6562
mp 6064 1200 1200
intro 6564
intro 6565
mp 6066 1200 6566
intro 6567
dne 6568
mp 6064 6563 6569
intro 6570
mp 6060 1200 1200
intro 6572
intro 6573
mp 6066 1200 6574
intro 6575
dne 6576
mp 6060 6571 6577
intro 6578
mp 6067 6579 1200
mp 6279 1200 6580
intro 6581
gen 6582
mp 6069 6272 6583
intro 6584
dne 6585
mp 6045 1200 6586
intro 6587
gen 6588
mp 6021 6038 6589
intro 6590
dne 6591
mp 6019 1200 6592
intro 6593
gen 6594
mp 5932 6008 6595
intro 6596
dne 6597
intro 6598
= 25 168
imp 6600 89
all 6601
imp 6602 89
imp 186 108
imp 6603 6604
spec 124 193 6214
spec 6605 17 6606
spec 102 1 1200
mp 102 6607 6608
mp 480 6609 1200
mp 337 6599 6610
intro 6611
intro 6612
gen 6613
mp 5956 6007 6614
mp 5935 5943 6615
intro 6616
intro 6617
intro 6618
gen 6619
gen 6620
gen 6621
gen 6622
mp 721 5922 6623
intro 6624
+ 527 5
= 6626 252
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 673 6631
imp 6632 89
+ 527 17
= 6634 252
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 517 6639
imp 6640 89
= 722 6047
imp 6642 89
all 6643
imp 6644 89
* 6047 1
+ 6646 112
= 6647 569
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6645 6652
imp 6653 89
= 7 6047
imp 6655 89
all 6656
imp 6657 89
+ 6646 5
= 6659 569
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 3153
imp 6654 6667
* 6082 1
+ 6669 17
= 6670 576
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6086 6675
imp 6676 89
= 7 6082
imp 6678 89
all 6679
imp 6680 89
+ 6669 5
= 6682 576
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6681 6687
imp 6688 89
imp 6689 104
imp 6677 6690
all 6691
= 644 747
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 643 6697
imp 6698 89
= 362 747
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 360 6704
imp 6705 89
imp 6706 104
imp 6699 6707
all 6708
all 6709
spec 663 127 1200
spec 6710 237 6711
spec 6692 5 6712
spec 6668 1 6713
+ 6052 5
= 569 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6658 6720
imp 6721 89
imp 6722 6666
* 571 1
+ 6724 5
= 6725 576
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 575 6730
imp 6731 89
imp 585 6732
all 6733
= 747 244
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 242 6739
imp 6740 89
= 376 747
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 242 6746
imp 6747 89
imp 6741 6748
all 6749
all 6750
spec 668 127 1200
spec 6751 112 6752
spec 6734 17 6753
spec 6723 5 6754
mp 526 6755 1200
mp 6641 6714 6756
spec 6723 1 6754
mp 681 6758 1200
mp 6633 6757 6759
intro 6760
intro 6761
gen 6762
gen 6763
gen 6764
gen 6765
gen 6766
mp 688 6625 6767
intro 6768
mp 242 1200 1200
intro 6770
intro 6771
mp 250 1200 6772
intro 6773
dne 6774
mp 242 1200 6775
mp 248 1200 1200
intro 6777
intro 6778
mp 250 1200 6779
intro 6780
dne 6781
spec 6636 1 1200
* 485 5
+ 6784 17
= 6785 1
= 1 252
refl 127
law 6788
subst 6787 127 244 1200 6789
= 6785 42
= 527 518
spec 66 238 1200
spec 6792 1 6793
refl 376
law 6795
subst 6791 375 243 6794 6796
subst 6786 244 127 6790 6797
mp 377 6783 6798
intro 6799
mp 6638 1200 6800
intro 6801
gen 6802
mp 247 6782 6803
intro 6804
dne 6805
mp 380 6776 6806
intro 6807
intro 6808
gen 6809
gen 6810
gen 6811
gen 6812
mp 669 6769 6813
intro 6814
imp 630 89
all 6816
+ 625 17
= 626 6818
= 1369 2010
= 127 112
imp 6820 6821
= 2169 13
= 252 5
imp 6823 6824
all 6825
spec 46 112 1200
spec 6826 17 6827
spec 6822 625 6828
+ 3529 127
= 6830 1
= 569 1
* 620 1
+ 6833 112
+ 3529 112
= 6834 6835
imp 337 3153
imp 121 6837
spec 214 5 1200
spec 6838 1 6839
= 722 620
imp 6841 89
all 6842
imp 6843 89
= 619 846
imp 6845 89
all 6846
imp 6847 89
+ 1002 112
= 6849 569
+ 6833 127
= 6851 569
imp 6852 204
imp 6850 6853
imp 6848 6854
= 1265 1071
imp 6856 89
all 6857
imp 6858 89
+ 1827 127
= 6860 576
* 846 1
+ 6862 252
= 6863 576
imp 6864 204
imp 6861 6865
imp 6859 6866
all 6867
= 1278 1854
imp 6869 89
all 6870
imp 6871 89
+ 1900 252
= 6873 747
* 1071 1
+ 6875 17
= 6876 747
imp 6877 204
imp 6874 6878
imp 6872 6879
all 6880
all 6881
= 619 1927
imp 6883 89
all 6884
imp 6885 89
+ 3264 112
= 6887 780
* 1854 1
+ 6889 17
= 6890 780
imp 6891 204
imp 6888 6892
imp 6886 6893
all 6894
all 6895
all 6896
= 626 2883
= 629 2883
imp 6899 204
imp 6898 6900
imp 624 6901
all 6902
all 6903
all 6904
all 6905
spec 638 252 1200
spec 6906 127 6907
spec 6897 17 6908
spec 6882 112 6909
spec 6868 1 6910
spec 6855 5 6911
mp 6844 6912 1200
mp 630 6913 1200
mp 627 6914 1200
mp 108 6840 6915
= 1265 846
imp 6917 89
all 6918
imp 6919 89
= 6830 569
= 6834 569
imp 6922 337
imp 6921 6923
imp 6920 6924
= 1278 1071
imp 6926 89
all 6927
imp 6928 89
+ 1827 252
= 6930 576
+ 6862 127
= 6932 576
imp 6933 204
imp 6931 6934
imp 6929 6935
all 6936
= 4939 1854
imp 6938 89
all 6939
imp 6940 89
+ 1900 569
= 6942 747
imp 6943 6878
imp 6941 6944
all 6945
all 6946
spec 6897 112 6908
spec 6947 17 6948
spec 6937 5 6949
spec 6925 1 6950
mp 624 6951 1200
mp 627 6952 1200
mp 630 6953 1200
mp 204 6916 6954
subst 2636 5 1 6955 2717
subst 3154 1 5 6956 3174
refl 6818
law 6958
subst 6836 5 1 6957 6959
= 1 6849
refl 629
law 6962
subst 6961 629 252 1200 6963
subst 6832 629 6818 6960 6964
subst 6831 252 6818 6965 1200
mp 6819 6829 6966
mp 3356 1200 6967
intro 6968
gen 6969
mp 6817 1200 6970
intro 6971
dne 6972
mp 37 1200 6973
intro 6974
gen 6975
mp 647 1200 6976
intro 6977
dne 6978
intro 6979
mp 655 1200 1200
intro 6981
intro 6982
mp 657 1200 6983
intro 6984
dne 6985
mp 655 6980 6986
intro 6987
mp 360 1200 1200
intro 6989
intro 6990
mp 657 1200 6991
intro 6992
dne 6993
mp 360 6988 6994
intro 6995
mp 658 6996 1200
intro 6997
mp 648 1200 1200
intro 6999
intro 7000
mp 650 1200 7001
intro 7002
dne 7003
mp 648 6998 7004
intro 7005
mp 643 1200 1200
intro 7007
intro 7008
mp 650 1200 7009
intro 7010
dne 7011
mp 643 7006 7012
intro 7013
mp 651 7014 1200
intro 7015
intro 7016
gen 7017
gen 7018
gen 7019
gen 7020
mp 664 6815 7021
intro 7022
s 6830
+ 7024 1
= 7025 6830
imp 7026 89
all 7027
imp 7028 89
spec 181 626 1200
+ 6849 1
= 7031 6830
imp 7032 89
all 7033
imp 7034 89
= 7025 6849
imp 7036 89
all 7037
imp 7038 89
+ 3887 252
s 7040
+ 7041 1
* 846 17
+ 7043 127
= 7042 7044
imp 7045 89
all 7046
imp 7047 89
+ 7044 1
= 7049 5
imp 7050 89
all 7051
imp 7052 89
= 7042 5
imp 7054 89
all 7055
imp 7056 89
imp 7053 7057
imp 7048 7058
* 1071 127
+ 7060 569
s 7061
+ 7062 1
= 7063 17
imp 7064 89
all 7065
imp 7066 89
= 7063 5
imp 7068 89
all 7069
imp 7070 89
imp 108 7071
imp 7067 7072
all 7073
s 626
spec 125 7075 1200
spec 7074 629 7076
spec 7059 626 7077
+ 3529 620
+ 7079 1
= 7080 6849
imp 7081 89
all 7082
imp 7083 89
= 7025 7079
imp 7085 89
all 7086
imp 7087 89
+ 3887 846
= 7042 7089
imp 7090 89
all 7091
imp 7092 89
+ 7089 1
= 7094 5
imp 7095 89
all 7096
imp 7097 89
imp 7098 7057
imp 7093 7099
+ 625 618
spec 7074 7101 7076
spec 7100 629 7102
+ 3529 618
+ 7104 1
= 7105 7079
imp 7106 89
all 7107
imp 7108 89
= 7025 7104
imp 7110 89
all 7111
imp 7112 89
+ 3887 620
= 7042 7114
imp 7115 89
all 7116
imp 7117 89
+ 7114 1
= 7119 5
imp 7120 89
all 7121
imp 7122 89
imp 7123 7057
imp 7118 7124
+ 625 356
spec 7074 7126 7076
spec 7125 7101 7127
= 7075 7126
= 7024 1
imp 7130 7057
spec 110 7075 1200
spec 7131 7126 7132
= 1 7104
addS 625 112
law 7135
refl 7126
law 7137
subst 7134 7126 7075 7136 7138
mp 7129 7133 7139
mp 7113 7128 7140
+ 3529 1
= 7142 3529
imp 7143 89
all 7144
imp 7145 89
+ 3887 1
= 7147 3887
imp 7148 89
all 7149
imp 7150 89
+ 3887 5
= 7119 7152
imp 7153 89
all 7154
imp 7155 89
imp 2569 7156
imp 7151 7157
+ 7060 1
= 7159 7060
imp 7160 89
all 7161
imp 7162 89
+ 7060 17
+ 7164 1
+ 7060 5
= 7165 7166
imp 7167 89
all 7168
imp 7169 89
imp 108 7170
imp 7163 7171
all 7172
+ 5053 1
= 7174 112
imp 7175 89
all 7176
imp 7177 89
+ 5053 17
+ 7179 1
= 7180 135
imp 7181 89
all 7182
imp 7183 89
imp 108 7184
imp 7178 7185
all 7186
all 7187
spec 144 625 1200
spec 7188 625 7189
spec 7173 356 7190
spec 7158 618 7191
spec 92 625 1200
mp 7146 7192 7193
mp 624 7194 1200
mp 7109 7141 7195
mp 7088 7103 7196
+ 1002 1
= 7198 6849
imp 7199 89
all 7200
imp 7201 89
= 7080 1002
imp 7203 89
all 7204
imp 7205 89
= 7094 7043
imp 7207 89
all 7208
imp 7209 89
+ 7043 1
= 7211 5
imp 7212 89
all 7213
imp 7214 89
imp 7215 7098
imp 7210 7216
+ 7060 1071
+ 7218 1
= 7219 17
imp 7220 89
all 7221
imp 7222 89
= 7219 5
imp 7224 89
all 7225
imp 7226 89
imp 108 7227
imp 7223 7228
all 7229
spec 125 7101 1200
spec 7230 628 7231
spec 7217 629 7232
* 620 168
+ 7234 1
= 7235 1002
imp 7236 89
all 7237
imp 7238 89
= 7080 7234
imp 7240 89
all 7241
imp 7242 89
* 846 356
= 7094 7244
imp 7245 89
all 7246
imp 7247 89
+ 7244 1
= 7249 5
imp 7250 89
all 7251
imp 7252 89
imp 7253 7098
imp 7248 7254
* 618 6
spec 7230 7256 7231
spec 7255 628 7257
= 7101 7256
= 7079 1
imp 7260 7098
spec 110 7101 1200
spec 7261 7256 7262
= 1 7234
mulS 618 5
law 7265
refl 7256
law 7267
subst 7264 7256 7101 7266 7268
mp 7259 7263 7269
mp 7243 7258 7270
= 7249 1827
imp 7272 89
all 7273
imp 7274 89
imp 1148 7275
imp 3886 7276
= 4939 1071
imp 7278 89
all 7279
imp 7280 89
* 1071 17
+ 7282 1
= 7283 1900
imp 7284 89
all 7285
imp 7286 89
imp 108 7287
imp 7281 7288
all 7289
= 4952 112
imp 7291 89
all 7292
imp 7293 89
* 1854 17
+ 7295 1
= 7296 148
imp 7297 89
all 7298
imp 7299 89
imp 108 7300
imp 7294 7301
all 7302
all 7303
spec 157 618 1200
spec 7304 618 7305
spec 7290 6 7306
spec 7277 1 7307
mp 3882 7308 3920
mp 186 7309 1200
mp 7239 7271 7310
mp 7206 7233 7311
= 629 629
spec 7200 17 1200
mp 7313 7314 6963
intro 7315
mp 7202 7312 7316
mp 7084 7197 7317
mp 7039 7078 7318
= 629 626
= 6849 1
imp 7321 7053
spec 110 629 1200
spec 7322 626 7323
= 1 6830
refl 626
law 7326
subst 7325 626 252 1200 7327
subst 7321 252 626 7328 1200
mp 7320 7324 7329
mp 7035 7319 7330
mp 7029 7030 7331
intro 7332
imp 204 89
spec 616 1 1200
spec 615 5 7335
mp 7334 7336 1200
mp 186 7333 7337
intro 7338
dne 7339
intro 7340
intro 7341
intro 7342
gen 7343
gen 7344
gen 7345
gen 7346
gen 7347
gen 7348
mp 639 7023 7349
intro 7350
imp 3154 89
spec 210 1 1200
spec 209 5 7353
imp 345 337
spec 206 5 1200
spec 7355 1 7356
mp 200 7357 1200
mp 204 7354 7358
imp 3153 121
spec 110 5 1200
spec 7360 1 7361
subst 3154 1 5 1200 3174
mp 104 7362 7363
mp 108 1200 7364
intro 7365
mp 7352 7359 7366
intro 7367
gen 7368
gen 7369
mp 617 7351 7370
intro 7371
+ 5 243
= 7373 127
spec 6209 243 1200
* 5 485
+ 17 7376
= 7377 1
= 25 42
spec 15 5 1200
spec 7379 243 7380
subst 7378 244 127 6790 7381
mp 7374 7375 7382
intro 7383
mp 6211 1200 7384
intro 7385
gen 7386
mp 247 6782 7387
intro 7388
dne 7389
intro 7390
gen 7391
gen 7392
gen 7393
gen 7394
mp 614 7372 7395
intro 7396
= 7 127
imp 7398 89
all 7399
imp 7400 89
* 6 252
s 7402
* 7403 1
* 6047 17
s 7405
= 7404 7406
imp 7407 89
all 7408
imp 7409 89
imp 7401 7410
all 7411
imp 7412 89
all 7413
imp 204 425
imp 302 7415
all 7416
* 6 569
s 7418
* 7419 1
* 4643 17
s 7421
= 7420 7422
imp 7423 89
all 7424
imp 7425 89
imp 480 7426
all 7427
imp 7428 89
all 7429
imp 7430 89
imp 7417 7431
imp 417 7432
spec 499 17 1200
spec 7433 5 7434
mp 550 7435 1200
mp 557 7436 1200
+ 6052 112
= 5 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 6645 7443
imp 7444 89
imp 756 5689
imp 740 7446
all 7447
all 7448
imp 7449 89
imp 7445 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
s 6784
* 484 252
+ 7457 17
* 7456 7458
+ 252 7459
= 7460 519
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 517 7465
imp 7466 89
* 6082 112
s 7468
* 6081 576
+ 7470 127
* 7469 7471
+ 576 7472
= 7473 578
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 575 7478
imp 7479 89
imp 585 7480
imp 568 7481
all 7482
all 7483
imp 7484 89
imp 7467 7485
imp 7486 89
s 375
* 237 127
+ 7489 5
* 7488 7490
+ 127 7491
spec 7453 7492 1200
= 25 484
imp 7494 89
all 7495
imp 7496 89
imp 121 4878
spec 175 5 1200
spec 7498 237 7499
= 128 484
imp 7501 89
all 7502
imp 7503 89
= 25 127
imp 7505 89
all 7506
imp 7507 89
= 113 252
imp 7509 89
all 7510
imp 7511 89
imp 5482 121
imp 7512 7513
= 128 17
imp 7515 89
all 7516
imp 7517 89
imp 108 692
imp 7518 7519
all 7520
spec 125 5 1200
spec 7521 112 7522
spec 7514 237 7523
mp 7508 7524 1200
+ 1413 1
= 7526 484
imp 7527 89
all 7528
imp 7529 89
= 128 1413
imp 7531 89
all 7532
imp 7533 89
* 51 252
= 1358 7535
imp 7536 89
all 7537
imp 7538 89
+ 7535 1
= 7540 5
imp 7541 89
all 7542
imp 7543 89
imp 7544 5482
imp 7539 7545
= 2329 17
imp 7547 89
all 7548
imp 7549 89
imp 108 2333
imp 7550 7551
all 7552
spec 125 112 1200
spec 7553 1411 7554
spec 7546 237 7555
= 112 1411
imp 3357 5482
spec 110 112 1200
spec 7558 1411 7559
= 1 1413
refl 1411
law 7562
subst 7561 1411 112 1419 7563
mp 7557 7560 7564
mp 7534 7556 7565
= 128 127
imp 7567 89
all 7568
imp 7569 89
= 289 356
imp 7571 89
all 7572
imp 7573 89
= 289 618
imp 7575 89
all 7576
imp 7577 89
= 7540 625
imp 7579 89
all 7580
imp 7581 89
imp 5482 7582
imp 7578 7583
= 289 620
imp 7585 89
all 7586
imp 7587 89
+ 3615 1
= 7589 1002
imp 7590 89
all 7591
imp 7592 89
imp 108 7593
imp 7588 7594
all 7595
= 7589 148
imp 7597 89
all 7598
imp 7599 89
imp 108 7600
imp 550 7601
all 7602
all 7603
spec 157 51 1200
spec 7604 168 7605
spec 7596 112 7606
spec 7584 112 7607
spec 293 17 1200
mp 7574 7608 7609
spec 92 112 1200
mp 7570 7610 7611
mp 7530 7566 7612
mp 7504 7525 7613
mp 7497 7500 7614
mp 517 1200 7615
* 1 7490
+ 7617 127
* 7618 238
+ 7619 5
= 7492 7620
spec 7462 7618 1200
s 527
* 7623 7458
+ 252 7624
* 1 7458
+ 7626 252
* 7627 485
+ 7628 17
= 7625 7629
s 6646
* 6046 569
+ 7632 5
* 7631 7633
+ 569 7634
* 1 7633
+ 7636 569
* 7637 6047
+ 7638 5
= 7635 7639
all 7640
s 6669
* 6081 17
+ 7643 5
* 7642 7644
+ 17 7645
* 1 7644
+ 7647 17
* 7648 6082
+ 7649 5
= 7646 7650
all 7651
all 7652
spec 512 237 1200
spec 7653 127 7654
spec 7641 5 7655
spec 7630 1 7656
mp 7621 7622 7657
intro 7658
mp 7464 7616 7659
intro 7660
mp 7467 1200 7661
= 6724 7472
imp 7663 89
all 7664
imp 7665 89
* 5215 1
= 7667 5
imp 7668 89
all 7669
imp 7670 89
+ 747 5
= 7672 5252
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 5251 7677
imp 7678 89
imp 7671 7679
imp 5259 7680
+ 7632 112
* 7406 7682
= 169 5261
imp 7684 89
all 7685
imp 7686 89
+ 5266 17
= 780 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7687 7693
imp 7694 89
* 5261 1
= 7696 5
imp 7697 89
all 7698
imp 7699 89
+ 780 5
= 7701 7688
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7687 7706
imp 7707 89
imp 7700 7708
imp 7695 7709
all 7710
= 169 5814
imp 7712 89
all 7713
imp 7714 89
+ 5819 17
= 2883 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
* 5814 1
= 7724 5
imp 7725 89
all 7726
imp 7727 89
+ 2883 5
= 7729 7716
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7715 7734
imp 7735 89
imp 7728 7736
imp 7723 7737
all 7738
all 7739
= 2941 519
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 517 7745
imp 7746 89
+ 2941 5
= 7748 519
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 517 7753
imp 7754 89
imp 531 7755
imp 7747 7756
all 7757
all 7758
all 7759
spec 545 569 1200
spec 7760 252 7761
spec 7740 5 7762
spec 7711 1 7763
spec 7681 7683 7764
mp 585 7765 1200
= 6724 7469
imp 7767 89
all 7768
imp 7769 89
* 846 576
s 7771
* 7772 127
s 7773
= 7667 7774
imp 7775 89
all 7776
imp 7777 89
* 7774 5
= 7667 7779
imp 7780 89
all 7781
imp 7782 89
imp 7778 7783
= 7696 17
imp 7785 89
all 7786
imp 7787 89
= 7696 69
imp 7789 89
all 7790
imp 7791 89
imp 7788 7792
all 7793
spec 322 7403 1200
spec 7794 7406 7795
spec 7784 7682 7796
= 7 569
imp 7798 89
all 7799
imp 7800 89
* 6 576
s 7802
* 7803 1
= 7804 7774
imp 7805 89
all 7806
imp 7807 89
imp 7801 7808
spec 7809 5 1200
mp 568 7810 1200
mp 7770 7797 7811
mp 7666 7766 7812
intro 7813
intro 7814
gen 7815
gen 7816
mp 7484 7662 7817
intro 7818
mp 7487 7493 7819
intro 7820
mp 7455 1200 7821
intro 7822
gen 7823
mp 7414 7437 7824
intro 7825
dne 7826
intro 7827
intro 7828
intro 7829
gen 7830
gen 7831
gen 7832
gen 7833
mp 609 7397 7834
intro 7835
mp 517 1200 1200
intro 7837
intro 7838
mp 525 1200 7839
intro 7840
dne 7841
mp 517 1200 7842
mp 523 1200 1200
intro 7844
intro 7845
mp 525 1200 7846
intro 7847
dne 7848
+ 569 17
= 7850 7438
imp 7851 89
all 7852
imp 7853 89
= 6646 17
imp 7855 89
all 7856
+ 576 112
+ 6087 127
= 7858 7859
imp 7860 89
all 7861
imp 7862 89
* 8 6047
+ 7864 112
= 7850 7865
spec 7861 8 1200
* 18 6082
+ 7868 127
= 2010 7869
* 5 6047
+ 7871 112
= 1 576
refl 569
law 7874
subst 7873 569 7872 1200 7875
* 17 6082
+ 7877 127
+ 7878 1
= 7879 7869
* 6082 5
= 1 7881
refl 6646
law 7883
subst 7882 6646 17 1200 7884
subst 3360 17 6646 7885 3368
+ 7878 7881
= 7887 1
* 127 252
* 1 7889
* 5 7889
+ 253 112
+ 7891 7892
+ 5 7893
+ 3217 7894
+ 7890 7895
+ 1 7896
= 1 7869
= 7869 1
+ 7891 253
+ 5 7900
+ 3217 7901
+ 7890 7902
+ 1 7903
+ 7904 112
* 252 569
* 5 7906
* 17 7906
+ 7908 3358
+ 17 7909
+ 908 7910
+ 7907 7911
+ 5 7912
+ 7913 127
= 7914 1
+ 7903 112
+ 1 7916
+ 7912 127
+ 5 7918
= 7919 8
= 7918 1
+ 7902 112
+ 7890 7922
+ 7911 127
+ 7907 7924
+ 7907 1
= 7925 7926
= 7924 1
+ 7901 112
+ 3217 7929
+ 7910 127
+ 908 7931
+ 908 1
= 7932 7933
= 7931 1
+ 7900 112
+ 5 7936
+ 7909 127
+ 17 7938
= 7939 25
+ 7909 1
+ 3358 1
+ 7908 7942
= 7941 7943
* 569 576
* 112 7945
+ 7946 5
+ 7947 1
+ 7946 8
= 7948 7949
all 7950
spec 23 7891 1200
spec 7951 253 7952
spec 7944 112 7953
refl 7937
law 7955
subst 7940 7936 7893 7954 7956
+ 7910 1
+ 17 7941
= 7958 7959
+ 112 8
= 159 7961
all 7962
spec 23 5 1200
spec 7963 7900 7964
spec 7960 112 7965
subst 7935 7937 7894 7957 7966
refl 7930
law 7968
subst 7934 7929 7894 7967 7969
+ 7911 1
+ 908 7958
= 7971 7972
* 17 576
+ 7974 5
+ 7975 1
+ 7974 8
= 7976 7977
all 7978
spec 23 3217 1200
spec 7979 7901 7980
spec 7973 112 7981
subst 7928 7930 7895 7970 7982
refl 7923
law 7984
subst 7927 7922 7895 7983 7985
+ 7912 1
+ 7907 7971
= 7987 7988
* 17 7945
+ 7990 5
+ 7991 1
+ 7990 8
= 7992 7993
all 7994
spec 23 7890 1200
spec 7995 7902 7996
spec 7989 112 7997
subst 7921 7923 7896 7986 7998
refl 7917
law 8000
subst 7920 7916 7896 7999 8001
+ 7913 1
+ 5 7987
= 8003 8004
spec 23 1 1200
spec 22 7903 8006
spec 8005 112 8007
subst 7915 7917 7897 8002 8008
= 7869 1369
= 7868 1
+ 7889 252
+ 51 8012
* 13 8013
+ 5 17
+ 7906 569
+ 51 8016
* 8015 8017
= 8018 1
+ 7890 3217
+ 1 8020
+ 8021 7901
+ 7907 908
+ 5 8023
+ 8024 7910
= 8025 1
+ 8020 7901
+ 1 8027
+ 8023 7910
+ 5 8029
= 8030 8
+ 8023 1
+ 7907 7933
= 8032 8033
spec 7995 3217 7996
spec 8034 7901 8035
refl 8028
law 8037
subst 8031 8027 7903 8036 8038
+ 8024 1
+ 5 8032
= 8040 8041
spec 22 8020 8006
spec 8042 7901 8043
subst 8026 8028 7904 8039 8044
* 1 8013
* 5 8013
+ 8046 8047
* 5 8017
* 17 8017
+ 8049 8050
= 8051 1
+ 8021 8047
+ 8024 8050
= 8054 8040
= 8050 1
* 5 8012
+ 2725 8057
* 17 51
* 17 8016
+ 8059 8060
= 8061 1
+ 5 8057
+ 17 8060
= 8064 25
+ 7906 1
* 17 8066
+ 7908 70
= 8067 8068
* 112 8
+ 148 311
= 8070 8071
all 8072
spec 74 5 1200
spec 8073 7889 8074
spec 8069 252 8075
refl 8063
law 8077
subst 8065 8057 7900 8076 8078
+ 1 8060
= 8061 8080
spec 53 5 1200
refl 8058
law 8083
subst 8081 2725 5 8082 8084
subst 8062 8063 7901 8079 8085
* 17 289
+ 8059 70
= 8087 8088
spec 8073 51 8074
spec 8089 8012 8090
subst 8056 8058 7901 8086 8091
refl 8053
law 8093
subst 8055 8047 7901 8092 8094
+ 1 8050
= 8051 8096
= 8049 1
* 1 8012
+ 52 8099
* 5 8016
+ 2725 8101
= 8102 1
+ 1 8099
+ 5 8101
= 8105 8
* 5 8066
+ 7907 59
= 8107 8108
spec 73 7889 2744
spec 8109 252 8110
refl 8104
law 8112
subst 8106 8099 8020 8111 8113
+ 1 8101
= 8102 8115
refl 8100
law 8117
subst 8116 52 1 2731 8118
subst 8103 8104 8021 8114 8119
spec 2743 8012 2745
subst 8098 8100 8021 8120 8121
refl 8048
law 8123
subst 8097 8046 8021 8122 8124
subst 8052 8053 8022 8095 8125
* 8015 1
+ 59 70
= 8127 8128
spec 80 1 1200
spec 79 5 8130
spec 8129 8013 8131
subst 8019 8048 8022 8126 8132
subst 8019 8022 7904 8045 8133
* 13 6047
* 8015 6082
= 8136 8127
= 6082 1
+ 8012 51
+ 8016 51
= 8140 1
+ 7889 2147
+ 7906 289
+ 51 8066
= 8143 8144
+ 7945 8
+ 7945 1
+ 5 8147
= 8146 8148
all 8149
spec 34 7889 1200
spec 8150 51 8151
spec 8145 252 8152
+ 7889 1209
+ 7906 1151
= 8155 8066
+ 1 569
= 2329 8157
spec 15 252 1200
spec 8158 51 8159
refl 8154
law 8161
subst 8156 1209 2147 8160 8162
+ 8016 1
+ 7906 2329
= 8164 8165
+ 7945 5
+ 8167 1
= 8168 8146
all 8169
spec 23 7889 1200
spec 8170 252 8171
spec 8166 51 8172
subst 8141 8154 8142 8163 8173
subst 8141 8142 8013 8153 8174
s 8012
= 1 8140
+ 8012 0
s 8178
+ 8016 0
s 8180
= 8181 193
add0 8012
law 8183
refl 8179
law 8185
subst 8182 8178 8012 8184 8186
addS 8012 0
law 8188
subst 8141 8179 8176 8187 8189
refl 8139
law 8191
subst 8177 8139 8176 8190 8192
= 6082 193
= 6081 1
* 2145 252
* 2147 569
= 8197 1
+ 252 7889
spec 8158 7889 8159
+ 7535 7889
* 51 569
+ 8202 7906
+ 1 7906
= 8203 8204
spec 56 252 1200
refl 8201
law 8207
subst 8205 7535 252 8206 8208
* 2147 1
+ 55 1497
= 8210 8211
spec 1436 127 1437
spec 8212 252 8213
subst 8198 8201 8199 8209 8214
subst 8198 8199 8012 8200 8215
= 6081 3237
refl 6046
law 8218
subst 8217 618 2145 2191 8219
subst 8195 8196 8012 8216 8220
refl 6047
law 8222
subst 8194 6046 8012 8221 8223
subst 8138 8176 8139 8193 8224
subst 8138 8139 8013 8175 8225
refl 8135
law 8227
subst 8137 6047 8013 8226 8228
= 7868 6087
spec 7379 1 7380
refl 7864
law 8232
subst 8230 8 13 8231 8233
subst 8011 8135 8014 8229 8234
subst 8011 8014 7904 8134 8235
refl 7865
law 8237
subst 8010 7864 7904 8236 8238
subst 7899 7905 7897 8009 8239
subst 7898 7865 7897 8240 8238
+ 7894 8021
+ 3358 127
+ 7908 8243
+ 17 8244
+ 8245 8024
= 8246 1
+ 3217 7893
+ 7890 8248
+ 1 8249
+ 5 8250
+ 908 8244
+ 7907 8252
+ 5 8253
+ 17 8254
= 8255 1
+ 5 8249
+ 1 8257
+ 17 8253
+ 5 8259
= 8260 8
= 8259 1
+ 5 8248
+ 7890 8263
+ 17 8252
+ 7907 8265
= 8266 7926
+ 17 7933
+ 908 25
= 8268 8269
+ 5 113
= 7961 8271
all 8272
spec 34 5 1200
spec 8273 3217 8274
spec 8270 7893 8275
refl 8264
law 8277
subst 8267 8263 7895 8276 8278
+ 17 7926
+ 7907 25
= 8280 8281
spec 8273 7890 8274
spec 8282 8248 8283
subst 8262 8264 7896 8279 8284
refl 8258
law 8286
subst 8261 8257 7896 8285 8287
spec 8273 1 8274
spec 32 8249 8289
subst 8256 8258 7897 8288 8290
+ 7893 8021
+ 5 8292
+ 8244 8024
+ 17 8294
= 8295 25
= 8294 1
+ 3217 7892
+ 7890 8298
+ 1 8299
+ 7891 8300
+ 908 8243
+ 7907 8302
+ 5 8303
+ 7908 8304
= 8305 1
+ 7891 8299
+ 1 8307
+ 7908 8303
+ 5 8309
= 8310 8
= 8309 1
+ 7891 8298
+ 7890 8313
+ 7908 8302
+ 7907 8315
= 8316 7926
+ 7908 7933
+ 7908 1
+ 908 8319
= 8318 8320
+ 7946 1
+ 5 8322
= 7949 8323
all 8324
spec 34 7891 1200
spec 8325 3217 8326
spec 8321 7892 8327
refl 8314
law 8329
subst 8317 8313 8248 8328 8330
+ 7908 7926
+ 7907 8319
= 8332 8333
spec 8325 7890 8326
spec 8334 8298 8335
subst 8312 8314 8249 8331 8336
refl 8308
law 8338
subst 8311 8307 8249 8337 8339
+ 7908 8
+ 5 8319
= 8341 8342
spec 8325 1 8326
spec 8343 8299 8344
subst 8306 8308 8250 8340 8345
+ 7892 8021
+ 7891 8347
+ 8243 8024
+ 7908 8349
= 8350 8319
= 8349 1
+ 3217 112
+ 7890 8353
+ 1 8354
+ 253 8355
+ 908 127
+ 7907 8357
+ 5 8358
+ 3358 8359
= 8360 1
+ 253 8354
+ 1 8362
+ 3358 8358
+ 5 8364
= 8365 8
= 8364 1
+ 253 8353
+ 7890 8368
+ 3358 8357
+ 7907 8370
= 8371 7926
+ 3358 7933
+ 908 7942
= 8373 8374
+ 3006 8
+ 3006 1
+ 5 8377
= 8376 8378
all 8379
spec 34 253 1200
spec 8380 3217 8381
spec 8375 112 8382
refl 8369
law 8384
subst 8372 8368 8298 8383 8385
+ 3358 7926
+ 7907 7942
= 8387 8388
spec 8380 7890 8381
spec 8389 8353 8390
subst 8367 8369 8299 8386 8391
refl 8363
law 8393
subst 8366 8362 8299 8392 8394
+ 3358 8
+ 5 7942
= 8396 8397
spec 8380 1 8381
spec 8398 8354 8399
subst 8361 8363 8300 8395 8400
+ 112 8021
+ 253 8402
+ 127 8024
+ 3358 8404
= 8405 7942
= 8404 1
+ 112 8020
+ 1 8408
+ 127 8023
+ 5 8410
= 8411 8
= 8410 1
+ 112 3217
+ 7890 8414
+ 127 908
+ 7907 8416
= 8417 7926
spec 1370 3217 1371
refl 8415
law 8420
subst 8418 8414 8353 8419 8421
+ 127 7926
+ 7907 128
= 8423 8424
spec 1361 7890 1362
spec 8425 3217 8426
subst 8413 8415 8354 8422 8427
refl 8409
law 8429
subst 8412 8408 8354 8428 8430
+ 127 8
+ 5 128
= 8432 8433
spec 1361 1 1362
spec 8434 8020 8435
subst 8407 8409 8355 8431 8436
refl 8403
law 8438
subst 8406 8402 8355 8437 8439
+ 8243 1
+ 3358 128
= 8441 8442
+ 3006 5
+ 8444 1
= 8445 8376
all 8446
spec 23 253 1200
spec 8447 112 8448
spec 8443 8021 8449
subst 8352 8403 8356 8440 8450
subst 8352 8356 8300 8401 8451
refl 8348
law 8453
subst 8351 8347 8300 8452 8454
+ 8244 1
+ 7908 8441
= 8456 8457
spec 7951 7892 7952
spec 8458 8021 8459
subst 8297 8348 8301 8455 8460
subst 8297 8301 8250 8346 8461
refl 8293
law 8463
subst 8296 8292 8250 8462 8464
+ 8245 1
+ 17 8456
= 8466 8467
spec 7963 7893 7964
spec 8468 8021 8469
subst 8247 8293 8251 8465 8470
subst 8247 8251 7897 8291 8471
+ 7894 6646
+ 8245 7881
= 8474 8466
= 7881 1
* 8013 1
* 8017 5
= 8478 1
* 8012 1
+ 55 8480
* 8016 5
+ 218 8482
= 8483 1
+ 1 8480
+ 5 8482
= 8486 8
= 8482 1
* 7889 1
+ 8489 1497
* 7906 5
+ 8491 1271
= 8492 1
+ 7890 1497
+ 7907 1271
= 8495 7926
* 569 1
= 8497 3237
spec 66 252 1200
spec 8498 1 8499
refl 8494
law 8501
subst 8496 1497 3217 8500 8502
+ 1 1271
= 8492 8504
= 8491 1
* 127 3217
* 252 908
= 8508 1
* 1441 252
* 253 1
* 5 1497
= 8511 8512
spec 86 1 1200
spec 85 127 8514
spec 8513 252 8515
* 1493 252
* 1258 569
= 8518 3237
= 1497 3217
spec 66 127 1200
spec 8520 1 8521
refl 8517
law 8523
subst 8519 1493 1441 8522 8524
= 1 8518
* 1258 1
* 252 59
= 8527 8528
* 1271 1
* 569 59
= 8530 8531
all 8532
spec 86 127 1200
spec 8533 1 8534
spec 8529 252 8535
subst 8526 8517 8507 8536 8524
subst 8509 8517 8510 8525 8537
subst 8509 8510 7890 8516 8538
* 127 1497
* 252 1271
= 8541 1497
refl 8540
law 8543
subst 8542 1497 3217 8500 8544
* 7906 1
* 252 8497
= 8546 8547
spec 8533 252 8534
spec 8548 1 8549
subst 8506 8540 8507 8545 8550
subst 8506 8507 7890 8539 8551
refl 8490
law 8553
subst 8505 8489 7890 8552 8554
subst 8493 8494 8020 8503 8555
* 8016 1
+ 8546 8497
= 8557 8558
* 8167 1
* 7945 1
+ 8561 59
= 8560 8562
all 8563
spec 80 7889 1200
spec 8564 252 8565
spec 8559 1 8566
subst 8488 8490 8020 8556 8567
refl 8485
law 8569
subst 8487 8480 8020 8568 8570
+ 1 8482
= 8483 8572
refl 8481
law 8574
subst 8573 55 1 2761 8575
subst 8484 8485 8021 8571 8576
* 8017 1
+ 55 8557
= 8578 8579
spec 1436 8012 1437
spec 8580 1 8581
subst 8479 8481 8021 8577 8582
= 7881 64
subst 8584 6047 8013 8226 7884
subst 8476 8477 8021 8583 8585
refl 8473
law 8587
subst 8475 6646 8021 8586 8588
+ 1 7881
= 7887 8590
= 7878 1
= 7878 1369
= 7877 1
= 7877 70
refl 7871
law 8596
subst 8595 6047 8013 8226 8597
subst 8594 8047 7901 8092 8598
refl 7872
law 8600
subst 8593 7871 7901 8599 8601
subst 8592 7929 7894 7967 8602
+ 7872 6646
refl 8604
law 8605
subst 8591 7872 7894 8603 8606
subst 7888 8473 8242 8589 8607
subst 7888 8242 7897 8472 8608
subst 7888 7897 7865 8241 8609
subst 7880 6646 17 7886 8610
subst 7870 7872 569 7876 8611
mp 7866 7867 8612
intro 8613
mp 7863 1200 8614
intro 8615
gen 8616
mp 7857 1200 8617
intro 8618
dne 8619
mp 7854 1200 8620
intro 8621
gen 8622
mp 522 7849 8623
intro 8624
dne 8625
mp 536 7843 8626
intro 8627
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
gen 8633
gen 8634
mp 546 7836 8635
intro 8636
* 127 112
+ 8638 17
* 723 8639
+ 112 8640
= 8641 1
* 1 1107
* 17 112
* 1 8644
* 112 112
* 17 8646
* 1 8647
+ 17 8644
+ 5 8649
+ 8648 8650
+ 8645 8651
+ 8643 8652
+ 64 8653
* 5 8639
+ 8655 112
* 8656 618
+ 8657 17
= 1 8658
= 8658 1
+ 8648 8649
+ 8645 8661
+ 8643 8662
+ 64 8663
+ 8664 5
* 5 17
* 5 4393
* 112 127
* 5 8668
* 127 127
* 112 8670
* 5 8671
+ 112 8668
+ 8672 8673
+ 8669 8674
+ 8667 8675
+ 8666 8676
+ 8677 17
= 8678 1
+ 8663 5
+ 64 8680
+ 8676 17
+ 8666 8682
+ 8666 1
= 8683 8684
= 8682 1
+ 8662 5
+ 8643 8687
+ 8675 17
+ 8667 8689
+ 8667 1
= 8690 8691
= 8689 1
+ 8661 5
+ 8645 8694
+ 8674 17
+ 8669 8696
+ 8669 1
= 8697 8698
= 8696 1
+ 8649 5
+ 8648 8701
+ 8673 17
+ 8672 8703
+ 8672 1
= 8704 8705
= 8703 1
+ 5 8644
+ 17 8708
+ 112 25
+ 17 113
= 8710 8711
all 8434
spec 34 17 1200
spec 8713 5 8714
spec 8712 8644 8715
+ 8644 5
+ 17 8717
+ 8668 17
+ 112 8719
= 8720 113
+ 8668 1
+ 1 8668
= 8722 8723
spec 15 8644 1200
spec 8724 5 8725
refl 8718
law 8727
subst 8721 8717 8708 8726 8728
+ 8673 1
+ 112 8722
= 8730 8731
+ 5557 1
= 8733 8432
all 8734
spec 23 17 1200
spec 8735 8644 8736
spec 8732 5 8737
subst 8707 8718 8709 8729 8738
subst 8707 8709 8650 8716 8739
refl 8702
law 8741
subst 8706 8701 8650 8740 8742
+ 8674 1
+ 8672 8730
= 8744 8745
* 252 252
* 127 8747
* 17 8748
+ 8749 5
+ 8750 1
+ 8749 8
= 8751 8752
all 8753
spec 23 8648 1200
spec 8754 8649 8755
spec 8746 5 8756
subst 8700 8702 8651 8743 8757
refl 8695
law 8759
subst 8699 8694 8651 8758 8760
+ 8675 1
+ 8669 8744
= 8762 8763
* 17 7889
+ 8765 5
+ 8766 1
+ 8765 8
= 8767 8768
all 8769
spec 23 8645 1200
spec 8770 8661 8771
spec 8764 5 8772
subst 8693 8695 8652 8761 8773
refl 8688
law 8775
subst 8692 8687 8652 8774 8776
+ 8676 1
+ 8667 8762
= 8778 8779
* 17 854
+ 8781 5
+ 8782 1
+ 8781 8
= 8783 8784
all 8785
spec 23 8643 1200
spec 8786 8662 8787
spec 8780 5 8788
subst 8686 8688 8653 8777 8789
refl 8681
law 8791
subst 8685 8680 8653 8790 8792
+ 8677 1
+ 8666 8778
= 8794 8795
+ 8717 1
+ 8644 8
= 8797 8798
all 8799
spec 23 64 1200
spec 8800 8663 8801
spec 8796 5 8802
subst 8679 8681 8654 8793 8803
= 8658 42
= 8657 1
+ 8645 17
+ 64 8807
* 8808 1352
+ 8669 112
+ 8666 8810
* 8811 2145
= 8812 1
+ 64 8643
+ 8814 8662
+ 8666 8667
+ 8816 1
+ 8666 8691
= 8817 8818
spec 8800 8643 8801
spec 8819 8662 8820
* 64 1352
* 8807 1352
+ 8822 8823
* 8666 2145
* 8810 2145
+ 8825 8826
= 8827 1
+ 8814 8823
+ 8816 8826
= 8830 8817
= 8826 1
+ 8645 8648
+ 8833 8649
+ 8669 8672
+ 8835 1
+ 8669 8705
= 8836 8837
spec 8770 8648 8771
spec 8838 8649 8839
* 8645 1352
* 17 1352
+ 8841 8842
* 8669 2145
* 112 2145
+ 8844 8845
= 8846 1
+ 8833 8842
+ 8835 8845
= 8849 8836
= 8845 1
+ 8059 8644
+ 1474 8668
= 8853 8723
spec 53 17 1200
refl 8852
law 8856
subst 8854 8059 17 8855 8857
* 112 289
+ 1474 311
= 8859 8860
* 127 8
+ 4171 1493
= 8862 8863
all 8864
spec 74 17 1200
spec 8865 51 8866
spec 8861 112 8867
subst 8851 8852 8649 8858 8868
refl 8848
law 8870
subst 8850 8842 8649 8869 8871
+ 1 8845
= 8846 8873
= 8844 1
* 8645 51
* 8645 112
+ 8876 8877
* 8669 51
* 8669 127
+ 8879 8880
= 8881 1
+ 8645 8877
+ 8669 8880
= 8884 8698
= 8880 1
* 8644 112
* 1 8887
* 8668 127
* 5 8889
= 8890 59
* 8668 1
* 112 1493
= 8892 8893
* 4171 1
* 127 59
= 8895 8896
all 8897
spec 86 17 1200
spec 8898 112 8899
spec 8894 112 8900
refl 8888
law 8902
subst 8891 8887 8647 8901 8903
* 8669 1
* 5 8892
= 8905 8906
spec 85 8644 8514
spec 8907 112 8908
subst 8886 8888 8648 8904 8909
refl 8883
law 8911
subst 8885 8877 8648 8910 8912
+ 1 8880
= 8881 8914
spec 53 8645 1200
refl 8878
law 8917
subst 8915 8876 8645 8916 8918
subst 8882 8883 8833 8913 8919
* 8669 289
+ 8879 8905
= 8921 8922
* 8765 8
* 8765 5
* 8765 1
+ 8925 8926
= 8924 8927
all 8928
spec 74 8645 1200
spec 8929 51 8930
spec 8923 112 8931
subst 8875 8878 8833 8920 8932
refl 8843
law 8934
subst 8874 8841 8833 8933 8935
subst 8847 8848 8834 8872 8936
* 8810 1
+ 8905 311
= 8938 8939
* 8766 1
+ 8926 59
= 8941 8942
all 8943
spec 80 8645 1200
spec 8944 17 8945
spec 8940 1352 8946
subst 8832 8843 8834 8937 8947
subst 8832 8834 8662 8840 8948
refl 8829
law 8950
subst 8831 8823 8662 8949 8951
+ 1 8826
= 8827 8953
= 8825 1
* 64 51
* 64 112
+ 8956 8957
* 8666 51
* 8666 127
+ 8959 8960
= 8961 1
+ 64 8957
+ 8666 8960
= 8964 8684
* 8666 1
* 5 70
= 8966 8967
spec 85 5 8514
spec 8968 112 8969
refl 8963
law 8971
subst 8965 8957 8643 8970 8972
+ 1 8960
= 8961 8974
spec 53 64 1200
refl 8958
law 8977
subst 8975 8956 64 8976 8978
subst 8962 8963 8814 8973 8979
* 8666 289
+ 8959 8966
= 8981 8982
* 8644 8
* 8644 5
* 8644 1
+ 8985 8986
= 8984 8987
all 8988
spec 74 64 1200
spec 8989 51 8990
spec 8983 112 8991
subst 8955 8958 8814 8980 8992
refl 8824
law 8994
subst 8954 8822 8814 8993 8995
subst 8828 8829 8815 8952 8996
* 8811 1
+ 8966 8938
= 8998 8999
* 8717 1
+ 8986 59
= 9001 9002
all 9003
spec 80 64 1200
spec 9004 8807 9005
spec 9000 1352 9006
subst 8813 8824 8815 8997 9007
subst 8813 8815 8664 8821 9008
* 8808 356
* 8811 618
= 9011 8998
refl 9010
law 9013
subst 9012 356 1352 2441 9014
= 8657 2445
= 8656 1
+ 64 8645
+ 9018 17
+ 8666 8669
+ 9020 1
+ 8666 8698
= 9021 9022
spec 8800 8645 8801
spec 9023 17 9024
= 8656 2010
= 8655 1
* 1 8708
* 5 25
+ 8666 59
= 9029 9030
spec 73 5 2744
spec 9031 8644 9032
= 8655 59
= 8639 1
= 8639 42
= 1493 1441
spec 66 112 1200
spec 9037 17 9038
refl 502
law 9040
subst 9036 406 8644 9039 9041
subst 9035 8717 8708 8726 9042
refl 505
law 9044
subst 9034 502 8708 9043 9045
subst 9027 9028 9018 9033 9046
refl 506
law 9048
subst 9026 505 9018 9047 9049
subst 9017 9019 8808 9025 9050
refl 507
law 9052
subst 9016 506 8808 9051 9053
subst 8806 9010 8809 9015 9054
subst 8806 8809 8664 9009 9055
refl 508
law 9057
subst 8805 507 8664 9056 9058
subst 8660 8665 8654 8804 9059
subst 8659 508 8654 9060 9058
+ 8648 8708
+ 8645 9062
+ 8643 9063
+ 64 9064
+ 17 9065
+ 17 8668
+ 8672 9067
+ 8669 9068
+ 8667 9069
+ 8666 9070
+ 112 9071
= 9072 1
+ 17 9064
+ 64 9074
+ 112 9070
+ 8666 9076
= 9077 8684
= 9076 1
+ 17 9063
+ 8643 9080
+ 112 9069
+ 8667 9082
= 9083 8691
= 9082 1
+ 17 9062
+ 8645 9086
+ 112 9068
+ 8669 9088
= 9089 8698
= 9088 1
+ 8648 8709
+ 112 9067
+ 8672 9093
= 9094 8705
refl 9092
law 9096
subst 9095 8709 8650 8716 9097
+ 112 8705
+ 8672 113
= 9099 9100
spec 8713 8648 8714
spec 9101 8708 9102
subst 9091 9092 8651 9098 9103
refl 9087
law 9105
subst 9090 9086 8651 9104 9106
+ 112 8698
+ 8669 113
= 9108 9109
spec 8713 8645 8714
spec 9110 9062 9111
subst 9085 9087 8652 9107 9112
refl 9081
law 9114
subst 9084 9080 8652 9113 9115
+ 112 8691
+ 8667 113
= 9117 9118
spec 8713 8643 8714
spec 9119 9063 9120
subst 9079 9081 8653 9116 9121
refl 9075
law 9123
subst 9078 9074 8653 9122 9124
+ 112 8684
+ 8666 113
= 9126 9127
spec 8713 64 8714
spec 9128 9064 9129
subst 9073 9075 8654 9125 9130
= 8641 113
= 8640 1
+ 1 1029
+ 51 9134
* 9135 8708
* 5 127
+ 5 9137
+ 51 9138
* 9139 9067
= 9140 1
+ 8643 8833
+ 64 9142
+ 8708 9143
+ 8667 8835
+ 8666 9145
+ 9067 9146
= 9147 1
+ 8648 8644
+ 8645 9149
+ 8643 9150
+ 64 9151
+ 5 9152
+ 8672 8668
+ 8669 9154
+ 8667 9155
+ 8666 9156
+ 17 9157
= 9158 1
+ 5 9151
+ 64 9160
+ 17 9156
+ 8666 9162
= 9163 8684
= 9162 1
+ 5 9150
+ 8643 9166
+ 17 9155
+ 8667 9168
= 9169 8691
= 9168 1
+ 5 9149
+ 8645 9172
+ 17 9154
+ 8669 9174
= 9175 8698
+ 17 8705
+ 8672 25
= 9177 9178
spec 8273 8648 8274
spec 9179 8644 9180
refl 9173
law 9182
subst 9176 9172 9062 9181 9183
+ 17 8698
+ 8669 25
= 9185 9186
spec 8273 8645 8274
spec 9187 9149 9188
subst 9171 9173 9063 9184 9189
refl 9167
law 9191
subst 9170 9166 9063 9190 9192
+ 17 8691
+ 8667 25
= 9194 9195
spec 8273 8643 8274
spec 9196 9150 9197
subst 9165 9167 9064 9193 9198
refl 9161
law 9200
subst 9164 9160 9064 9199 9201
+ 17 8684
+ 8666 25
= 9203 9204
spec 8273 64 8274
spec 9205 9151 9206
subst 9159 9161 9065 9202 9207
+ 8644 9143
+ 5 9209
+ 8668 9146
+ 17 9211
= 9212 25
= 9211 1
+ 8644 9142
+ 64 9215
+ 8668 9145
+ 8666 9217
= 9218 8684
= 9217 1
+ 8644 8833
+ 8643 9221
+ 8668 8835
+ 8667 9223
= 9224 8691
= 9223 1
+ 8644 8648
+ 8645 9227
+ 8668 8672
+ 8669 9229
= 9230 8698
spec 8724 8648 8725
refl 9228
law 9233
subst 9231 9227 9149 9232 9234
+ 8668 8698
+ 8669 8722
= 9236 9237
+ 7889 8
+ 7889 1
+ 5 9240
= 9239 9241
all 9242
spec 34 8644 1200
spec 9243 8645 9244
spec 9238 8648 9245
subst 9226 9228 9150 9235 9246
refl 9222
law 9248
subst 9225 9221 9150 9247 9249
+ 8668 8691
+ 8667 8722
= 9251 9252
spec 9243 8643 9244
spec 9253 8833 9254
subst 9220 9222 9151 9250 9255
refl 9216
law 9257
subst 9219 9215 9151 9256 9258
+ 8668 8684
+ 8666 8722
= 9260 9261
spec 9243 64 9244
spec 9262 9142 9263
subst 9214 9216 9152 9259 9264
refl 9210
law 9266
subst 9213 9209 9152 9265 9267
+ 9067 1
+ 17 8722
= 9269 9270
spec 7963 8644 7964
spec 9271 9143 9272
subst 9148 9210 9153 9268 9273
subst 9148 9153 9065 9208 9274
* 51 8708
* 9134 8708
+ 9276 9277
* 51 9067
* 9138 9067
+ 9279 9280
= 9281 1
+ 8708 9277
+ 9067 9280
= 9284 9269
= 9280 1
+ 8643 8648
+ 9018 9287
+ 8667 8672
+ 9020 9289
= 9290 1
+ 8645 9287
+ 64 9292
+ 8669 9289
+ 8666 9294
= 9295 8684
+ 8669 8691
+ 8667 8698
= 9297 9298
+ 8765 1
+ 5 9300
= 8768 9301
all 9302
spec 34 8645 1200
spec 9303 8643 9304
spec 9299 8648 9305
refl 9293
law 9307
subst 9296 9292 9142 9306 9308
spec 9023 9287 9024
subst 9291 9293 9143 9309 9310
* 1029 8708
+ 9028 9312
* 5 9067
* 9137 9067
+ 9314 9315
= 9316 1
+ 9018 9312
+ 9020 9315
= 9319 9021
= 9315 1
* 1029 5
* 1029 8644
+ 9322 9323
* 9137 17
* 9137 8668
+ 9325 9326
= 9327 1
+ 8643 9323
+ 8667 9326
= 9330 8691
= 9326 1
* 112 8644
* 1 9333
* 127 8668
* 5 9335
= 9336 59
= 9335 1
* 406 112
* 8638 127
= 9340 1441
refl 9339
law 9342
subst 9341 406 8644 9039 9343
= 1 9340
* 8638 1
* 127 311
= 9346 9347
all 8529
spec 86 112 1200
spec 9349 17 9350
spec 9348 112 9351
subst 9345 9339 9333 9352 9343
subst 9338 9339 8887 9344 9353
subst 9338 8887 8647 8901 9354
refl 9334
law 9356
subst 9337 9333 8647 9355 9357
* 9137 1
* 5 1493
= 9359 9360
spec 85 112 8514
spec 9361 8644 9362
subst 9332 9334 8648 9358 9363
refl 9329
law 9365
subst 9331 9323 8648 9364 9366
+ 1 9326
= 9327 9368
= 9325 1
* 1 148
* 5 146
= 9372 59
spec 9037 5 9038
refl 9371
law 9375
subst 9373 148 1107 9374 9376
spec 9361 5 9362
subst 9370 9371 8643 9377 9378
refl 9324
law 9380
subst 9369 9322 8643 9379 9381
subst 9328 9329 9287 9367 9382
* 9137 25
+ 9325 9359
= 9384 9385
* 17 252
* 9387 8
* 9387 5
* 9387 1
+ 9389 9390
= 9388 9391
all 9392
spec 74 1029 1200
spec 9393 5 9394
spec 9386 8644 9395
subst 9321 9324 9287 9383 9396
refl 9318
law 9398
subst 9320 9312 9287 9397 9399
+ 1 9315
= 9316 9401
refl 9313
law 9403
subst 9402 9028 9018 9033 9404
subst 9317 9318 9288 9400 9405
* 9138 1
+ 59 9359
= 9407 9408
spec 79 1029 8130
spec 9409 8708 9410
subst 9286 9313 9288 9406 9411
subst 9286 9288 9143 9311 9412
refl 9283
law 9414
subst 9285 9277 9143 9413 9415
+ 1 9280
= 9281 9417
= 9279 1
* 51 8644
+ 218 9420
* 51 8668
+ 3615 9422
= 9423 1
+ 5 9420
+ 17 9422
= 9426 25
spec 56 8644 1200
refl 9425
law 9429
subst 9427 9420 8644 9428 9430
+ 1 9422
= 9423 9432
spec 56 5 1200
refl 9421
law 9435
subst 9433 218 5 9434 9436
subst 9424 9425 8708 9431 9437
* 51 25
+ 3615 55
= 9439 9440
spec 2406 5 2407
spec 9441 8644 9442
subst 9419 9421 8708 9438 9443
refl 9278
law 9445
subst 9418 9276 8708 9444 9446
subst 9282 9283 9144 9416 9447
* 9139 1
+ 55 9407
= 9449 9450
spec 1436 9134 1437
spec 9451 8708 9452
subst 9141 9278 9144 9448 9453
subst 9141 9144 9065 9275 9454
* 9135 502
* 9139 8639
= 9457 9449
refl 9456
law 9459
subst 9458 502 8708 9043 9460
* 1 8639
= 8640 9462
= 723 1
+ 9134 51
+ 9138 51
= 9466 1
+ 51 1029
+ 1 9468
+ 5 289
= 9470 2368
spec 34 1 1200
spec 33 51 9472
spec 9471 1029 9473
+ 1029 51
+ 1 9475
+ 9137 51
+ 5 9477
= 9478 8
+ 9137 1
+ 1 9137
= 9480 9481
spec 15 1029 1200
spec 9482 51 9483
refl 9476
law 9485
subst 9479 9475 9468 9484 9486
+ 9138 1
+ 5 9480
= 9488 9489
spec 22 1029 8006
spec 9490 51 9491
subst 9467 9476 9469 9487 9492
subst 9467 9469 9135 9474 9493
s 9134
= 1 9466
+ 9134 0
s 9497
+ 9138 0
s 9499
= 9500 193
add0 9134
law 9502
refl 9498
law 9504
subst 9501 9497 9134 9503 9505
addS 9134 0
law 9507
subst 9467 9498 9495 9506 9508
refl 9465
law 9510
subst 9496 9465 9495 9509 9511
= 723 193
= 625 1
* 1352 1
* 2145 5
= 9516 1
+ 55 311
+ 218 4171
= 9519 1
+ 1 311
+ 5 4171
= 9522 8
spec 9037 1 9038
refl 9521
law 9525
subst 9523 311 1029 9524 9526
+ 1 4171
= 9519 9528
refl 9518
law 9530
subst 9529 55 1 2761 9531
subst 9520 9521 9134 9527 9532
* 2145 1
+ 55 1493
= 9534 9535
spec 1436 112 1437
spec 9536 1 9537
subst 9517 9518 9134 9533 9538
= 625 64
refl 361
law 9541
subst 9540 356 1352 2441 9542
subst 9514 9515 9134 9539 9543
refl 501
law 9545
subst 9513 361 9134 9544 9546
subst 9464 9495 9465 9512 9547
subst 9464 9465 9135 9494 9548
refl 503
law 9550
subst 9463 501 9135 9549 9551
subst 9133 9456 9136 9461 9552
subst 9133 9136 9065 9455 9553
refl 504
law 9555
subst 9132 503 9065 9554 9556
subst 8642 9066 8654 9131 9557
subst 8642 8654 508 9061 9558
gen 9559
gen 9560
gen 9561
gen 9562
mp 513 8637 9563
intro 9564
imp 480 7410
all 9566
imp 9567 89
all 9568
imp 9569 89
imp 204 9570
all 9571
spec 9571 1 1200
mp 92 9573 4208
intro 9574
imp 360 7410
all 9576
imp 9577 89
all 9578
imp 9579 89
imp 436 9580
imp 9571 9581
all 9582
= 7 0
imp 9584 89
all 9585
imp 9586 89
imp 9587 491
all 9588
imp 9589 89
all 9590
imp 9591 89
imp 97 9592
ind 9571
* 6 112
s 9595
* 9596 1
* 238 0
s 9598
= 9597 9599
imp 9600 89
all 9601
imp 9602 89
imp 9587 9603
all 9604
spec 9590 0 1200
spec 181 1 1200
imp 97 186
imp 236 9608
imp 108 1148
imp 903 9610
all 9611
spec 125 193 1200
spec 9612 0 9613
spec 9609 1 9614
mp 9587 9615 1200
spec 97 1 1200
mp 97 9616 9617
mp 180 9607 9618
intro 9619
dne 9620
intro 9621
gen 9622
mp 9605 9606 9623
intro 9624
intro 9625
mp 9593 9594 9626
spec 6605 5 6606
mp 102 9628 6608
mp 436 9629 1200
mp 204 1200 9630
= 7 618
imp 9632 89
all 9633
imp 9634 89
* 6082 17
s 9636
= 7420 9637
imp 9638 89
all 9639
imp 9640 89
imp 9635 9641
all 9642
imp 9643 89
all 9644
imp 9645 89
* 441 5
= 9647 7631
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
= 113 112
imp 9654 89
all 9655
imp 9656 89
* 571 5
= 9658 7642
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 7401 9665
imp 7570 9666
imp 6080 9667
imp 6073 9668
imp 5627 6130
imp 302 9670
all 9671
* 742 5
s 7667
= 9673 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 436 9681
imp 6211 9682
imp 9672 9683
imp 6126 9684
all 9685
= 289 576
imp 9687 89
all 9688
imp 9689 89
= 59 747
imp 9691 89
all 9692
imp 9693 89
imp 421 9694
imp 302 9695
all 9696
* 775 5
* 5335 1
s 9699
= 9698 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 436 9707
imp 432 9708
imp 9697 9709
imp 9690 9710
all 9711
all 9712
spec 457 112 1200
spec 9713 17 9714
spec 9686 17 9715
spec 9669 5 9716
mp 417 9717 1200
mp 428 9718 1200
spec 92 17 1200
mp 9657 9719 9720
mp 797 9721 1200
= 7 620
imp 9723 89
all 9724
imp 9725 89
* 7772 17
s 9727
= 7804 9728
imp 9729 89
all 9730
imp 9731 89
imp 9726 9732
all 9733
imp 9734 89
all 9735
imp 9736 89
= 7 846
imp 9738 89
all 9739
imp 9740 89
* 6355 1
* 6386 17
s 9743
= 9742 9744
imp 9745 89
all 9746
imp 9747 89
imp 9741 9748
all 9749
imp 9750 89
all 9751
imp 9752 89
* 127 9728
+ 9754 17
* 7772 9755
s 9756
= 7804 9757
imp 9758 89
all 9759
imp 9760 89
imp 9726 9761
all 9762
* 17 7631
+ 9764 1
spec 9751 9765 1200
* 775 1
= 9767 5
imp 9768 89
all 9769
imp 9770 89
s 7881
* 7469 9772
* 112 9772
+ 9774 5
* 6082 9775
s 9776
= 1 9757
* 7772 1
s 9779
* 127 9780
+ 9781 1
* 7772 9782
s 9783
* 7774 9780
= 9784 9785
* 6386 1
s 9787
* 5 9788
+ 9789 1
* 6386 9790
s 9791
* 6386 5
s 9793
* 9794 9788
= 9792 9795
all 9796
spec 468 6082 1200
spec 9797 112 9798
spec 9786 5 9799
refl 9777
law 9801
subst 9778 9777 9773 9800 9802
= 1 127
imp 9804 89
* 7774 9728
= 7804 9806
imp 9807 89
all 9808
imp 9809 89
* 6386 252
s 9811
= 9767 9812
imp 9813 89
all 9814
imp 9815 89
* 9812 5
= 9767 9817
imp 9818 89
all 9819
imp 9820 89
imp 9816 9821
= 7724 17
imp 9823 89
all 9824
imp 9825 89
= 7724 69
imp 9827 89
all 9828
imp 9829 89
imp 9826 9830
all 9831
* 193 569
s 9833
spec 322 9834 1200
spec 9832 7469 9835
spec 9822 9772 9836
= 7 252
imp 9838 89
all 9839
imp 9840 89
= 9742 9812
imp 9842 89
all 9843
imp 9844 89
imp 7801 9845
spec 9846 1 1200
spec 209 127 7353
spec 325 1 1200
spec 324 127 9849
mp 9726 9850 1200
mp 5486 9848 9851
mp 9805 9852 1200
mp 9841 9847 9853
mp 7808 9837 9854
mp 9810 1200 9855
intro 9856
* 6386 112
s 9858
* 9812 9859
= 9742 9860
imp 9861 89
all 9862
imp 9863 89
subst 3154 1 127 1200 3174
* 846 747
s 9866
* 9867 1
= 9868 5
imp 9869 89
all 9870
imp 9871 89
* 9772 7469
= 1 9806
* 7774 1
* 1 7774
= 9875 9876
spec 66 7469 1200
spec 9877 9772 9878
refl 9773
law 9880
subst 9874 9773 9873 9879 9881
* 5305 1
= 9883 9728
imp 9884 89
all 9885
imp 9886 89
= 9868 9859
imp 9888 89
all 9889
imp 9890 89
* 9859 5
= 9868 9892
imp 9893 89
all 9894
imp 9895 89
imp 9891 9896
* 1071 780
s 9898
* 9899 1
= 9900 17
imp 9901 89
all 9902
imp 9903 89
= 9900 69
imp 9905 89
all 9906
imp 9907 89
imp 9904 9908
all 9909
spec 322 5276 1200
spec 9910 9772 9911
spec 9897 7469 9912
* 5276 17
= 9914 9772
spec 9885 17 1200
mp 9915 9916 1200
intro 9917
mp 9887 9913 9918
subst 9872 9873 9773 9882 9919
subst 9864 127 1 9865 9920
mp 9810 1200 9921
intro 9922
mp 9805 9857 9923
intro 9924
dne 9925
subst 9771 9773 9777 9803 9926
intro 9927
gen 9928
mp 9763 9766 9929
intro 9930
mp 9753 1200 9931
intro 9932
gen 9933
mp 9650 1200 9934
intro 9935
dne 9936
mp 9737 1200 9937
intro 9938
gen 9939
mp 9653 9722 9940
intro 9941
dne 9942
mp 9646 1200 9943
intro 9944
gen 9945
mp 9569 9631 9946
intro 9947
dne 9948
intro 9949
intro 9950
gen 9951
mp 9583 9627 9952
mp 9572 9575 9953
intro 9954
intro 9955
gen 9956
gen 9957
mp 500 9565 9958
intro 9959
* 17 894
+ 9961 5
* 112 9962
s 9963
= 9964 1
* 17 17
* 5 9966
* 1 9967
+ 4237 8666
+ 9968 9969
+ 51 9970
s 406
* 9972 894
= 1 9973
= 9973 1
+ 51 8666
+ 51 4237
* 9976 9977
+ 51 8644
+ 51 1107
* 9979 9980
= 9981 1
+ 9968 8666
+ 9977 9983
* 5 8647
+ 9985 8644
+ 9980 9986
= 9987 1
+ 4237 9983
+ 51 9989
+ 1107 9986
+ 51 9991
= 9992 289
+ 9985 1
+ 1107 9994
+ 1107 1
+ 9985 9996
= 9995 9997
+ 4393 8
+ 4393 1
+ 5 10000
= 9999 10001
all 10002
spec 34 4237 1200
spec 10003 9968 10004
spec 9998 8666 10005
refl 9990
law 10007
subst 9993 9989 9970 10006 10008
+ 9980 1
+ 51 9996
= 10010 10011
spec 2370 4237 2371
spec 10012 9983 10013
subst 9988 9990 9971 10009 10014
* 51 9977
* 8666 9977
+ 10016 10017
* 51 9980
* 8644 9980
+ 10019 10020
= 10021 1
+ 9977 10017
+ 9980 10020
= 10024 10010
= 10020 1
+ 8666 9968
+ 8644 1
+ 1 8644
= 10028 10029
spec 15 8666 1200
spec 10030 9968 10031
* 8666 4237
+ 8959 10033
* 8644 51
* 8644 1107
+ 10035 10036
= 10037 1
+ 8666 10033
+ 8644 10036
= 10040 10028
= 10036 1
* 1 9966
* 5 10043
* 5 8646
* 17 10045
= 10046 1
* 64 9966
spec 8968 9966 8969
* 59 9966
* 69 8646
* 1 8646
= 10051 10052
= 70 4237
spec 66 5 1200
spec 10054 1 10055
refl 10050
law 10057
subst 10053 59 64 10056 10058
= 1 10051
* 148 1
* 112 59
= 10061 10062
all 10063
spec 86 5 1200
spec 10064 1 10065
spec 84 9966 10066
subst 10060 10050 10044 10067 10058
subst 10047 10050 10048 10059 10068
subst 10047 10048 9968 10049 10069
* 17 4237
* 5 10071
* 112 1107
* 17 10073
= 10074 70
= 10073 1
* 4237 17
* 1107 1
* 5 311
= 10078 10079
spec 85 17 8514
spec 10080 17 10081
* 70 17
* 148 112
= 10084 1029
= 311 1029
spec 66 17 1200
spec 10086 1 10087
refl 10083
law 10089
subst 10085 70 4237 10088 10090
= 1 10084
spec 8898 1 8899
spec 10063 17 10093
subst 10092 10083 10071 10094 10090
subst 10076 10083 10077 10091 10095
subst 10076 10077 10043 10082 10096
refl 10072
law 10098
subst 10075 10071 10043 10097 10099
* 17 311
= 8986 10101
spec 10064 17 10065
spec 10102 4237 10103
subst 10042 10072 10044 10100 10104
subst 10042 10044 9968 10070 10105
refl 10039
law 10107
subst 10041 10033 9968 10106 10108
+ 1 10036
= 10037 10110
spec 53 8666 1200
refl 10034
law 10113
subst 10111 8959 8666 10112 10114
subst 10038 10039 10027 10109 10115
* 8644 289
+ 10035 8986
= 10117 10118
* 8668 8
* 8668 5
+ 10121 8892
= 10120 10122
all 10123
spec 74 8666 1200
spec 10124 51 10125
spec 10119 4237 10126
subst 10026 10034 10027 10116 10127
subst 10026 10027 9983 10032 10128
refl 10023
law 10130
subst 10025 10017 9983 10129 10131
+ 1 10020
= 10021 10133
= 10019 1
* 51 4237
+ 2384 10136
* 51 1107
+ 2384 10138
= 10139 1
+ 51 10136
+ 51 10138
= 10142 289
spec 56 4237 1200
refl 10141
law 10145
subst 10143 10136 4237 10144 10146
+ 1 10138
= 10139 10148
refl 10137
law 10150
subst 10149 2384 51 2395 10151
subst 10140 10141 9977 10147 10152
spec 2402 4237 2408
subst 10135 10137 9977 10153 10154
refl 10018
law 10156
subst 10134 10016 9977 10155 10157
subst 10022 10023 9984 10132 10158
* 9979 1
+ 55 8986
= 10160 10161
spec 1436 8666 1437
spec 10162 9977 10163
subst 9982 10018 9984 10159 10164
subst 9982 9984 9971 10015 10165
* 9976 459
* 9979 894
= 10168 10160
= 894 1
+ 4237 51
+ 1 1107
= 9996 10172
spec 15 4237 1200
spec 10173 51 10174
s 4237
+ 1107 51
= 1 10177
= 10177 1
+ 4237 0
s 10180
+ 1107 0
s 10182
= 10183 193
add0 4237
law 10185
refl 10181
law 10187
subst 10184 10180 4237 10186 10188
addS 4237 0
law 10190
subst 10179 10181 10176 10189 10191
refl 10171
law 10193
subst 10178 10171 10176 10192 10194
= 894 193
refl 459
law 10197
subst 10196 70 4237 10088 10198
subst 10170 10176 10171 10195 10199
subst 10170 10171 9977 10175 10200
refl 10167
law 10202
subst 10169 459 9977 10201 10203
* 1 894
= 9973 10205
= 9972 1
+ 8666 51
spec 10030 51 10031
s 8666
+ 8644 51
= 1 10211
= 10211 1
+ 8666 0
s 10214
+ 8644 0
s 10216
= 10217 193
add0 8666
law 10219
refl 10215
law 10221
subst 10218 10214 8666 10220 10222
addS 8666 0
law 10224
subst 10213 10215 10210 10223 10225
refl 10208
law 10227
subst 10212 10208 10210 10226 10228
= 9972 193
spec 10086 5 10087
refl 464
law 10232
subst 10230 69 8666 10231 10233
subst 10207 10210 10208 10229 10234
subst 10207 10208 9976 10209 10235
refl 465
law 10237
subst 10206 464 9976 10236 10238
subst 9975 10167 9978 10204 10239
subst 9975 9978 9971 10166 10240
subst 9974 465 9971 10241 10238
+ 9970 51
+ 1107 8644
+ 9985 10244
+ 10245 51
= 10246 1
+ 51 9969
+ 9968 10248
+ 9985 289
+ 51 9994
= 10250 10251
* 17 8671
+ 10253 8
+ 10253 1
+ 5 10255
= 10254 10256
all 10257
spec 34 9968 1200
spec 10258 51 10259
spec 10252 9969 10260
+ 9969 51
+ 9968 10262
+ 10244 51
+ 9985 10264
= 10265 9994
= 10264 1
+ 4237 9976
+ 1107 289
= 10269 10011
spec 10003 51 10004
spec 10270 8666 10271
+ 4237 10208
+ 1107 10211
= 10274 9996
refl 10273
law 10276
subst 10275 10208 9976 10209 10277
+ 10244 1
+ 1107 10028
= 10279 10280
+ 4393 5
+ 10282 1
= 10283 9999
all 10284
spec 23 4237 1200
spec 10285 8666 10286
spec 10281 51 10287
subst 10267 10273 10268 10278 10288
subst 10267 10268 10248 10272 10289
refl 10263
law 10291
subst 10266 10262 10248 10290 10292
+ 10245 1
+ 9985 10279
= 10294 10295
+ 10253 5
+ 10297 1
= 10298 10254
all 10299
spec 23 9968 1200
spec 10300 9969 10301
spec 10296 51 10302
subst 10247 10263 10249 10293 10303
subst 10247 10249 9971 10261 10304
s 9970
= 1 10246
+ 9970 0
s 10308
+ 10245 0
s 10310
= 10311 193
add0 9970
law 10313
refl 10309
law 10315
subst 10312 10308 9970 10314 10316
addS 9970 0
law 10318
subst 10247 10309 10306 10317 10319
refl 10243
law 10321
subst 10307 10243 10306 10320 10322
= 9964 193
= 9963 1
* 1 8666
+ 10326 5
+ 1 10327
* 17 10328
* 5 8644
+ 10330 17
+ 5 10331
* 112 10332
= 10333 1
* 17 10327
+ 70 10335
* 112 10331
+ 148 10337
= 10338 1
+ 4237 10335
+ 1107 10337
= 10341 9996
= 10337 1
* 17 10326
+ 10344 69
* 112 10330
+ 10346 406
= 10347 1
+ 9968 69
+ 9985 406
= 10350 9994
refl 10349
law 10352
subst 10351 69 8666 10231 10353
+ 1 406
= 10347 10355
= 10346 1
* 17 8666
* 1 10358
* 5 9333
= 10360 59
= 9333 1
* 8666 17
spec 10102 17 10103
* 69 17
= 9339 1029
refl 10365
law 10367
subst 10366 69 8666 10231 10368
= 1 9339
* 406 1
* 112 70
= 10371 10372
spec 8898 5 8899
spec 10373 17 10374
subst 10370 10365 10358 10375 10368
subst 10362 10365 10363 10369 10376
subst 10362 10363 9967 10364 10377
refl 10359
law 10379
subst 10361 10358 9967 10378 10380
* 4237 8666
spec 10080 8666 10081
* 70 8666
* 148 8644
= 10385 8645
refl 10384
law 10387
subst 10386 70 4237 10088 10388
= 1 10385
spec 10063 8666 10093
subst 10390 10384 10344 10391 10388
subst 10357 10384 10382 10389 10392
subst 10357 10382 10359 10383 10393
subst 10357 10359 9968 10381 10394
refl 10345
law 10396
subst 10356 10344 9968 10395 10397
subst 10348 10349 9983 10354 10398
+ 10330 1
* 112 10400
+ 10346 311
= 10401 10402
spec 8865 10326 8866
spec 10403 5 10404
subst 10343 10345 9983 10399 10405
refl 10340
law 10407
subst 10342 10335 9983 10406 10408
+ 1 10337
= 10338 10410
refl 10336
law 10412
subst 10411 70 4237 10088 10413
subst 10339 10340 9989 10409 10414
spec 8865 1 8866
spec 8072 10327 10416
subst 10334 10336 9989 10415 10417
subst 10334 9989 9970 10006 10418
= 9963 311
= 9962 1
+ 10327 1
+ 10331 5
= 10423 1
+ 10326 13
+ 10330 8
+ 5 10400
= 10426 10427
* 17 8668
+ 10429 8
+ 10429 1
+ 5 10431
= 10430 10432
all 10433
spec 34 10326 1200
spec 10434 1 10435
spec 10428 5 10436
+ 10326 8
+ 10330 18
= 10439 10400
refl 10438
law 10441
subst 10440 8 13 8231 10442
+ 10331 1
+ 10330 25
= 10444 10445
+ 10429 5
+ 10447 1
= 10448 10430
all 10449
spec 23 10326 1200
spec 10450 5 10451
spec 10446 1 10452
subst 10424 10438 10425 10443 10453
subst 10424 10425 10328 10437 10454
= 9962 13
= 9961 1
* 5 9977
* 17 9980
= 10459 1
+ 5 10326
spec 7379 10326 7380
* 5 4237
+ 2725 10463
* 17 1107
+ 8059 10465
= 10466 1
+ 5 10463
+ 17 10465
= 10469 25
= 10465 1
* 64 17
spec 8968 17 8969
* 59 17
* 69 112
= 10475 1029
refl 10474
law 10477
subst 10476 59 64 10056 10478
= 1 10475
spec 84 17 10066
subst 10480 10474 10463 10481 10478
subst 10471 10474 10472 10479 10482
subst 10471 10472 10326 10473 10483
refl 10468
law 10485
subst 10470 10463 10326 10484 10486
+ 1 10465
= 10466 10488
refl 10464
law 10490
subst 10489 2725 5 8082 10491
subst 10467 10468 10461 10487 10492
spec 8089 4237 8090
subst 10460 10464 10461 10493 10494
subst 10460 10461 10327 10462 10495
= 9961 70
refl 460
law 10498
subst 10497 459 9977 10201 10499
subst 10457 10458 10327 10496 10500
refl 461
law 10502
subst 10456 460 10327 10501 10503
subst 10421 10422 10328 10455 10504
refl 462
law 10506
subst 10420 461 10328 10505 10507
subst 10325 10329 9970 10419 10508
refl 463
law 10510
subst 10324 462 9970 10509 10511
subst 9965 10306 10243 10323 10512
subst 9965 10243 9971 10305 10513
subst 9965 9971 465 10242 10514
gen 10515
gen 10516
gen 10517
mp 469 9960 10518
intro 10519
* 4643 5
* 5276 1
s 10522
= 10521 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
= 58 252
imp 10531 89
all 10532
spec 6079 193 1200
spec 293 1 1200
mp 293 10534 10535
imp 692 186
imp 5926 10537
spec 9612 17 9613
spec 10538 112 10539
+ 193 5
= 10541 17
spec 478 5 1200
+ 6 17
= 10544 1
+ 51 13
+ 168 5
= 1 10547
= 10547 1
+ 2007 5
= 10550 1
+ 51 18
= 10552 289
refl 2368
law 10554
subst 10553 8 13 8231 10555
+ 2007 1
+ 51 25
= 10557 10558
spec 2370 5 2371
spec 10559 1 10560
subst 10551 2368 10546 10556 10561
= 10547 13
= 168 1
spec 7379 51 7380
= 1 2005
= 2005 1
+ 5 0
s 10568
= 2016 193
add0 5
law 10571
refl 10569
law 10573
subst 10570 10568 5 10572 10574
addS 5 0
law 10576
subst 10567 10569 6 10575 10577
refl 1243
law 10579
subst 10566 1243 6 10578 10580
subst 10564 1243 1432 10565 10581
refl 7
law 10583
subst 10563 6 1432 10582 10584
subst 10549 2367 10546 10562 10585
subst 10548 7 10546 10586 10584
+ 289 5
spec 2370 1 2371
spec 2369 5 10589
= 10544 42
= 6 1
+ 1 51
spec 15 1 1200
spec 14 51 10594
= 1 1243
= 1243 1
s 1636
= 10569 193
add0 1
law 10600
refl 10598
law 10602
subst 10599 1636 1 10601 10603
addS 1 0
law 10605
subst 10597 10598 193 10604 10606
refl 10593
law 10608
subst 10596 10593 193 10607 10609
subst 10592 10593 289 10595 10610
refl 10541
law 10612
subst 10591 193 289 10611 10613
subst 10545 10588 10546 10590 10614
subst 10545 10546 7 10587 10615
subst 10545 7 17 1200 10616
mp 10542 10543 10617
intro 10618
mp 480 10540 10619
mp 4170 10620 1200
mp 7401 10536 10621
* 6233 5
s 9883
= 10623 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
* 4643 1
* 4642 4642
* 4642 10633
s 10634
= 10632 10635
imp 10636 89
all 10637
= 289 4642
imp 10639 89
all 10640
imp 10641 89
spec 404 437 1200
= 289 625
imp 10644 89
all 10645
imp 10646 89
imp 302 10647
imp 7578 10648
spec 309 168 1200
spec 10649 252 10650
mp 7574 10651 7609
mp 6126 10652 1200
mp 10642 10643 10653
* 620 747
s 10655
* 10656 5
s 9868
= 10657 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
* 618 17
* 618 6232
* 10666 10667
+ 10668 5
* 6233 10669
= 10670 10624
imp 10671 89
all 10672
imp 10673 89
* 356 4642
* 1978 10675
+ 10676 1
spec 10663 10677 1200
* 4643 10677
* 5276 10676
s 10680
= 10679 10681
spec 10672 10676 1200
= 10670 1
* 4643 10676
+ 10685 10632
* 6233 10668
+ 10687 10623
= 10688 1
+ 10685 10635
* 6232 6232
* 6232 10691
s 10692
+ 10687 10693
= 10694 1
* 570 10676
s 10696
+ 10685 10697
* 5214 10668
s 10699
+ 10687 10700
= 10701 1
+ 4643 570
* 10703 10676
s 10704
+ 6233 5214
* 10706 10668
s 10707
* 1 10668
s 10709
= 10708 10710
= 1 5305
= 5305 1
+ 356 168
* 10714 569
s 10715
+ 618 356
* 10717 576
s 10718
= 10719 1
+ 4642 570
s 10721
= 1 10706
+ 6233 1
+ 6232 1
s 10725
= 10724 10726
spec 11 4642 1200
spec 10727 570 10728
refl 10703
law 10730
subst 10723 10703 10722 10729 10731
= 10719 193
* 10717 1
+ 628 361
= 10734 10735
+ 620 5
* 10737 1
+ 6833 59
= 10738 10739
all 10740
spec 80 356 1200
spec 10741 168 10742
spec 10736 569 10743
refl 10716
law 10745
subst 10733 10715 10721 10744 10746
subst 10720 10722 10703 10732 10747
s 3342
= 5305 10749
+ 356 17
s 10751
= 1 10717
addS 356 17
law 10754
refl 10714
law 10756
subst 10753 10714 10752 10755 10757
= 620 193
+ 618 112
= 1 10760
refl 10751
law 10762
subst 10761 10751 127 1200 10763
refl 618
law 10765
subst 10759 127 10751 10764 10766
subst 2168 10752 10714 10758 10767
refl 5276
law 10769
subst 10750 618 10714 10768 10770
subst 10713 10716 10703 10748 10771
subst 10712 5276 10703 10772 10770
refl 10705
law 10774
subst 10711 10703 5276 10773 10775
+ 10685 10696
s 10777
+ 10687 10699
s 10779
= 10780 193
= 1 10707
* 10706 1
* 6233 1
* 5214 1
+ 10784 10785
= 10783 10786
+ 10656 5
* 10788 1
* 10656 1
+ 10790 59
= 10789 10791
all 10792
spec 80 4643 1200
spec 10793 570 10794
spec 10787 10676 10795
refl 10704
law 10797
subst 10782 10704 10777 10796 10798
refl 10778
law 10800
subst 10781 10777 10704 10799 10801
addS 10685 10696
law 10803
subst 10702 10778 10705 10802 10804
subst 10702 10705 10681 10776 10805
+ 10687 193
= 10694 10807
= 1 10699
= 10699 1
* 168 1978
* 569 10675
* 10811 10812
* 576 10667
* 1 10814
= 10815 10692
* 356 10666
= 1 10817
= 10817 1
* 168 5
* 356 10820
* 356 17
* 618 10822
= 10823 628
refl 10821
law 10825
subst 10824 10820 569 1200 10826
+ 10330 1107
+ 8666 10828
+ 5 10829
= 1 10823
= 10823 1
+ 5 8666
* 1352 10833
* 2145 8649
= 10835 1
+ 10833 10828
+ 8649 1
+ 17 10028
= 10838 10839
spec 7963 8666 7964
spec 10840 10828 10841
* 51 10833
* 112 10833
+ 10843 10844
* 51 8649
* 127 8649
+ 10846 10847
= 10848 1
+ 10833 10844
+ 8649 10847
= 10851 10838
= 10847 1
+ 1107 10330
+ 1 4393
= 10000 10855
spec 15 1107 1200
spec 10856 10330 10857
* 112 8666
+ 148 10859
* 127 8644
+ 146 10861
= 10862 1
+ 1107 10859
+ 4393 10861
= 10865 10000
= 10861 1
* 5 406
* 17 8638
= 10869 70
refl 10868
law 10871
subst 10870 406 8644 9039 10872
* 1107 17
* 4393 1
* 17 1493
= 10875 10876
spec 10064 112 10065
spec 10877 17 10878
* 148 17
* 146 112
= 10881 1029
refl 10880
law 10883
subst 10882 148 1107 9374 10884
= 1 10881
* 146 1
* 127 70
= 10887 10888
spec 9349 5 9350
spec 10889 17 10890
subst 10886 10880 10859 10891 10884
subst 10867 10880 10874 10885 10892
subst 10867 10874 10868 10879 10893
subst 10867 10868 10330 10873 10894
refl 10864
law 10896
subst 10866 10859 10330 10895 10897
+ 1 10861
= 10862 10899
refl 10860
law 10901
subst 10900 148 1107 9374 10902
subst 10863 10864 10854 10898 10903
* 127 25
+ 146 1493
= 10905 10906
spec 1500 5 1501
spec 10907 8666 10908
subst 10853 10860 10854 10904 10909
subst 10853 10854 10828 10858 10910
refl 10850
law 10912
subst 10852 10844 10828 10911 10913
+ 1 10847
= 10848 10915
= 10846 1
* 51 8666
+ 218 10918
+ 3615 9420
= 10920 1
+ 5 10918
+ 17 9420
= 10923 25
spec 56 8666 1200
refl 10922
law 10926
subst 10924 10918 8666 10925 10927
+ 1 9420
= 10920 10929
refl 10919
law 10931
subst 10930 218 5 9434 10932
subst 10921 10922 10833 10928 10933
spec 9441 8666 9442
subst 10917 10919 10833 10934 10935
refl 10845
law 10937
subst 10916 10843 10833 10936 10938
subst 10849 10850 10837 10914 10939
spec 9536 10833 9537
subst 10836 10845 10837 10940 10941
subst 10836 10837 10830 10842 10942
* 1352 10820
* 2145 10822
= 10945 9534
= 10822 1
* 2007 5
* 1352 17
= 10949 1
+ 218 69
+ 3615 406
= 10952 1
+ 5 69
+ 17 406
= 10955 25
refl 10954
law 10957
subst 10956 69 8666 10231 10958
= 10952 10355
refl 10951
law 10961
subst 10960 218 5 9434 10962
subst 10953 10954 10833 10959 10963
= 9515 9518
spec 1436 17 1437
spec 10965 5 10966
subst 10950 10951 10833 10964 10967
= 10822 4237
refl 10820
law 10970
subst 10969 168 2007 2031 10971
subst 10947 10948 10833 10968 10972
refl 10944
law 10974
subst 10946 10820 10833 10973 10975
* 1 10822
= 10823 10977
subst 10978 356 1352 2441 10826
subst 10832 10944 10834 10976 10979
subst 10832 10834 10830 10943 10980
subst 10831 10821 10830 10981 10826
+ 5 1107
* 2007 10983
+ 17 4393
* 1352 10985
= 10986 1
+ 8666 10330
+ 10983 10988
+ 8644 10429
+ 10985 10990
= 10991 1
+ 1107 10988
+ 5 10993
+ 4393 10990
+ 17 10995
= 10996 25
= 10995 1
+ 8666 10854
+ 4393 10429
+ 8644 11000
= 11001 10028
refl 10999
law 11003
subst 11002 10854 10828 10858 11004
+ 4393 10028
+ 8644 10000
= 11006 11007
+ 854 8
+ 854 1
+ 5 11010
= 11009 11011
all 11012
spec 34 1107 1200
spec 11013 8666 11014
spec 11008 10330 11015
subst 10998 10999 10829 11005 11016
refl 10994
law 11018
subst 10997 10993 10829 11017 11019
+ 10985 1
+ 17 10000
= 11021 11022
spec 7963 1107 7964
spec 11023 10988 11024
subst 10992 10994 10830 11020 11025
* 51 10983
* 17 10983
+ 11027 11028
* 51 10985
* 112 10985
+ 11030 11031
= 11032 1
+ 10983 11028
+ 10985 11031
= 11035 11021
= 11031 1
+ 69 10465
* 112 4393
+ 406 11039
= 11040 1
+ 8666 10465
+ 8644 11039
= 11043 10028
= 11039 1
* 8666 112
spec 10102 112 10103
* 406 127
= 11048 1441
refl 10475
law 11050
subst 11049 69 8666 10231 11051
= 1 11048
spec 10373 112 10374
subst 11053 10475 10465 11054 11051
subst 11045 10475 11046 11052 11055
subst 11045 11046 10330 11047 11056
refl 11042
law 11058
subst 11044 10465 10330 11057 11059
+ 1 11039
= 11040 11061
refl 11038
law 11063
subst 11062 69 8666 10231 11064
subst 11041 11042 10988 11060 11065
* 112 25
+ 406 311
= 11067 11068
spec 8865 5 8866
spec 11069 1107 11070
subst 11037 11038 10988 11066 11071
refl 11034
law 11073
subst 11036 11028 10988 11072 11074
+ 1 11031
= 11032 11076
= 11030 1
+ 218 10138
* 51 4393
+ 3615 11080
= 11081 1
+ 5 10138
+ 17 11080
= 11084 25
spec 56 1107 1200
refl 11083
law 11087
subst 11085 10138 1107 11086 11088
+ 1 11080
= 11081 11090
refl 11079
law 11092
subst 11091 218 5 9434 11093
subst 11082 11083 10983 11089 11094
spec 9441 1107 9442
subst 11078 11079 10983 11095 11096
refl 11029
law 11098
subst 11077 11027 10983 11097 11099
subst 11033 11034 10989 11075 11100
spec 10965 10983 10966
subst 10987 11029 10989 11101 11102
subst 10987 10989 10830 11026 11103
* 2007 1978
* 1352 10666
= 11106 9515
= 10666 1
* 1352 5
* 2145 17
= 11110 1
+ 218 148
+ 3615 146
= 11113 1
+ 5 148
+ 17 146
= 11116 25
refl 11115
law 11118
subst 11117 148 1107 9374 11119
+ 1 146
= 11113 11121
refl 11112
law 11123
subst 11122 218 5 9434 11124
subst 11114 11115 10983 11120 11125
spec 9536 5 9537
subst 11111 11112 10983 11126 11127
= 10666 4237
refl 1978
law 11130
subst 11129 356 1352 2441 11131
subst 11108 11109 10983 11128 11132
refl 11105
law 11134
subst 11107 1978 10983 11133 11135
* 1 10666
= 10817 11137
refl 10811
law 11139
subst 11138 168 2007 2031 11140
subst 10819 11105 10984 11136 11141
subst 10819 10984 10830 11104 11142
subst 10819 10830 10821 10982 11143
subst 10819 10821 4642 10827 11144
subst 10818 10811 4642 11145 11140
* 6232 1
= 11147 10692
= 1 10814
= 10814 1
* 569 356
* 11151 4642
* 576 618
* 11153 6232
* 1 6232
= 11154 11155
* 576 1
= 11157 3342
spec 66 569 1200
spec 11158 356 11159
refl 11152
law 11161
subst 11156 11151 4642 11160 11162
= 1 11154
* 11153 1
* 576 628
= 11165 11166
* 747 5
* 11168 1
* 747 59
= 11169 11170
all 11171
spec 86 569 1200
spec 11172 356 11173
spec 11167 4642 11174
subst 11164 11152 10812 11175 11162
subst 11150 11152 10633 11163 11176
refl 10812
law 11178
subst 11149 10812 10633 11177 11179
refl 10634
law 11181
subst 11148 10633 10812 11180 11182
subst 10816 4642 10811 11146 11183
* 10666 1
* 5214 11185
* 10817 11157
= 11186 11187
* 5260 59
* 747 1
* 625 11190
= 11189 11191
all 11192
* 3529 59
* 1002 70
= 11194 11195
all 11196
all 11197
spec 412 168 1200
spec 11198 569 11199
spec 11193 1978 11200
spec 11188 10675 11201
subst 10810 10813 10634 11184 11202
refl 10696
law 11204
subst 10809 10696 10634 11203 11205
refl 10690
law 11207
subst 10808 10634 10696 11206 11208
subst 10695 10698 10681 10806 11209
+ 10687 1
= 10688 11211
refl 10686
law 11213
subst 11212 10632 10635 1200 11214
subst 10689 10690 10681 11210 11215
+ 10668 1
* 6233 11217
+ 10687 10784
= 11218 11219
* 10656 8
+ 10657 10790
= 11221 11222
all 11223
spec 74 4643 1200
spec 11224 10676 11225
spec 11220 1 11226
subst 10684 10686 10681 11216 11227
mp 10682 10683 11228
intro 11229
mp 10674 10678 11230
intro 11231
mp 10665 1200 11232
intro 11233
gen 11234
mp 10638 10654 11235
intro 11236
dne 11237
mp 10631 1200 11238
intro 11239
gen 11240
mp 10533 10622 11241
intro 11242
dne 11243
mp 10530 1200 11244
intro 11245
gen 11246
mp 435 1200 11247
intro 11248
dne 11249
intro 11250
intro 11251
intro 11252
intro 11253
gen 11254
gen 11255
gen 11256
gen 11257
mp 458 10520 11258
intro 11259
* 8638 69
= 11261 1
* 112 83
* 112 69
* 127 11264
= 11265 1
* 112 8967
* 146 148
= 1 11268
spec 10889 70 10890
refl 408
law 11271
subst 11269 408 11267 11270 11272
= 11265 1493
= 11264 1
* 17 148
= 1 11276
= 11276 1
= 11276 70
refl 8967
law 11280
subst 11279 70 4237 10088 11281
subst 11278 10463 10326 10484 11282
subst 11277 8967 10326 11283 11281
* 17 64
= 10859 1
* 1 69
= 10868 59
refl 11287
law 11289
subst 11288 69 8666 10231 11290
* 4237 5
spec 10080 5 10081
* 70 5
= 10880 4237
refl 11294
law 11296
subst 11295 70 4237 10088 11297
= 1 10880
spec 10063 5 10093
subst 11299 11294 11285 11300 11297
subst 11286 11294 11292 11298 11301
subst 11286 11292 11287 11293 11302
subst 11286 11287 10326 11291 11303
= 11264 311
refl 83
law 11306
subst 11305 59 64 10056 11307
subst 11275 11285 10326 11304 11308
subst 11275 10326 8967 11284 11309
refl 11263
law 11311
subst 11274 83 8967 11310 11312
subst 11266 11267 408 11273 11313
spec 9348 59 9351
subst 11262 11263 408 11314 11315
gen 11316
gen 11317
gen 11318
gen 11319
mp 413 11260 11320
intro 11321
spec 395 1 1200
mp 302 11323 1200
* 168 1
* 17 9966
s 11326
= 11325 11327
imp 11328 89
all 11329
imp 11330 89
s 59
* 6 11332
= 11333 399
spec 11329 11332 1200
s 64
* 193 11336
* 1 1
* 1 11338
s 11339
= 11337 11340
subst 2636 5 193 1200 2717
* 6 5
s 11343
* 4891 11344
= 11345 1
+ 11338 11339
+ 11338 11347
+ 11338 11348
+ 1 11349
+ 1 11350
+ 1 11351
+ 51 11352
+ 51 11353
* 193 193
* 193 11355
s 11356
* 6 6
* 6 11358
s 11359
= 1 11360
= 11360 1
+ 11353 51
+ 397 398
+ 397 11364
+ 397 11365
+ 5 11366
+ 5 11367
+ 5 11368
+ 51 11369
+ 11370 51
= 11371 1
+ 11352 51
+ 51 11373
+ 11369 51
+ 51 11375
= 11376 289
= 11375 1
+ 51 11351
+ 1 11379
spec 9471 11351 9473
+ 11351 51
+ 1 11382
+ 11368 51
+ 5 11384
= 11385 8
= 11384 1
+ 51 11350
+ 1 11388
spec 9471 11350 9473
+ 11350 51
+ 1 11391
+ 11367 51
+ 5 11393
= 11394 8
= 11393 1
+ 51 11349
+ 1 11397
spec 9471 11349 9473
+ 11349 51
+ 1 11400
+ 11366 51
+ 5 11402
= 11403 8
= 11402 1
+ 51 11348
+ 11338 11406
+ 397 289
+ 397 1
+ 51 11409
= 11408 11410
+ 9966 8
+ 9966 1
+ 5 11413
= 11412 11414
all 11415
spec 34 11338 1200
spec 11416 51 11417
spec 11411 11348 11418
+ 11348 51
+ 11338 11420
+ 11365 51
+ 397 11422
= 11423 11409
= 11422 1
+ 51 11347
+ 11338 11426
spec 11411 11347 11418
+ 11347 51
+ 11338 11429
+ 11364 51
+ 397 11431
= 11432 11409
= 11431 1
+ 51 11339
+ 11338 11435
spec 11411 11339 11418
+ 11339 51
+ 11338 11438
+ 398 51
+ 397 11440
= 11441 11409
+ 398 1
+ 1 398
= 11443 11444
spec 15 11339 1200
spec 11445 51 11446
refl 11439
law 11448
subst 11442 11438 11435 11447 11449
+ 11364 1
+ 397 11443
= 11451 11452
+ 9966 5
+ 11454 1
= 11455 11412
all 11456
spec 23 11338 1200
spec 11457 11339 11458
spec 11453 51 11459
subst 11434 11439 11436 11450 11460
subst 11434 11436 11426 11437 11461
refl 11430
law 11463
subst 11433 11429 11426 11462 11464
+ 11365 1
+ 397 11451
= 11466 11467
spec 11457 11347 11458
spec 11468 51 11469
subst 11425 11430 11427 11465 11470
subst 11425 11427 11406 11428 11471
refl 11421
law 11473
subst 11424 11420 11406 11472 11474
+ 11366 1
+ 397 11466
= 11476 11477
spec 11457 11348 11458
spec 11478 51 11479
subst 11405 11421 11407 11475 11480
subst 11405 11407 11397 11419 11481
refl 11401
law 11483
subst 11404 11400 11397 11482 11484
+ 11367 1
+ 5 11476
= 11486 11487
spec 22 11349 8006
spec 11488 51 11489
subst 11396 11401 11398 11485 11490
subst 11396 11398 11388 11399 11491
refl 11392
law 11493
subst 11395 11391 11388 11492 11494
+ 11368 1
+ 5 11486
= 11496 11497
spec 22 11350 8006
spec 11498 51 11499
subst 11387 11392 11389 11495 11500
subst 11387 11389 11379 11390 11501
refl 11383
law 11503
subst 11386 11382 11379 11502 11504
+ 11369 1
+ 5 11496
= 11506 11507
spec 22 11351 8006
spec 11508 51 11509
subst 11378 11383 11380 11505 11510
subst 11378 11380 11353 11381 11511
refl 11374
law 11513
subst 11377 11373 11353 11512 11514
+ 11370 1
+ 51 11506
= 11516 11517
spec 2370 11352 2371
spec 11518 51 11519
subst 11372 11374 11354 11515 11520
s 11353
= 1 11371
+ 11353 0
s 11524
+ 11370 0
s 11526
= 11527 193
add0 11353
law 11529
refl 11525
law 11531
subst 11528 11524 11353 11530 11532
addS 11353 0
law 11534
subst 11372 11525 11522 11533 11535
refl 11363
law 11537
subst 11523 11363 11522 11536 11538
= 11360 193
= 11359 1
+ 1 11338
+ 1 11542
+ 51 11543
* 289 11544
+ 5 397
+ 5 11546
+ 51 11547
* 1432 11548
= 11549 1
+ 1 11348
+ 11544 11551
+ 5 11365
+ 11548 11553
= 11554 1
+ 11543 11551
+ 51 11556
+ 11547 11553
+ 51 11558
= 11559 289
= 11558 1
+ 11542 11551
+ 1 11562
+ 11546 11553
+ 5 11564
= 11565 8
= 11564 1
+ 11338 11551
+ 1 11568
+ 397 11553
+ 5 11570
= 11571 8
+ 397 8
+ 5 11409
= 11573 11574
spec 11416 1 11417
spec 11575 11348 11576
refl 11569
law 11578
subst 11572 11568 11350 11577 11579
+ 11546 1
= 11581 11574
spec 22 11338 8006
spec 11582 11551 11583
subst 11567 11569 11351 11580 11584
refl 11563
law 11586
subst 11566 11562 11351 11585 11587
+ 11547 1
+ 5 11581
= 11589 11590
spec 22 11542 8006
spec 11591 11551 11592
subst 11561 11563 11352 11588 11593
refl 11557
law 11595
subst 11560 11556 11352 11594 11596
+ 11548 1
+ 51 11589
= 11598 11599
spec 2370 11543 2371
spec 11600 11551 11601
subst 11555 11557 11353 11597 11602
* 51 11544
* 1 11544
+ 11604 11605
* 51 11548
* 5 11548
+ 11607 11608
= 11609 1
+ 11544 11605
+ 11548 11608
= 11612 11598
= 11608 1
* 1 11543
+ 52 11615
* 5 11547
+ 2725 11617
= 11618 1
+ 1 11615
+ 5 11617
= 11621 8
= 11617 1
* 1 11542
+ 11338 11624
* 5 11546
+ 397 11626
= 11627 11409
* 5 8
+ 397 59
= 11629 11630
spec 73 1 2744
spec 11631 11338 11632
refl 11625
law 11634
subst 11628 11624 11347 11633 11635
spec 11631 11542 11632
subst 11623 11625 11348 11636 11637
refl 11620
law 11639
subst 11622 11615 11348 11638 11640
+ 1 11617
= 11618 11642
refl 11616
law 11644
subst 11643 52 1 2731 11645
subst 11619 11620 11551 11641 11646
spec 2743 11543 2745
subst 11614 11616 11551 11647 11648
refl 11611
law 11650
subst 11613 11605 11551 11649 11651
+ 1 11608
= 11609 11653
= 11607 1
* 51 11543
+ 2384 11656
* 51 11547
+ 2384 11658
= 11659 1
+ 51 11656
+ 51 11658
= 11662 289
= 11658 1
* 51 11542
+ 55 11665
* 51 11546
+ 218 11667
= 11668 1
+ 1 11665
+ 5 11667
= 11671 8
= 11667 1
* 51 11338
+ 55 11674
* 51 397
+ 218 11676
= 11677 1
+ 1 11674
+ 5 11676
= 11680 8
spec 56 11338 1200
refl 11679
law 11683
subst 11681 11674 11338 11682 11684
+ 1 11676
= 11677 11686
refl 11675
law 11688
subst 11687 55 1 2761 11689
subst 11678 11679 11542 11685 11690
spec 2406 1 2407
spec 2405 11338 11692
subst 11673 11675 11542 11691 11693
refl 11670
law 11695
subst 11672 11665 11542 11694 11696
+ 1 11667
= 11668 11698
refl 11666
law 11700
subst 11699 55 1 2761 11701
subst 11669 11670 11543 11697 11702
spec 2405 11542 11692
subst 11664 11666 11543 11703 11704
refl 11661
law 11706
subst 11663 11656 11543 11705 11707
+ 1 11658
= 11659 11709
refl 11657
law 11711
subst 11710 2384 51 2395 11712
subst 11660 11661 11544 11708 11713
spec 2402 11543 2408
subst 11655 11657 11544 11714 11715
refl 11606
law 11717
subst 11654 11604 11544 11716 11718
subst 11610 11611 11552 11652 11719
spec 1436 1 1437
spec 1435 11544 11721
subst 11550 11606 11552 11720 11722
subst 11550 11552 11353 11603 11723
* 289 11355
* 1432 11358
= 11726 1433
= 11358 1
* 289 289
* 1432 1432
= 11730 1
+ 289 11542
spec 2369 11542 10589
* 1 289
+ 2400 11734
* 51 1432
* 5 1432
+ 11736 11737
= 11738 1
+ 289 11734
+ 1432 11737
= 11741 2367
= 11737 1
+ 52 11338
+ 2725 397
+ 1 397
= 11745 11746
refl 11744
law 11748
subst 11747 52 1 2731 11749
spec 2743 1 2745
subst 11743 11744 11542 11750 11751
refl 11740
law 11753
subst 11742 11734 11542 11752 11754
+ 1 11737
= 11738 11756
= 11736 1
+ 2384 218
= 11759 1
+ 51 55
+ 51 218
= 11762 289
refl 11761
law 11764
subst 11763 55 1 2761 11765
= 11759 2765
refl 2401
law 11768
subst 11767 2384 51 2395 11769
subst 11760 11761 289 11766 11770
spec 2402 1 2408
subst 11758 2401 289 11771 11772
refl 11735
law 11774
subst 11757 2400 289 11773 11775
subst 11739 11740 11732 11755 11776
spec 1435 289 11721
subst 11731 11735 11732 11777 11778
subst 11731 11732 11544 11733 11779
* 289 193
* 1432 6
= 11782 1433
refl 11781
law 11784
subst 11783 193 289 10611 11785
* 1 6
= 11358 11787
refl 11355
law 11789
subst 11788 193 289 10611 11790
subst 11728 11781 11729 11786 11791
subst 11728 11729 11544 11780 11792
refl 11725
law 11794
subst 11727 11355 11544 11793 11795
* 1 11358
= 11359 11797
refl 11356
law 11799
subst 11798 193 289 10611 11800
subst 11541 11725 11545 11796 11801
subst 11541 11545 11353 11724 11802
refl 11357
law 11804
subst 11540 11356 11353 11803 11805
subst 11362 11522 11363 11539 11806
subst 11362 11363 11354 11521 11807
subst 11361 11357 11354 11808 11805
+ 51 289
+ 51 11542
* 11810 11811
+ 51 1432
+ 51 11546
* 11813 11814
= 11815 1
+ 1 11551
+ 51 11817
+ 11811 11818
+ 5 11553
+ 51 11820
+ 11814 11821
= 11822 1
+ 11542 11818
+ 51 11824
+ 11546 11821
+ 51 11826
= 11827 289
= 11826 1
+ 11338 11818
+ 1 11830
+ 397 11821
+ 5 11832
= 11833 8
= 11832 1
+ 11338 11817
+ 51 11836
+ 397 11820
+ 51 11838
= 11839 289
= 11838 1
spec 11575 11551 11576
subst 11841 11569 11351 11580 11842
refl 11837
law 11844
subst 11840 11836 11351 11843 11845
spec 11411 11817 11418
subst 11835 11837 11379 11846 11847
refl 11831
law 11849
subst 11834 11830 11379 11848 11850
spec 11582 11818 11583
subst 11829 11831 11380 11851 11852
subst 11829 11380 11353 11381 11853
refl 11825
law 11855
subst 11828 11824 11353 11854 11856
+ 11814 1
+ 51 11581
= 11858 11859
spec 2370 11542 2371
spec 11860 11818 11861
subst 11823 11825 11354 11857 11862
* 51 11811
* 289 11811
+ 11864 11865
* 51 11814
* 1432 11814
+ 11867 11868
= 11869 1
+ 11811 11865
+ 11814 11868
= 11872 11858
= 11868 1
+ 1 11347
+ 11811 11875
+ 5 11364
+ 11814 11877
= 11878 1
+ 11542 11875
+ 51 11880
+ 11546 11877
+ 51 11882
= 11883 289
= 11882 1
+ 11338 11875
+ 1 11886
+ 397 11877
+ 5 11888
= 11889 8
spec 11575 11347 11576
refl 11887
law 11892
subst 11890 11886 11551 11891 11893
spec 11582 11875 11583
subst 11885 11887 11817 11894 11895
refl 11881
law 11897
subst 11884 11880 11817 11896 11898
spec 11860 11875 11861
subst 11879 11881 11818 11899 11900
* 1 11811
+ 11864 11902
* 5 11814
+ 11867 11904
= 11905 1
+ 11811 11902
+ 11814 11904
= 11908 11858
= 11904 1
+ 52 11624
+ 2725 11626
= 11912 1
+ 1 11624
+ 5 11626
= 11915 8
refl 11914
law 11917
subst 11916 11624 11347 11633 11918
+ 1 11626
= 11912 11920
refl 11911
law 11922
subst 11921 52 1 2731 11923
subst 11913 11914 11875 11919 11924
spec 2743 11542 2745
subst 11910 11911 11875 11925 11926
refl 11907
law 11928
subst 11909 11902 11875 11927 11929
+ 1 11904
= 11905 11931
= 11867 1
+ 2384 11665
+ 2384 11667
= 11935 1
+ 51 11665
+ 51 11667
= 11938 289
refl 11937
law 11940
subst 11939 11665 11542 11694 11941
= 11935 11698
refl 11934
law 11944
subst 11943 2384 51 2395 11945
subst 11936 11937 11811 11942 11946
spec 2402 11542 2408
subst 11933 11934 11811 11947 11948
refl 11903
law 11950
subst 11932 11864 11811 11949 11951
subst 11906 11907 11876 11930 11952
spec 1435 11811 11721
subst 11874 11903 11876 11953 11954
subst 11874 11876 11818 11901 11955
refl 11871
law 11957
subst 11873 11865 11818 11956 11958
+ 1 11868
= 11869 11960
refl 11866
law 11962
subst 11961 11864 11811 11949 11963
subst 11870 11871 11819 11959 11964
* 11813 1
+ 55 1433
= 11966 11967
spec 1436 289 1437
spec 11968 11811 11969
subst 11816 11866 11819 11965 11970
subst 11816 11819 11354 11863 11971
* 193 1
s 11973
* 11810 11974
* 11813 11344
= 11976 11966
= 11344 1
+ 11542 51
+ 11546 51
= 11980 1
+ 51 11338
+ 1 11982
spec 9471 11338 9473
+ 11338 51
+ 1 11985
+ 397 51
+ 5 11987
= 11988 8
= 11409 11746
spec 15 11338 1200
spec 11990 51 11991
refl 11986
law 11993
subst 11989 11985 11982 11992 11994
spec 11582 51 11583
subst 11981 11986 11983 11995 11996
subst 11981 11983 11811 11984 11997
s 11542
= 1 11980
+ 11542 0
s 12001
+ 11546 0
s 12003
= 12004 193
add0 11542
law 12006
refl 12002
law 12008
subst 12005 12001 11542 12007 12009
addS 11542 0
law 12011
subst 11981 12002 11999 12010 12012
refl 11979
law 12014
subst 12000 11979 11999 12013 12015
= 11344 193
= 11343 1
* 289 1
* 1432 5
= 12020 1
+ 55 11338
+ 218 397
= 12023 11746
refl 12022
law 12025
subst 12024 55 1 2761 12026
spec 1435 1 11721
subst 12021 12022 11542 12027 12028
= 11343 64
refl 11973
law 12031
subst 12030 193 289 10611 12032
subst 12018 12019 11542 12029 12033
refl 11974
law 12035
subst 12017 11973 11542 12034 12036
subst 11978 11999 11979 12016 12037
subst 11978 11979 11811 11998 12038
refl 11975
law 12040
subst 11977 11974 11811 12039 12041
* 1 11344
= 11345 12043
s 193
= 4891 1
+ 289 51
+ 1432 51
= 12048 1
+ 51 10593
+ 51 1243
= 12051 289
refl 12050
law 12053
subst 12052 10593 289 10595 12054
spec 2369 51 10589
subst 12049 12050 11810 12055 12056
s 289
= 1 12048
+ 289 0
s 12060
+ 1432 0
s 12062
= 12063 193
add0 289
law 12065
refl 12061
law 12067
subst 12064 12060 289 12066 12068
addS 289 0
law 12070
subst 12049 12061 12058 12069 12071
refl 12047
law 12073
subst 12059 12047 12058 12072 12074
= 4891 193
refl 12045
law 12077
subst 12076 193 289 10611 12078
subst 12046 12058 12047 12075 12079
subst 12046 12047 11810 12057 12080
* 12045 11974
refl 12082
law 12083
subst 12044 12045 11810 12081 12084
subst 11346 11975 11812 12042 12085
subst 11346 11812 11354 11972 12086
subst 11346 11354 11357 11809 12087
subst 11341 193 5 11342 12088
mp 11334 11335 12089
intro 12090
mp 11331 1200 12091
intro 12092
gen 12093
mp 196 11324 12094
intro 12095
dne 12096
intro 12097
gen 12098
mp 405 11322 12099
intro 12100
spec 198 1 1200
= 0 1
imp 12103 89
imp 302 12104
spec 189 0 1200
spec 12105 1 12106
mp 302 12107 1200
subst 3154 1 0 1200 3174
mp 12103 12108 12109
intro 12110
mp 192 12102 12111
intro 12112
gen 12113
mp 396 12101 12114
intro 12115
imp 383 89
all 12117
= 6626 17
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 673 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
* 193 5
spec 373 12129 1200
spec 12128 17 12130
imp 681 89
all 12132
imp 12133 89
spec 12132 1 1200
imp 6633 681
* 438 1
+ 12137 5
= 12138 569
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 4358 12143
imp 12144 89
imp 12145 4367
all 12146
= 376 576
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 242 12152
imp 12153 89
= 576 244
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 242 12159
imp 12160 89
imp 12154 12161
all 12162
all 12163
spec 387 112 1200
spec 12164 17 12165
spec 12147 5 12166
spec 12136 1 12167
mp 383 12168 1200
mp 251 12135 12169
intro 12170
mp 12134 1200 12171
intro 12172
gen 12173
mp 12118 12131 12174
intro 12175
dne 12176
gen 12177
gen 12178
gen 12179
mp 394 12116 12180
intro 12181
mp 382 1200 6772
intro 12183
dne 12184
mp 242 1200 12185
mp 380 1200 1200
intro 12187
intro 12188
mp 382 1200 12189
intro 12190
dne 12191
spec 521 1 1200
= 252 1
= 1 6785
subst 12195 376 127 1200 6796
subst 12194 376 244 6797 12196
mp 245 12193 12197
intro 12198
mp 523 1200 12199
intro 12200
gen 12201
mp 379 12192 12202
intro 12203
dne 12204
mp 248 12186 12205
intro 12206
intro 12207
gen 12208
gen 12209
gen 12210
gen 12211
mp 388 12182 12212
intro 12213
= 362 168
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 360 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 372 12224
all 12225
= 7 168
imp 12227 89
all 12228
imp 12229 89
+ 11325 5
= 12231 0
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12230 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
ind 372
+ 58 0
= 12243 0
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 293 12248
imp 12249 89
spec 12239 0 1200
mp 293 1200 10535
* 193 0
+ 12253 0
= 12254 0
spec 12245 0 1200
* 6 0
+ 12257 0
= 12258 1
mul0 193
law 12260
add0 12253
law 12262
subst 12259 12253 0 12261 12263
mp 12255 12256 12264
intro 12265
mp 12247 12252 12266
intro 12267
mp 12250 12251 12268
intro 12269
mp 12241 12242 12270
+ 628 5
= 12272 356
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 9635 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
mp 366 1200 1200
intro 12283
intro 12284
mp 368 1200 12285
intro 12286
dne 12287
+ 6833 5
= 12289 618
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 9726 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
= 6 356
imp 12300 89
= 4581 618
imp 12302 89
all 12303
imp 12304 89
+ 628 168
= 12306 356
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12305 12311
imp 12312 89
spec 12297 6 1200
imp 10564 89
= 4586 5
imp 12316 89
all 12317
imp 12318 89
imp 12315 12319
imp 1148 12320
spec 210 6 1200
spec 12321 356 12322
mp 5947 12323 1200
mp 12301 12324 1200
mp 12305 1200 12325
+ 361 6
= 12327 168
spec 12308 1 1200
+ 625 168
= 12330 1
s 362
s 6818
= 12333 193
refl 12332
law 12335
subst 12334 362 17 1200 12336
addS 361 5
law 12338
subst 12331 12332 168 12337 12339
mp 12328 12329 12340
intro 12341
mp 12310 12326 12342
intro 12343
mp 12313 12314 12344
intro 12345
mp 12299 1200 12346
intro 12347
+ 628 0
= 12349 356
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 7578 12354
imp 12355 89
spec 12297 0 1200
spec 293 112 1200
mp 7578 1200 12358
* 356 193
+ 12360 0
= 12361 168
spec 12351 193 1200
+ 7256 0
= 12364 1
+ 361 356
= 7101 1
+ 64 1
+ 64 168
= 12368 12369
= 1 618
= 1 168
refl 6
law 12373
subst 12372 6 356 1200 12374
refl 356
law 12376
subst 12371 356 6 12375 12377
+ 58 6
refl 12379
law 12380
subst 12370 6 356 12378 12381
subst 12367 12327 168 12340 12382
mulS 356 1
law 12384
add0 12360
law 12386
subst 12365 12360 12366 12385 12387
subst 12365 12366 168 12383 12388
mp 12362 12363 12389
intro 12390
mp 12353 12359 12391
intro 12392
mp 12356 12357 12393
intro 12394
mp 12299 1200 12395
intro 12396
mp 12301 12348 12397
intro 12398
dne 12399
mp 12299 1200 12400
intro 12401
gen 12402
mp 365 12288 12403
intro 12404
dne 12405
intro 12406
mp 368 1200 6991
intro 12408
dne 12409
mp 360 12407 12410
mp 12282 1200 12411
intro 12412
gen 12413
mp 371 1200 12414
intro 12415
dne 12416
intro 12417
gen 12418
mp 12226 12271 12419
gen 12420
mp 374 12214 12421
intro 12422
= 8 356
imp 12424 89
all 12425
imp 12426 89
imp 12427 341
imp 302 12428
all 12429
imp 12430 345
imp 12431 89
imp 12432 89
imp 302 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 353 12438
all 12439
= 8 0
imp 12441 89
all 12442
imp 12443 89
imp 12444 341
imp 302 12445
all 12446
imp 12447 200
imp 12448 89
imp 12449 89
imp 302 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
ind 353
= 59 168
imp 12457 89
all 12458
imp 12459 89
imp 12444 12460
imp 302 12461
all 12462
imp 102 89
imp 12463 12464
imp 12465 89
imp 12466 89
imp 293 12467
imp 12468 89
spec 12453 193 1200
= 289 0
imp 12471 89
all 12472
imp 12473 89
spec 181 0 1200
imp 108 302
imp 298 12476
all 12477
spec 125 51 1200
spec 12478 1 12479
spec 12477 0 12480
mp 302 12481 1200
mp 12444 12482 1200
mp 12474 12475 12483
intro 12484
dne 12485
intro 12486
intro 12487
gen 12488
mp 12463 1200 12489
mp 102 12490 6608
intro 12491
mp 12466 12252 12492
intro 12493
mp 12469 12470 12494
intro 12495
mp 12455 12456 12496
= 8 618
imp 12498 89
all 12499
imp 12500 89
imp 12501 341
imp 302 12502
all 12503
imp 692 89
imp 12504 12505
imp 12506 89
imp 12507 89
imp 302 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
* 5 168
= 289 12514
imp 12515 89
all 12516
imp 12517 89
* 17 356
= 59 12519
imp 12520 89
all 12521
imp 12522 89
imp 12427 12523
imp 302 12524
all 12525
= 113 12514
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12526 12531
imp 12532 89
imp 12533 89
imp 12518 12534
imp 12535 89
spec 12511 11787 1200
= 289 168
imp 12538 89
all 12539
imp 12540 89
spec 309 1 1200
spec 308 6 12542
mp 302 12543 1200
spec 293 5 1200
mp 12541 12544 12545
mp 12518 1200 12546
imp 12372 89
= 70 112
imp 12549 89
all 12550
imp 12551 89
= 70 148
imp 12553 89
all 12554
imp 12555 89
imp 12552 12556
spec 322 1 1200
spec 321 5 12558
spec 12557 168 12559
imp 421 473
imp 302 12561
spec 12562 1 1200
mp 302 12563 1200
spec 324 17 9849
spec 209 168 7353
mp 12427 12566 1200
mp 12548 12567 1200
mp 360 12565 12568
mp 337 12564 12569
mp 341 12560 12570
mp 12523 1200 12571
intro 12572
= 64 12514
spec 12521 5 1200
= 4237 12519
subst 3154 1 168 1200 3174
* 1 356
= 361 12578
spec 66 168 1200
spec 12579 5 12580
subst 12576 168 1 12577 12581
mp 12574 12575 12582
intro 12583
mp 12523 1200 12584
intro 12585
mp 12548 12573 12586
intro 12587
dne 12588
intro 12589
intro 12590
gen 12591
mp 12526 1200 12592
= 8 12514
imp 12594 89
all 12595
imp 12596 89
spec 5736 1 5737
spec 7520 11787 12598
mp 121 12599 1200
spec 332 1 1200
spec 331 6 12601
mp 12541 12602 12545
mp 12597 12600 12603
mp 12530 12593 12604
intro 12605
mp 12533 12547 12606
intro 12607
mp 12536 12537 12608
intro 12609
intro 12610
mp 121 1200 1200
intro 12612
intro 12613
mp 346 1200 12614
intro 12615
dne 12616
mp 121 12611 12617
intro 12618
mp 344 1200 1200
intro 12620
intro 12621
mp 346 1200 12622
intro 12623
dne 12624
mp 344 12619 12625
intro 12626
mp 347 1200 1200
intro 12628
intro 12629
mp 349 1200 12630
intro 12631
dne 12632
mp 347 12627 12633
intro 12634
mp 349 1200 5904
intro 12636
dne 12637
mp 302 12635 12638
intro 12639
mp 350 12640 1200
mp 12513 1200 12641
intro 12642
gen 12643
mp 352 1200 12644
intro 12645
dne 12646
intro 12647
gen 12648
mp 12440 12497 12649
gen 12650
mp 355 12423 12651
intro 12652
+ 8059 1
= 12654 69
imp 12655 89
all 12656
imp 12657 89
= 25 8059
imp 12659 89
all 12660
imp 12661 89
= 113 1474
imp 12663 89
all 12664
imp 12665 89
+ 1474 1
= 12667 5
imp 12668 89
all 12669
imp 12670 89
imp 12671 121
imp 12666 12672
spec 7521 2725 7522
spec 12673 59 12674
= 5 2725
spec 7360 2725 7361
= 1 8059
refl 2725
law 12679
subst 12678 2725 5 8082 12680
mp 12676 12677 12681
mp 12662 12675 12682
= 12667 148
imp 12684 89
all 12685
imp 12686 89
imp 302 12687
imp 9657 12688
= 147 4171
imp 12690 89
all 12691
imp 12692 89
imp 108 12693
imp 7570 12694
all 12695
spec 4202 5 4203
spec 12696 51 12697
spec 12689 1 12698
mp 5939 12699 5941
mp 302 12700 1200
mp 12658 12683 12701
intro 12702
gen 12703
gen 12704
mp 333 12653 12705
intro 12706
+ 2005 1
= 12708 1243
imp 12709 89
all 12710
imp 12711 89
= 8733 18
imp 12713 89
all 12714
imp 12715 89
imp 12716 7518
all 12717
spec 166 5 1200
spec 12718 1 12719
spec 164 51 12720
= 169 1243
imp 12722 89
all 12723
imp 12724 89
= 12708 168
imp 12726 89
all 12727
imp 12728 89
+ 1365 1
= 12730 356
imp 12731 89
all 12732
imp 12733 89
= 12730 5
imp 12735 89
all 12736
imp 12737 89
imp 1148 12738
imp 12734 12739
+ 1159 1
= 12741 17
imp 12742 89
all 12743
imp 12744 89
= 12741 5
imp 12746 89
all 12747
imp 12748 89
imp 108 12749
imp 12745 12750
all 12751
spec 125 1243 1200
spec 12752 6 12753
spec 12740 10593 12754
= 1243 6
imp 10567 12738
spec 110 1243 1200
spec 12757 6 12758
subst 12372 6 1432 10582 12374
subst 10567 1432 6 12760 10565
mp 12756 12759 12761
mp 12729 12755 12762
= 7 1243
imp 12764 89
all 12765
imp 12766 89
= 722 168
imp 12768 89
all 12769
imp 12770 89
imp 186 1148
imp 12771 12772
spec 3729 193 3730
spec 12773 10593 12774
mp 173 12775 1200
= 193 10593
imp 10592 186
spec 110 193 1200
spec 12778 10593 12779
subst 10596 10593 289 10595 10609
subst 10592 289 10593 12781 10611
mp 12777 12780 12782
mp 12767 12776 12783
mp 12725 12763 12784
mp 12712 12721 12785
intro 12786
gen 12787
gen 12788
mp 326 12707 12789
intro 12790
= 1493 406
imp 12792 89
all 12793
imp 12794 89
* 112 64
= 12796 69
spec 12793 64 1200
* 127 8666
= 12799 1
* 311 5
* 4171 17
= 12802 4237
refl 12801
law 12804
subst 12803 311 17 1200 12805
= 1 12802
spec 9349 1 9350
spec 8897 5 12808
subst 12807 12801 12796 12809 12805
subst 12800 12801 69 12806 12810
mp 12797 12798 12811
intro 12812
mp 12795 1200 12813
intro 12814
gen 12815
mp 314 1200 12816
intro 12817
dne 12818
intro 12819
gen 12820
gen 12821
gen 12822
mp 323 12791 12823
intro 12824
+ 2384 1
= 12826 69
imp 12827 89
all 12828
imp 12829 89
= 289 2384
imp 12831 89
all 12832
imp 12833 89
= 12826 5
imp 12835 89
all 12836
imp 12837 89
imp 12838 302
imp 12834 12839
spec 12478 2384 12479
spec 12840 59 12841
= 51 2384
= 51 1
imp 12844 302
spec 110 51 1200
spec 12845 2384 12846
= 1 2384
refl 2384
law 12849
subst 12848 2384 51 2395 12850
mp 12843 12847 12851
mp 12834 12842 12852
= 12826 148
imp 12854 89
all 12855
imp 12856 89
imp 302 12857
imp 550 12858
= 7589 4171
imp 12860 89
all 12861
imp 12862 89
imp 108 12863
imp 417 12864
all 12865
spec 7604 5 7605
spec 12866 51 12867
spec 12859 1 12868
mp 298 12869 1200
mp 302 12870 1200
mp 12830 12853 12871
intro 12872
intro 12873
gen 12874
gen 12875
mp 310 12825 12876
intro 12877
imp 97 293
spec 175 0 1200
spec 12879 1 12880
mp 97 12881 9617
gen 12882
mp 294 12878 12883
intro 12884
= 51 225
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 223 12890
imp 12891 89
= 51 244
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 242 12897
imp 12898 89
s 9137
+ 12900 1
= 12901 258
imp 12902 89
all 12903
imp 12904 89
+ 263 9137
= 51 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12905 12911
imp 12912 89
imp 12899 12913
imp 236 12914
all 12915
all 12916
imp 12892 89
imp 12917 12918
imp 12919 89
imp 12920 89
imp 12892 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
spec 285 51 1200
s 2384
= 217 12928
imp 12929 89
all 12930
imp 12931 89
* 1 12928
+ 12933 51
= 51 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 12932 12939
imp 12940 89
* 168 51
s 12942
= 7 12943
imp 12944 89
all 12945
imp 12946 89
* 1 12943
+ 12948 5
= 51 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12947 12954
imp 12955 89
s 1107
+ 12957 1
* 256 51
s 12959
= 12958 12960
imp 12961 89
all 12962
imp 12963 89
* 1 12960
+ 12965 1107
= 51 12966
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12964 12971
imp 12972 89
imp 12956 12973
imp 236 12974
all 12975
all 12976
imp 12941 89
imp 12977 12978
imp 12979 89
imp 12980 89
imp 12941 12981
imp 12982 89
spec 12924 51 1200
+ 216 0
= 12985 12928
spec 12930 0 1200
= 12985 1
= 1 12928
= 12928 1
= 12928 193
refl 12928
law 12992
subst 12991 2384 51 2395 12993
subst 12990 216 1407 1458 12994
subst 12989 12928 1407 12995 12993
+ 1407 0
add0 1407
law 12998
= 12985 1636
refl 12985
law 13001
subst 13000 216 1407 1458 13002
subst 12988 12997 1407 12999 13003
subst 12988 1407 12928 12996 13004
mp 12986 12987 13005
intro 13006
mp 12932 1200 13007
* 0 12928
+ 13009 51
= 51 13010
spec 12936 0 1200
= 1 13010
= 13010 1
+ 0 51
spec 3 51 1200
= 13010 10593
= 13009 1
* 0 1407
spec 49 1407 1200
= 13009 48
refl 13009
law 13022
subst 13021 12928 1407 12995 13023
subst 13018 13019 0 13020 13024
refl 13010
law 13026
subst 13017 13009 0 13025 13027
subst 13014 13015 51 13016 13028
subst 13013 13010 51 13029 13027
mp 13011 13012 13030
intro 13031
mp 12938 13008 13032
intro 13033
mp 12941 1200 13034
mp 12977 1200 6003
mp 12941 13036 13034
intro 13037
mp 12980 13035 13038
intro 13039
mp 12983 12984 13040
intro 13041
mp 12926 12927 13042
intro 13043
gen 13044
mp 288 12885 13045
intro 13046
spec 3729 1 3730
spec 9611 5 13048
spec 4872 1 4873
mp 108 13050 1200
mp 187 13051 1200
mp 186 13049 13052
mp 204 13053 1200
mp 5984 5985 13054
intro 13055
dne 13056
intro 13057
intro 13058
gen 13059
gen 13060
mp 215 13047 13061
intro 13062
mp 192 12102 1200
= 619 112
imp 13065 89
all 13066
imp 13067 89
spec 13066 1 1200
+ 618 5
= 13070 1
= 1 133
refl 135
law 13073
subst 13072 135 17 1200 13074
subst 3360 17 135 13075 3368
= 13070 128
+ 51 2010
+ 112 193
+ 127 6
= 1 13080
= 13080 1
+ 112 289
+ 127 1432
= 13084 1
+ 51 113
+ 51 5557
= 13087 289
spec 1370 1 1371
refl 13086
law 13090
subst 13088 113 2010 13089 13091
spec 1356 1 1363
subst 13085 13086 13078 13092 13093
= 13080 128
refl 13079
law 13096
subst 13095 193 289 10611 13097
subst 13082 13083 13078 13094 13098
subst 13081 13079 13078 13099 13097
+ 1352 1
+ 2145 5
= 13102 1
spec 2366 1 2372
subst 13103 13086 13078 13092 13104
= 13070 13
refl 722
law 13107
subst 13106 356 1352 2441 13108
subst 13071 13101 13078 13105 13109
subst 13071 13078 13079 13100 13110
subst 13077 193 5 11342 13111
subst 13071 135 17 13076 13112
mp 900 13069 13113
intro 13114
mp 13068 1200 13115
intro 13116
gen 13117
mp 196 13064 13118
intro 13119
dne 13120
mp 903 1200 13121
intro 13122
= 112 113
= 1 2017
refl 2015
law 13126
subst 13125 2015 17 2021 13127
subst 13124 0 1 12109 13128
subst 4012 25 5 1200 13129
mp 37 1200 13130
intro 13131
dne 13132
mp 903 1200 13133
intro 13134
mp 192 13123 13135
intro 13136
dne 13137
mp 903 1200 13138
intro 13139
gen 13140
mp 107 1200 13141
intro 13142
dne 13143
intro 13144
intro 13145
gen 13146
gen 13147
mp 211 13063 13148
intro 13149
imp 186 89
= 8 168
imp 13152 89
all 13153
imp 13154 89
imp 13151 13155
all 13156
imp 206 13157
all 13158
imp 97 89
imp 13160 12444
all 13161
ind 206
mp 97 1200 9617
intro 13164
dne 13165
intro 13166
gen 13167
mp 13162 13163 13168
= 25 356
imp 13170 89
all 13171
imp 13172 89
spec 175 1 1200
spec 174 17 13174
imp 12505 421
spec 13176 1 1200
= 619 6
imp 13178 89
all 13179
imp 13180 89
imp 692 13181
spec 175 17 1200
spec 13182 1 13183
mp 121 13184 1200
subst 2561 193 5 11342 13185
mp 903 1200 13186
intro 13187
mp 345 13177 13188
mp 337 13175 13189
subst 12501 193 5 11342 13190
mp 13173 1200 13191
intro 13192
gen 13193
mp 196 13064 13194
intro 13195
dne 13196
mp 13155 1200 13197
intro 13198
spec 97 6 1200
subst 12427 0 1 12109 13200
mp 13155 1200 13201
intro 13202
mp 192 13199 13203
intro 13204
dne 13205
intro 13206
gen 13207
intro 13208
gen 13209
mp 13159 13169 13210
mp 207 13150 13211
intro 13212
= 193 0
imp 13214 89
= 6 193
imp 13216 89
all 13217
imp 13218 89
imp 13215 13219
imp 198 13220
all 13221
= 0 0
imp 13223 89
= 0 193
imp 13225 89
all 13226
imp 13227 89
imp 13224 13228
ind 198
refl 0
law 13231
mp 13223 1200 13232
intro 13233
dne 13234
intro 13235
mp 13229 13230 13236
= 193 193
spec 13217 1 1200
refl 193
law 13240
mp 13238 13239 13241
intro 13242
intro 13243
intro 13244
gen 13245
mp 13222 13237 13246
mp 199 13213 13247
intro 13248
mp 186 13049 1200
spec 109 5 1790
subst 2636 5 1 1200 2717
mp 3154 13251 13252
mp 204 13250 13253
mp 5984 5985 13254
intro 13255
intro 13256
gen 13257
gen 13258
mp 190 13249 13259
intro 13260
nz 1
law 13262
+ 5 193
= 13264 10568
+ 1 6
= 13266 1636
= 6 0
imp 13267 13268
+ 1 168
= 13270 13
= 168 5
imp 13271 13272
all 13273
spec 46 193 1200
spec 13274 0 13275
spec 13269 5 13276
+ 17 6
= 13278 1
= 1 2015
refl 10568
law 13281
subst 13280 10568 5 10572 13282
subst 10549 5 10568 13283 1200
+ 17 1432
= 13285 1
+ 17 289
= 13287 10558
spec 8273 51 8274
spec 13288 1 13289
subst 13286 2368 10546 10556 13290
= 13278 25
refl 13264
law 13293
subst 13292 193 289 10611 13294
subst 13279 9470 10546 13291 13295
subst 13279 10546 7 10587 13296
subst 13279 7 10568 13284 13297
mp 13265 13277 13298
mp 13214 13263 13299
mp 89 1200 13300
intro 13301
gen 13302
mp 179 1200 13303
intro 13304
dne 13305
intro 13306
gen 13307
mp 182 13261 13308
intro 13309
spec 12769 1 1200
+ 356 5
= 13312 193
= 1 135
refl 25
law 13315
subst 13314 25 5 1200 13316
subst 2636 5 25 13317 2717
= 13312 1
+ 51 42
s 25
s 135
= 1 13322
= 13322 1
+ 42 51
+ 5 112
+ 13326 51
= 13327 1
+ 1 2007
spec 9471 17 9473
+ 1 2005
+ 5 1365
= 13332 8
refl 13331
law 13334
subst 13333 2005 2007 2013 13335
+ 13326 1
= 13337 8271
spec 22 17 8006
spec 13338 51 13339
subst 13328 13331 13329 13336 13340
subst 13328 13329 13320 13330 13341
s 42
= 1 13327
+ 42 0
s 13345
+ 13326 0
s 13347
= 13348 193
add0 42
law 13350
refl 13346
law 13352
subst 13349 13345 42 13351 13353
addS 42 0
law 13355
subst 13328 13346 13343 13354 13356
refl 13325
law 13358
subst 13344 13325 13343 13357 13359
= 13322 193
spec 2011 1 2012
refl 13321
law 13363
subst 13361 25 42 13362 13364
subst 13324 13343 13325 13360 13365
subst 13324 13325 13320 13342 13366
subst 13323 13321 13320 13367 13364
+ 1352 5
= 13369 1
+ 51 135
= 13371 289
refl 10558
law 13373
subst 13372 25 42 13362 13374
= 13101 13086
spec 2370 17 2371
spec 13376 1 13377
subst 13370 10558 13320 13375 13378
= 13312 13
refl 169
law 13381
subst 13380 168 2007 2031 13382
subst 13319 10557 13320 13379 13383
subst 13319 13320 13321 13368 13384
subst 13313 25 5 13318 13385
mp 170 13311 13386
intro 13387
mp 12771 1200 13388
intro 13389
gen 13390
mp 107 1200 13391
intro 13392
dne 13393
intro 13394
gen 13395
gen 13396
mp 176 13310 13397
intro 13398
spec 130 1 1200
+ 113 5
= 13401 18
= 8733 113
= 5557 112
imp 13403 13404
= 5430 8
= 5429 5
imp 13406 13407
all 13408
spec 40 113 1200
spec 13409 17 13410
spec 13405 5 13411
+ 5557 17
= 13413 1
+ 1 13326
+ 133 5
= 1 13416
= 13416 1
+ 17 127
+ 13419 5
= 13420 1
+ 5 2010
spec 32 112 8289
+ 17 5557
= 13424 25
refl 8271
law 13426
subst 13425 113 2010 13089 13427
+ 13419 1
+ 17 128
= 13429 13430
spec 7963 112 7964
spec 13431 1 13432
subst 13421 8271 13422 13428 13433
subst 13421 13422 13415 13423 13434
= 13416 13
spec 1370 5 1371
refl 159
law 13438
subst 13436 135 13326 13437 13439
subst 13418 13337 13415 13435 13440
subst 13417 159 13415 13441 13439
+ 2010 5
+ 5 127
+ 13444 17
= 13445 1
+ 1 135
+ 5 133
= 13448 8
refl 13447
law 13450
subst 13449 135 13326 13437 13451
+ 13444 1
= 13453 8433
spec 22 112 8006
spec 13454 5 13455
subst 13446 13447 13415 13452 13456
= 13413 42
refl 13401
law 13459
subst 13458 113 2010 13089 13460
subst 13414 13443 13415 13457 13461
subst 13414 13415 159 13442 13462
subst 13414 159 18 1200 13463
mp 13402 13412 13464
mp 114 13400 13465
intro 13466
mp 132 1200 13467
intro 13468
gen 13469
mp 162 1200 13470
intro 13471
dne 13472
intro 13473
gen 13474
gen 13475
gen 13476
mp 167 13399 13477
intro 13478
+ 4149 1
= 13480 146
imp 13481 89
all 13482
imp 13483 89
* 569 127
+ 13485 1
= 13486 4149
imp 13487 89
all 13488
imp 13489 89
+ 1107 1493
+ 4149 13491
= 13492 146
spec 13488 13491 1200
+ 4393 64
+ 13485 13495
= 13496 1029
= 1 7850
refl 532
law 13499
subst 13498 532 127 1200 13500
subst 6787 127 532 13501 6789
* 7850 5
+ 4393 13503
+ 13485 13504
* 7850 1
= 13505 13506
= 1 5557
refl 113
law 13509
subst 13508 113 17 1200 13510
subst 3360 17 113 13511 3368
= 13505 1
+ 1107 854
+ 3217 13514
+ 64 13515
* 532 113
* 7850 5557
= 1 13518
= 13518 1
+ 5 252
* 13521 2010
+ 17 569
* 13523 13444
= 13524 1
+ 64 1107
+ 3217 854
+ 13526 13527
+ 8666 4393
+ 908 2800
+ 13529 13530
= 13531 1
+ 1107 13527
+ 64 13533
+ 4393 13530
+ 8666 13535
= 13536 8684
+ 4393 7933
+ 908 10000
= 13538 13539
spec 11013 3217 11014
spec 13540 854 13541
refl 13534
law 13543
subst 13537 13533 13515 13542 13544
+ 13529 1
+ 8666 10000
= 13546 13547
spec 8800 1107 8801
spec 13548 13527 13549
subst 13532 13534 13516 13545 13550
* 5 2010
* 252 2010
+ 13552 13553
* 17 13444
* 569 13444
+ 13555 13556
= 13557 1
+ 13526 13553
+ 13529 13556
= 13560 13546
= 13556 1
+ 1497 4149
+ 1271 13485
= 13564 1
+ 3217 4149
+ 908 13485
= 13567 7933
spec 8498 112 8499
refl 13566
law 13570
subst 13568 4149 854 13569 13571
+ 1 13485
= 13564 13573
refl 13563
law 13575
subst 13574 1497 3217 8500 13576
subst 13565 13566 13527 13572 13577
* 569 8
+ 1271 8497
= 13579 13580
* 576 8
* 576 5
+ 13583 11157
= 13582 13584
all 13585
spec 74 252 1200
spec 13586 1 13587
spec 13581 112 13588
subst 13562 13563 13527 13578 13589
refl 13559
law 13591
subst 13561 13553 13527 13590 13592
+ 1 13556
= 13557 13594
= 13555 1
+ 59 1107
+ 69 4393
= 13598 10855
refl 13597
law 13600
subst 13599 59 64 10056 13601
spec 8073 1 8074
spec 72 112 13603
subst 13596 13597 13526 13602 13604
refl 13554
law 13606
subst 13595 13552 13526 13605 13607
subst 13558 13559 13528 13593 13608
* 13523 1
+ 70 8497
= 13610 13611
* 135 1
+ 311 59
= 13613 13614
all 13615
spec 80 5 1200
spec 13616 252 13617
spec 13612 2010 13618
subst 13525 13554 13528 13609 13619
subst 13525 13528 13516 13551 13620
* 13521 113
* 13523 5557
= 13623 13610
refl 13622
law 13625
subst 13624 113 2010 13089 13626
* 1 5557
= 13518 13628
spec 8158 5 8159
refl 13517
law 13631
subst 13629 532 13521 13630 13632
subst 13520 13622 13522 13627 13633
subst 13520 13522 13516 13621 13634
subst 13519 13517 13516 13635 13632
+ 3217 1107
+ 64 13637
+ 854 13638
+ 908 4393
+ 8666 13640
+ 2800 13641
= 13642 1
+ 854 13637
+ 64 13644
+ 2800 13640
+ 8666 13646
= 13647 8684
= 13646 1
+ 854 1107
+ 3217 13650
+ 2800 4393
+ 908 13652
= 13653 7933
+ 2800 1
+ 1 2800
= 13655 13656
spec 15 854 1200
spec 13657 1107 13658
refl 13651
law 13660
subst 13654 13650 13514 13659 13661
+ 2800 7933
+ 908 13655
= 13663 13664
+ 4328 8
+ 4328 1
+ 5 13667
= 13666 13668
all 13669
spec 34 854 1200
spec 13670 3217 13671
spec 13665 1107 13672
subst 13649 13651 13515 13662 13673
refl 13645
law 13675
subst 13648 13644 13515 13674 13676
+ 2800 8684
+ 8666 13655
= 13678 13679
spec 13670 64 13671
spec 13680 13637 13681
subst 13643 13645 13516 13677 13682
* 532 1
+ 1107 13684
+ 854 13685
+ 2800 13504
= 13687 13655
= 13504 1
+ 64 3217
+ 1107 13690
+ 8666 908
+ 4393 13692
= 13693 1
+ 1107 3217
+ 64 13695
+ 4393 908
+ 8666 13697
= 13698 8684
spec 10856 3217 10857
refl 13696
law 13701
subst 13699 13695 13637 13700 13702
+ 4393 8684
= 13704 13547
spec 11013 64 11014
spec 13705 3217 13706
subst 13694 13696 13638 13703 13707
= 13504 10000
= 13503 1
* 13521 1
* 13523 5
= 13712 1
+ 59 1497
+ 69 1271
= 13715 1
+ 64 1497
+ 8666 1271
= 13718 8684
refl 13717
law 13720
subst 13719 1497 3217 8500 13721
= 13715 8504
refl 13714
law 13724
subst 13723 59 64 10056 13725
subst 13716 13717 13690 13722 13726
spec 13612 1 13618
subst 13713 13714 13690 13727 13728
= 13503 64
refl 13684
law 13731
subst 13730 532 13521 13630 13732
subst 13710 13711 13690 13729 13733
refl 13685
law 13735
subst 13709 13684 13690 13734 13736
subst 13689 13691 13638 13708 13737
refl 13686
law 13739
subst 13688 13685 13638 13738 13740
+ 1 13504
= 13505 13742
+ 4149 13685
refl 13744
law 13745
subst 13743 4149 854 13569 13746
subst 13513 13686 13639 13741 13747
subst 13513 13639 13516 13683 13748
subst 13513 13516 13517 13636 13749
subst 13507 113 17 13512 13750
subst 13497 532 127 13502 13751
mp 13493 13494 13752
intro 13753
mp 13490 1200 13754
intro 13755
gen 13756
mp 116 1200 13757
intro 13758
dne 13759
mp 13484 1200 13760
intro 13761
gen 13762
mp 131 1200 13763
intro 13764
dne 13765
intro 13766
intro 13767
gen 13768
gen 13769
gen 13770
gen 13771
mp 158 13479 13772
intro 13773
+ 252 112
+ 13775 1
= 13776 133
imp 13777 89
all 13778
imp 13779 89
+ 569 127
+ 13781 1
= 13782 13775
imp 13783 89
all 13784
imp 13785 89
+ 13775 8
= 13787 133
spec 13784 8 1200
+ 13781 18
= 13790 2010
+ 7850 1
= 13790 13792
= 13790 1
+ 112 252
+ 5 13795
+ 1 13796
+ 532 113
+ 7850 5557
= 1 13799
= 13799 1
+ 13521 2010
+ 13523 13444
= 13803 1
+ 1 13795
+ 5 13805
spec 32 13795 8289
+ 252 2010
+ 5 13808
+ 569 13444
+ 17 13810
= 13811 25
= 13810 1
+ 1 13775
+ 5 13781
= 13815 8
spec 8158 112 8159
refl 13814
law 13818
subst 13816 13775 13795 13817 13819
+ 569 8
+ 5 2329
= 13821 13822
+ 576 8
+ 5 3711
= 13824 13825
all 13826
spec 34 252 1200
spec 13827 1 13828
spec 13823 112 13829
subst 13813 13814 13805 13820 13830
refl 13809
law 13832
subst 13812 13808 13805 13831 13833
+ 13523 1
+ 17 2329
= 13835 13836
spec 7963 252 7964
spec 13837 2010 13838
subst 13804 13809 13806 13834 13839
subst 13804 13806 13797 13807 13840
+ 13521 113
+ 13523 5557
= 13843 13835
refl 13842
law 13845
subst 13844 113 2010 13089 13846
+ 1 5557
= 13799 13848
refl 13798
law 13850
subst 13849 532 13521 13630 13851
subst 13801 13842 13802 13847 13852
subst 13801 13802 13797 13841 13853
subst 13800 13798 13797 13854 13851
+ 13795 13
+ 127 569
+ 13857 8015
= 13858 1
+ 1 13521
+ 112 13860
+ 5 13523
+ 127 13862
= 13863 1
+ 112 13521
+ 1 13865
+ 127 13523
+ 5 13867
= 13868 8
+ 127 25
= 13870 13430
spec 1361 5 1362
spec 13871 252 13872
refl 13866
law 13874
subst 13869 13865 13796 13873 13875
spec 8434 13521 8435
subst 13864 13866 13797 13876 13877
+ 252 13
+ 112 13879
+ 569 8015
+ 127 13881
= 13882 128
= 13881 1
+ 1 532
+ 5 7850
= 13886 8
refl 13885
law 13888
subst 13887 532 13521 13630 13889
spec 13823 5 13829
subst 13884 13885 13860 13890 13891
refl 13880
law 13893
subst 13883 13879 13860 13892 13894
+ 13857 1
+ 127 2329
= 13896 13897
spec 1381 252 1382
spec 13898 13 13899
subst 13859 13880 13861 13895 13900
subst 13859 13861 13797 13878 13901
+ 13795 8
+ 13857 18
= 13904 13896
refl 13903
law 13906
subst 13905 8 13 8231 13907
+ 1 18
= 13790 13909
refl 13787
law 13911
subst 13910 13775 13795 13817 13912
subst 13794 13903 13856 13908 13913
subst 13794 13856 13797 13902 13914
subst 13794 13797 13798 13855 13915
subst 13793 113 17 13512 13916
subst 13791 532 127 13502 13917
mp 13788 13789 13918
intro 13919
mp 13786 1200 13920
intro 13921
gen 13922
mp 116 1200 13923
intro 13924
dne 13925
mp 13780 1200 13926
intro 13927
gen 13928
mp 131 1200 13929
intro 13930
dne 13931
intro 13932
intro 13933
gen 13934
gen 13935
gen 13936
gen 13937
mp 145 13774 13938
intro 13939
= 8432 17
spec 4190 8 1200
+ 252 18
= 13943 1
= 13943 13
= 1 5429
subst 13946 5557 112 1200 5564
refl 112
law 13948
subst 9804 112 5557 13947 13949
+ 1 13444
+ 5429 5
= 1 13952
= 13952 1
+ 5740 5
= 13955 1
+ 5 1369
spec 32 127 8289
+ 17 532
= 13959 25
spec 2170 1 2171
refl 8433
law 13962
subst 13960 128 1369 13961 13963
+ 5740 1
+ 17 1358
= 13965 13966
spec 7963 127 7964
spec 13967 1 13968
subst 13956 8433 13957 13964 13969
subst 13956 13957 13951 13958 13970
= 13952 13
spec 2170 5 2171
refl 8733
law 13974
subst 13972 5557 13444 13973 13975
subst 13954 13453 13951 13971 13976
subst 13953 8733 13951 13977 13975
+ 127 13
+ 252 8015
= 13980 1
+ 5 5429
= 13982 8
refl 13848
law 13984
subst 13983 5557 13444 13973 13985
all 13823
spec 34 127 1200
spec 13987 1 13988
spec 1360 5 13989
subst 13981 13848 13951 13986 13990
= 13943 1358
refl 8432
law 13993
subst 13992 8 13 8231 13994
subst 13944 13979 13951 13991 13995
subst 13944 13951 8733 13978 13996
subst 13945 5557 112 13950 13997
subst 13944 113 17 13512 13998
mp 13941 13942 13999
intro 14000
mp 4192 1200 14001
intro 14002
gen 14003
mp 116 1200 14004
intro 14005
dne 14006
mp 7518 1200 14007
intro 14008
gen 14009
mp 116 1200 14010
intro 14011
dne 14012
intro 14013
intro 14014
gen 14015
gen 14016
gen 14017
mp 126 13940 14018
intro 14019
= 10568 1
spec 106 0 1200
= 2015 1
subst 14023 5 1 1200 10572
mp 14021 14022 14024
intro 14025
intro 14026
gen 14027
gen 14028
mp 111 14020 14029
intro 14030
= 10593 193
spec 100 51 1200
= 1 6
subst 14034 193 289 10611 13241
subst 10597 289 193 14035 10595
mp 14032 14033 14036
intro 14037
gen 14038
mp 103 14031 14039
intro 14040
spec 95 1 1200
spec 3 1 1200
mp 3 14042 14043
intro 14044
gen 14045
mp 98 14041 14046
intro 14047
= 1636 1
spec 90 0 1200
mp 14049 14050 10601
intro 14051
gen 14052
mp 93 14048 14053
intro 14054
* 69 193
* 5 193
* 17 14057
= 14056 14058
imp 84 14059
all 14060
* 59 0
* 1 0
* 5 14063
= 14062 14064
ind 84
* 69 0
= 14067 1
* 5 0
* 17 0
= 14070 70
= 1 14069
mul0 1
law 14073
refl 14063
law 14075
subst 14072 14063 0 14074 14076
refl 14069
law 14078
subst 14071 0 14063 14077 14079
= 1 14070
mul0 5
law 14082
subst 14081 14069 0 14083 14079
subst 12103 14069 14064 14080 14084
mul0 59
law 14086
subst 14068 0 14064 14085 14087
mp 14065 14066 14088
* 406 6
= 14090 1
+ 82 69
* 406 5
+ 14093 406
= 14094 1
+ 83 69
+ 11264 406
= 14097 1
+ 59 5
* 17 14099
+ 69 17
* 112 14101
= 14102 311
* 17 6
= 1 14104
mulS 5 1
law 14106
refl 14057
law 14108
subst 14105 14057 14099 14107 14109
refl 14100
law 14111
subst 14103 14099 14057 14110 14112
= 1 14102
* 112 4127
+ 11264 311
= 14115 14116
spec 8865 59 8866
spec 14117 5 14118
subst 14114 14100 14096 14119 14112
subst 14098 14100 14058 14113 14120
= 14094 10355
refl 14092
law 14123
subst 14122 82 83 1200 14124
subst 14095 14096 14058 14121 14125
mulS 69 1
law 14127
subst 14091 14092 14058 14126 14128
intro 14129
gen 14130
mp 14061 14089 14131
gen 14132
gen 14133
mp 87 14055 14134
intro 14135
+ 112 17
* 14137 5
= 14138 1
* 1 18
* 5 14137
= 14141 1
+ 4237 64
+ 1107 8666
= 14144 1
+ 70 64
+ 148 8666
+ 148 1
= 14147 14148
spec 66 1 1200
spec 65 5 14150
refl 14146
law 14152
subst 14149 64 59 14151 14153
+ 1 8666
= 14144 14155
spec 65 17 14150
refl 14143
law 14158
subst 14156 4237 70 14157 14159
subst 14145 14146 77 14154 14160
* 5 113
+ 1107 59
= 14162 14163
spec 73 17 2744
spec 14164 5 14165
subst 14142 14143 77 14161 14166
* 14137 1
* 1 14137
= 14168 14169
spec 66 18 1200
spec 14170 1 14171
subst 14139 14140 77 14167 14172
gen 14173
gen 14174
gen 14175
mp 81 14136 14176
intro 14177
* 17 13264
* 17 193
+ 69 14180
= 14179 14181
imp 72 14182
all 14183
* 5 1636
+ 59 14069
= 14185 14186
ind 72
* 17 10568
= 14189 1
= 69 1
+ 59 0
+ 69 0
= 14193 4127
refl 14192
law 14195
subst 14194 0 14069 14084 14196
= 1 14193
add0 59
law 14199
subst 14198 14192 59 14200 14196
subst 14191 14192 14186 14197 14201
= 14189 70
refl 14185
law 14204
subst 14203 1636 1 10601 14205
subst 14190 59 14186 14202 14206
mp 14187 14188 14207
* 112 13278
= 14209 1
* 17 9
s 18
* 112 14212
= 14213 1
+ 68 17
* 112 18
+ 14216 112
= 14217 1
+ 71 17
+ 406 148
+ 14220 112
= 14221 1
+ 70 17
+ 69 14223
+ 148 112
+ 406 14225
= 14226 4138
* 112 6
= 1 14228
mulS 17 1
law 14230
refl 14180
law 14232
subst 14229 14180 14223 14231 14233
refl 14224
law 14235
subst 14227 14223 14180 14234 14236
+ 14220 1
+ 406 14148
= 14238 14239
+ 8638 5
+ 14241 1
+ 8638 8
= 14242 14243
all 14244
spec 23 69 1200
spec 14245 70 14246
spec 14240 17 14247
subst 14222 14224 14181 14237 14248
= 14217 2010
refl 14215
law 14251
subst 14250 68 71 1200 14252
subst 14218 14219 14181 14249 14253
mulS 17 8
law 14255
subst 14214 14215 14181 14254 14256
= 14209 311
addS 5 1
law 14259
refl 14179
law 14261
subst 14258 13264 9 14260 14262
subst 14210 14211 14181 14257 14263
intro 14264
gen 14265
mp 14184 14208 14266
gen 14267
gen 14268
mp 75 14178 14269
intro 14270
= 14057 12129
imp 65 14272
all 14273
= 14063 48
ind 65
= 14069 1
* 0 5
= 1 14278
spec 49 1 1200
refl 48
law 14281
subst 14279 48 0 14280 14282
subst 14277 0 48 14283 14074
mp 14275 14276 14284
= 14104 1
= 14101 1
+ 64 5
* 6 17
= 1 14289
spec 62 1 1200
spec 61 5 14291
refl 12129
law 14293
subst 14290 12129 14288 14292 14294
= 14101 42
refl 14099
law 14297
subst 14296 59 64 1200 14298
subst 14287 14288 12129 14295 14299
subst 14286 14099 12129 14300 14107
intro 14301
gen 14302
mp 14274 14285 14303
gen 14304
mp 67 14271 14305
intro 14306
* 6 193
+ 14057 193
= 14308 14309
imp 61 14310
all 14311
+ 14063 0
= 12253 14313
ind 61
= 12257 1
+ 14069 0
= 1 14317
add0 14063
law 14319
refl 14313
law 14321
subst 14318 14313 14063 14320 14322
subst 12103 14063 14313 14323 14077
subst 14316 0 14313 14324 12261
mp 14314 14315 14325
* 168 6
= 14327 1
+ 10820 168
= 14329 1
+ 60 6
+ 69 5
+ 14332 168
= 14333 1
+ 60 5
s 14335
+ 14332 17
s 14337
= 14338 1
+ 14099 1
s 14340
+ 14101 5
s 14342
= 14343 1
+ 14099 193
+ 14101 6
= 14346 13266
refl 14345
law 14348
subst 14347 14099 14057 14110 14349
= 1 14346
addS 14099 1
law 14352
subst 14351 14345 14341 14353 14349
subst 14344 14345 14309 14350 14354
= 14338 193
+ 14332 1
+ 4127 5
= 14357 14358
+ 502 1
+ 4138 5
= 14360 14361
all 14362
spec 29 59 1200
spec 14363 1 14364
spec 14359 5 14365
refl 14336
law 14367
subst 14356 14335 14340 14366 14368
subst 14339 14341 14309 14355 14369
addS 60 5
law 14371
subst 14334 14336 14309 14370 14372
= 14329 13270
subst 14374 58 60 1200 12381
subst 14330 14331 14309 14373 14375
mulS 6 1
law 14377
subst 14328 12379 14309 14376 14378
intro 14379
gen 14380
mp 14312 14326 14381
gen 14382
mp 63 14307 14383
intro 14384
* 51 193
= 14386 193
imp 56 14387
all 14388
* 51 0
= 14390 0
ind 56
mul0 51
law 14393
mp 14391 14392 14394
* 51 6
= 14396 1
+ 55 51
+ 218 51
= 14399 1
+ 55 0
s 14401
+ 218 0
s 14403
= 14404 1
s 55
= 219 193
refl 14406
law 14408
subst 14407 55 1 1200 14409
= 14404 193
add0 55
law 14412
refl 14402
law 14414
subst 14411 14401 55 14413 14415
subst 14405 14406 193 14410 14416
addS 55 0
law 14418
subst 14400 14402 193 14417 14419
mulS 51 1
law 14421
subst 14397 14398 193 14420 14422
intro 14423
gen 14424
mp 14389 14395 14425
mp 57 14385 14426
intro 14427
= 2725 1
+ 14063 1
+ 14069 5
= 14431 1
= 14431 13
refl 14430
law 14434
subst 14433 14063 0 14074 14435
subst 14432 2 1 14043 14436
mulS 1 0
law 14438
subst 14429 14430 1 14437 14439
gen 14440
mp 54 14428 14441
intro 14442
* 0 193
= 14444 0
imp 49 14445
all 14446
* 0 0
= 14448 0
ind 49
mul0 0
law 14451
mp 14449 14450 14452
* 0 6
= 14454 1
+ 48 0
+ 14278 0
= 14457 1
add0 48
law 14459
subst 14458 48 0 1200 14460
mulS 0 1
law 14462
subst 14455 14456 0 14461 14463
intro 14464
gen 14465
mp 14447 14453 14466
mp 50 14443 14467
intro 14468
= 113 25
imp 14470 3356
= 128 8
= 127 5
imp 14472 14473
all 14474
spec 40 17 1200
spec 14475 5 14476
spec 14471 1 14477
= 135 1
= 13326 1
spec 14 5 10594
subst 14480 13 8 14481 1200
subst 14479 42 8 14482 13362
mp 36 14478 14483
intro 14484
gen 14485
gen 14486
gen 14487
mp 47 14469 14488
intro 14489
+ 17 193
= 14491 13264
imp 14492 37
imp 38 14493
all 14494
= 10568 1636
imp 14496 104
ind 38
subst 14023 1636 1 10601 1200
subst 3153 10568 1 14499 13283
intro 14500
mp 14497 14498 14501
= 13321 9
inj 25 8
law 14504
+ 112 6
= 14506 1
subst 14507 13264 9 14260 1200
= 1 14506
addS 17 1
law 14510
refl 14491
law 14512
subst 14509 14491 13321 14511 14513
subst 13324 14491 9 14508 14514
mp 14503 14505 14515
mp 36 1200 14516
intro 14517
intro 14518
gen 14519
mp 14495 14502 14520
gen 14521
gen 14522
mp 41 14490 14523
intro 14524
+ 112 18
= 14526 1
+ 14137 5
= 14528 1
+ 8015 1
+ 17 112
+ 14531 1
= 14532 8711
spec 7963 17 7964
spec 14533 1 14534
= 14528 13
spec 2011 5 2012
refl 19
law 14538
subst 14536 18 8015 14537 14539
subst 14529 14530 31 14535 14540
= 1 14528
+ 14137 1
= 14543 8710
spec 8735 5 8736
spec 14544 1 14545
subst 14542 19 20 14546 14539
subst 14527 19 31 14541 14547
gen 14548
gen 14549
gen 14550
mp 35 14525 14551
intro 14552
+ 17 13
+ 135 17
= 1 14555
spec 8735 1 8736
spec 7962 5 14557
refl 26
law 14559
subst 14556 26 14554 14558 14560
= 14526 113
refl 20
law 14563
subst 14562 8 13 8231 14564
subst 14527 14554 26 14561 14565
subst 14529 20 26 14566 14546
gen 14567
gen 14568
gen 14569
mp 30 14553 14570
intro 14571
+ 18 193
+ 17 13264
= 14573 14574
imp 21 14575
all 14576
+ 8 0
+ 5 1636
= 14578 14579
ind 21
+ 18 0
= 14582 1
= 18 25
= 1 10568
refl 1636
law 14586
subst 14585 1636 1 10601 14587
refl 8
law 14589
subst 14584 1 1636 14588 14590
add0 8
law 14592
subst 14583 8 14579 14591 14593
mp 14580 14581 14594
+ 14137 6
= 14596 1
s 19
s 14528
= 14599 1
s 20
s 14526
= 14602 1
+ 17 9
+ 112 14212
= 14605 113
= 1 13278
subst 14607 13264 9 14260 13294
refl 14604
law 14609
subst 14606 9 13264 14608 14610
= 1 14605
addS 17 8
law 14613
subst 14612 14604 14601 14614 14610
subst 14603 14604 14574 14611 14615
= 14599 193
refl 14598
law 14618
subst 14617 19 20 1200 14619
subst 14600 14601 14574 14616 14620
addS 18 1
law 14622
subst 14597 14598 14574 14621 14623
intro 14624
gen 14625
mp 14577 14595 14626
gen 14627
gen 14628
mp 24 14572 14629
intro 14630
= 13264 10541
imp 14 14632
all 14633
= 1636 2
ind 14
+ 0 5
= 1 14637
refl 2
law 14639
subst 14638 2 1 14043 14640
subst 14021 1 2 14641 10601
mp 14635 14636 14642
= 14212 1
s 13
= 1 10544
spec 11 1 1200
spec 10 5 14647
subst 14646 10541 14645 14648 10613
= 14212 193
refl 9
law 14651
subst 14650 8 13 1200 14652
subst 14644 14645 10541 14649 14653
subst 13279 9 10541 14654 14260
intro 14655
gen 14656
mp 14634 14643 14657
gen 14658
mp 16 14631 14659
intro 14660
+ 6 193
s 13264
= 14662 14663
imp 10 14664
all 14665
+ 193 0
= 14667 10598
ind 10
+ 6 0
= 14670 1
subst 13216 1 1636 14588 13241
add0 193
law 14673
subst 14671 193 10598 14672 14674
mp 14668 14669 14675
+ 168 6
= 14677 1
s 7
s 10547
= 14680 1
s 9
s 14212
= 14683 193
refl 14682
law 14685
subst 14684 9 13264 14608 14686
= 14680 193
refl 14679
law 14689
subst 14688 7 9 1200 14690
subst 14681 14682 14663 14687 14691
addS 6 1
law 14693
subst 14678 14679 14663 14692 14694
intro 14695
gen 14696
mp 14666 14676 14697
gen 14698
mp 12 14661 14699
intro 14700
+ 0 193
= 14702 193
imp 3 14703
all 14704
+ 0 0
= 14706 0
ind 3
add0 0
law 14709
mp 14707 14708 14710
+ 0 6
= 14712 1
s 2
s 14637
= 14715 193
refl 14714
law 14717
subst 14716 2 1 1200 14718
addS 0 1
law 14720
subst 14713 14714 193 14719 14721
intro 14722
gen 14723
mp 14705 14711 14724
mp 4 14701 14725"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n4) = n3) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n4) = n3)))))))))) :=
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
