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


namespace Replay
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
v n1
+ 11 1
* 10 12
v n2
+ 13 14
* 10 11
+ 16 3
* 10 1
+ 18 14
+ 17 19
= 15 20
imp 9 21
all 22
all 23
all 24"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
s 39
* 67 18
v n3
+ 68 69
= 70 1
+ 5 17
+ 5 72
+ 1 73
+ 1 74
* 67 5
+ 76 0
* 67 1
+ 78 17
+ 77 79
* 67 17
+ 81 0
+ 76 69
+ 82 83
= 1 84
= 84 1
+ 5 5
+ 1 17
+ 1 88
+ 87 89
+ 17 17
+ 5 69
+ 5 92
+ 91 93
= 94 1
+ 1 72
+ 1 96
+ 5 97
+ 17 69
+ 5 99
+ 5 100
+ 17 101
= 102 1
+ 5 96
+ 1 104
+ 17 100
+ 5 106
= 107 8
+ 69 8
+ 69 1
+ 5 110
= 109 111
all 112
hyp
spec 34 5 114
spec 113 1 115
spec 32 72 116
refl 105
law 118
subst 108 104 74 117 119
spec 32 96 116
subst 103 105 75 120 121
+ 5 89
+ 5 123
+ 17 93
+ 17 125
= 126 25
= 125 1
+ 5 88
+ 1 129
+ 17 92
+ 5 131
= 132 8
spec 32 17 116
refl 130
law 135
subst 133 129 96 134 136
spec 32 88 116
subst 128 130 97 137 138
refl 124
law 140
subst 127 123 97 139 141
+ 91 1
+ 17 25
= 143 144
+ 69 5
+ 146 1
= 147 109
all 148
spec 23 5 114
spec 149 5 150
spec 145 89 151
subst 95 124 98 142 152
subst 95 98 75 122 153
+ 87 79
+ 91 83
= 156 143
= 83 1
+ 1 1
+ 159 17
+ 87 1
+ 5 8
= 161 162
spec 23 1 114
spec 22 1 164
spec 163 17 165
+ 1 69
= 83 167
= 76 1
+ 39 39
* 170 1
* 170 5
= 172 1
+ 40 40
* 39 5
+ 175 175
= 176 1
+ 1 40
+ 5 175
= 179 8
spec 41 1 114
refl 178
law 182
subst 180 40 1 181 183
+ 1 175
= 176 185
refl 174
law 187
subst 186 40 1 181 188
subst 177 178 159 184 189
= 171 174
+ 39 5
* 192 1
+ 40 44
= 193 194
all 195
spec 65 39 114
spec 196 39 197
spec 191 1 198
subst 173 174 159 190 199
= 76 49
= 1 170
= 170 1
+ 39 0
s 204
s 1
= 205 206
add0 39
law 208
refl 205
law 210
subst 207 204 39 209 211
addS 39 0
law 213
subst 203 205 67 212 214
refl 170
law 216
subst 202 170 67 215 217
refl 78
law 219
subst 201 67 170 218 220
subst 169 171 159 200 221
refl 79
law 223
subst 168 78 159 222 224
subst 158 160 89 166 225
refl 155
law 227
subst 157 79 89 226 228
+ 1 83
= 84 230
= 82 1
+ 87 0
add0 87
law 234
+ 1 0
= 82 236
= 81 1
* 170 17
= 239 1
* 39 17
+ 241 241
= 242 1
+ 17 241
= 244 25
spec 41 5 114
refl 179
law 247
subst 245 175 5 246 248
+ 1 241
= 242 250
refl 176
law 252
subst 251 175 5 246 253
subst 243 179 87 249 254
spec 191 5 198
subst 240 176 87 255 256
* 1 17
= 81 258
refl 76
law 260
subst 259 67 170 218 261
subst 238 172 87 257 262
refl 77
law 264
subst 237 76 87 263 265
subst 232 233 87 235 266
refl 80
law 268
subst 231 77 87 267 269
subst 86 155 90 229 270
subst 86 90 75 154 271
subst 85 80 75 272 269
+ 1 87
+ 1 274
+ 275 17
+ 5 91
+ 5 277
+ 278 69
= 279 1
+ 274 17
+ 1 281
+ 277 69
+ 5 283
= 284 8
= 283 1
+ 87 17
+ 1 287
+ 91 69
+ 5 289
= 290 8
spec 145 17 151
refl 288
law 293
subst 291 287 73 292 294
+ 277 1
+ 5 143
= 296 297
spec 22 87 164
spec 298 17 299
subst 286 288 74 295 300
refl 282
law 302
subst 285 281 74 301 303
+ 278 1
+ 5 296
= 305 306
spec 22 274 164
spec 307 17 308
subst 280 282 75 304 309
= 70 167
* 67 8
= 68 1
* 170 13
* 170 72
= 315 1
+ 13 13
+ 72 72
= 318 1
+ 5 13
+ 1 320
+ 17 72
+ 5 322
= 323 8
spec 32 5 116
refl 321
law 326
subst 324 320 274 325 327
+ 72 1
= 329 31
spec 22 5 164
spec 330 13 331
subst 319 321 275 328 332
* 39 13
+ 334 334
* 39 72
+ 336 336
= 337 1
+ 13 334
+ 72 336
= 340 329
= 336 1
+ 40 175
+ 175 241
= 344 1
+ 5 241
= 346 8
refl 185
law 348
subst 347 175 5 246 349
= 344 250
refl 343
law 352
subst 351 40 1 181 353
subst 345 185 13 350 354
* 39 8
+ 175 40
= 356 357
all 358
spec 59 39 114
spec 359 1 360
spec 358 5 361
subst 342 343 13 355 362
refl 339
law 364
subst 341 334 13 363 365
+ 1 336
= 337 367
refl 335
law 369
subst 368 334 13 363 370
subst 338 339 317 366 371
spec 191 13 198
subst 316 335 317 372 373
subst 316 317 275 333 374
* 170 8
* 170 18
= 377 171
= 25 88
spec 15 5 114
spec 379 1 380
refl 376
law 382
subst 378 8 13 381 383
* 1 18
= 68 385
refl 312
law 387
subst 386 67 170 218 388
subst 313 376 314 384 389
subst 313 314 275 375 390
+ 312 17
refl 392
law 393
subst 311 312 275 391 394
subst 71 276 75 310 395
subst 71 75 80 273 396
intro 397
gen 398
gen 399
gen 400
intro 401
+ 69 17
* 403 5
= 404 1
* 5 403
= 406 1
+ 258 49
* 5 69
* 5 17
+ 409 410
= 411 1
+ 55 49
* 69 5
+ 414 410
+ 414 1
= 415 416
spec 51 1 114
spec 50 5 418
refl 413
law 420
subst 417 49 44 419 421
+ 1 410
= 411 423
spec 50 17 418
refl 408
law 426
subst 424 258 55 425 427
subst 412 413 62 422 428
* 5 110
+ 409 44
= 430 431
spec 59 1 114
spec 58 17 433
spec 432 5 434
subst 407 408 62 429 435
* 403 1
* 1 403
= 437 438
spec 51 18 114
spec 439 1 440
subst 405 385 62 436 441
gen 442
gen 443
gen 444
mp 66 402 445
intro 446
+ 5 206
* 17 448
* 17 206
+ 54 450
= 449 451
imp 57 452
all 453
* 5 236
* 5 0
+ 44 456
= 455 457
ind 57
+ 5 0
* 17 460
= 461 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 465 466
* 17 0
= 1 468
mul0 5
law 470
refl 456
law 472
subst 469 456 0 471 473
refl 464
law 475
subst 467 0 456 474 476
= 1 465
add0 44
law 479
subst 478 464 44 480 476
subst 463 464 457 477 481
= 461 55
add0 1
law 484
refl 455
law 486
subst 483 236 1 485 487
subst 462 44 457 482 488
mp 458 459 489
+ 17 6
* 69 491
= 492 1
* 17 9
s 18
* 69 495
= 496 1
+ 53 17
* 69 18
+ 499 69
= 500 1
+ 56 17
* 69 17
+ 503 414
+ 504 69
= 505 1
+ 55 17
+ 54 507
+ 414 69
+ 503 509
+ 503 1
= 510 511
* 69 6
= 1 513
mulS 17 1
law 515
refl 450
law 517
subst 514 450 507 516 518
refl 508
law 520
subst 512 507 450 519 521
+ 504 1
+ 503 416
= 523 524
v n4
* 526 69
+ 527 5
+ 528 1
+ 527 8
= 529 530
all 531
spec 23 54 114
spec 532 55 533
spec 525 17 534
subst 506 508 451 522 535
= 500 167
refl 498
law 538
subst 537 53 56 114 539
subst 501 502 451 536 540
mulS 17 8
law 542
subst 497 498 451 541 543
* 69 1
= 492 545
addS 5 1
law 547
refl 449
law 549
subst 546 448 9 548 550
subst 493 494 451 544 551
intro 552
gen 553
mp 454 490 554
gen 555
gen 556
mp 60 447 557
intro 558
* 5 206
* 206 5
= 560 561
imp 50 562
all 563
* 1 0
= 565 36
ind 50
= 456 1
* 0 5
= 1 569
spec 37 1 114
refl 36
law 572
subst 570 36 0 571 573
mul0 1
law 575
subst 568 0 36 574 576
mp 566 567 577
* 17 6
= 579 1
+ 44 5
+ 54 17
= 582 1
+ 49 5
* 6 17
= 1 585
spec 47 1 114
spec 46 5 587
refl 561
law 589
subst 586 561 584 588 590
= 582 88
refl 581
law 593
subst 592 44 49 114 594
subst 583 584 561 591 595
mulS 5 1
law 597
subst 580 581 561 596 598
intro 599
gen 600
mp 564 578 601
gen 602
mp 52 559 603
intro 604
* 6 206
+ 560 206
= 606 607
imp 46 608
all 609
* 206 0
+ 565 0
= 611 612
ind 46
* 6 0
= 615 1
= 0 1
+ 456 0
= 1 618
add0 565
law 620
refl 612
law 622
subst 619 612 565 621 623
= 1 456
refl 565
law 626
subst 625 565 0 576 627
subst 617 565 612 624 628
mul0 206
law 630
subst 616 0 612 629 631
mp 613 614 632
s 17
* 634 6
= 635 1
+ 43 6
* 634 5
+ 638 634
= 639 1
+ 45 6
+ 54 5
+ 642 634
= 643 1
+ 45 5
s 645
+ 642 17
s 647
= 648 1
+ 581 1
s 650
+ 582 5
s 652
= 653 1
+ 581 206
+ 582 6
+ 1 6
= 656 657
= 1 579
refl 560
law 660
subst 659 560 581 598 661
refl 655
law 663
subst 658 581 560 662 664
= 1 656
addS 581 1
law 667
subst 666 655 651 668 664
subst 654 655 607 665 669
= 648 206
+ 642 1
+ 466 5
= 672 673
+ 503 5
+ 675 1
+ 511 5
= 676 677
all 678
spec 29 44 114
spec 679 1 680
spec 674 5 681
refl 646
law 683
subst 671 645 650 682 684
subst 649 651 607 670 685
addS 45 5
law 687
subst 644 646 607 686 688
+ 1 634
= 639 690
refl 637
law 692
subst 691 43 45 114 693
subst 640 641 607 689 694
mulS 6 1
law 696
subst 636 637 607 695 697
intro 698
gen 699
mp 610 633 700
gen 701
mp 48 605 702
intro 703
* 39 206
= 705 206
imp 41 706
all 707
* 39 0
= 709 0
ind 41
mul0 39
law 712
mp 710 711 713
* 39 6
= 715 1
+ 40 39
+ 175 39
= 718 1
+ 40 0
s 720
+ 175 0
s 722
= 723 1
s 40
s 175
= 726 206
refl 725
law 728
subst 727 40 1 114 729
= 723 206
add0 40
law 732
refl 721
law 734
subst 731 720 40 733 735
subst 724 725 206 730 736
addS 40 0
law 738
subst 719 721 206 737 739
mulS 39 1
law 741
subst 716 717 206 740 742
intro 743
gen 744
mp 708 714 745
mp 42 704 746
intro 747
* 0 206
= 749 0
imp 37 750
all 751
* 0 0
= 753 0
ind 37
mul0 0
law 756
mp 754 755 757
* 0 6
= 759 1
+ 36 0
+ 569 0
= 762 1
add0 36
law 764
subst 763 36 0 114 765
mulS 0 1
law 767
subst 760 761 0 766 768
intro 769
gen 770
mp 752 758 771
mp 38 748 772
intro 773
+ 69 18
= 775 1
+ 403 5
= 777 1
+ 99 1
+ 17 110
= 779 780
spec 149 17 150
spec 781 1 782
= 777 13
= 110 167
spec 15 17 114
spec 785 5 786
refl 19
law 788
subst 784 18 72 787 789
subst 778 329 31 783 790
= 1 777
+ 403 1
+ 69 25
= 793 794
+ 526 5
+ 796 1
+ 526 8
= 797 798
all 799
spec 23 17 114
spec 800 5 801
spec 795 1 802
subst 792 19 20 803 789
subst 776 19 31 791 804
gen 805
gen 806
gen 807
mp 35 774 808
intro 809
+ 17 13
+ 146 17
= 1 812
spec 800 1 801
spec 148 5 814
refl 26
law 816
subst 813 26 811 815 817
= 775 110
refl 20
law 820
subst 819 8 13 381 821
subst 776 811 26 818 822
subst 778 20 26 823 803
gen 824
gen 825
gen 826
mp 30 810 827
intro 828
+ 18 206
+ 17 448
= 830 831
imp 21 832
all 833
+ 8 0
+ 5 236
= 835 836
ind 21
+ 18 0
= 839 1
= 18 25
= 1 460
refl 236
law 843
subst 842 236 1 485 844
refl 8
law 846
subst 841 1 236 845 847
add0 8
law 849
subst 840 8 836 848 850
mp 837 838 851
+ 403 6
= 853 1
s 19
s 777
= 856 1
s 20
s 775
= 859 1
+ 17 9
+ 69 495
= 862 110
= 1 491
refl 448
law 865
subst 864 448 9 548 866
refl 861
law 868
subst 863 9 448 867 869
= 1 862
addS 17 8
law 872
subst 871 861 858 873 869
subst 860 861 831 870 874
= 856 206
refl 855
law 877
subst 876 19 20 114 878
subst 857 858 831 875 879
addS 18 1
law 881
subst 854 855 831 880 882
intro 883
gen 884
mp 834 852 885
gen 886
gen 887
mp 24 829 888
intro 889
+ 206 5
= 448 891
imp 14 892
all 893
= 236 2
ind 14
= 460 1
+ 0 5
= 1 898
spec 3 1 114
refl 2
law 901
subst 899 2 1 900 902
subst 897 1 2 903 485
mp 895 896 904
= 491 1
= 495 1
s 13
+ 6 17
= 1 909
spec 11 1 114
spec 10 5 911
refl 891
law 913
subst 910 891 908 912 914
= 495 206
refl 9
law 917
subst 916 8 13 114 918
subst 907 908 891 915 919
subst 906 9 891 920 548
intro 921
gen 922
mp 894 905 923
gen 924
mp 16 890 925
intro 926
+ 6 206
s 448
= 928 929
imp 10 930
all 931
+ 206 0
s 236
= 933 934
ind 10
+ 6 0
= 937 1
= 6 206
refl 206
law 940
subst 939 1 236 845 941
add0 206
law 943
subst 938 206 934 942 944
mp 935 936 945
+ 634 6
= 947 1
s 7
+ 634 5
s 950
= 951 1
s 9
s 495
= 954 206
refl 953
law 956
subst 955 9 448 867 957
= 951 206
refl 949
law 960
subst 959 7 9 114 961
subst 952 953 929 958 962
addS 6 1
law 964
subst 948 949 929 963 965
intro 966
gen 967
mp 932 946 968
gen 969
mp 12 927 970
intro 971
+ 0 206
= 973 206
imp 3 974
all 975
+ 0 0
= 977 0
ind 3
add0 0
law 980
mp 978 979 981
+ 0 6
= 983 1
s 2
s 898
= 986 206
refl 985
law 988
subst 987 2 1 114 989
addS 0 1
law 991
subst 984 985 206 990 992
intro 993
gen 994
mp 976 982 995
mp 4 972 996"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * (n1 + n2)) + n0) = ((((Nat.succ (Nat.succ 0)) * n1) + 0) + (((Nat.succ (Nat.succ 0)) * n2) + n0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((((Nat.succ (Nat.succ 0)) * (n1 + n2)) + n0) = ((((Nat.succ (Nat.succ 0)) * n1) + 0) + (((Nat.succ (Nat.succ 0)) * n2) + n0))))))) :=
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
