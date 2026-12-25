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
v n2
v n4
v n3
* 5 6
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
v n5
* 25 5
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
v n1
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
= 10 6
imp 3 59
s 38
+ 61 10
= 62 2
imp 63 13
all 64
imp 65 13
+ 23 38
= 67 5
imp 68 13
all 69
imp 70 13
imp 71 13
imp 66 72
imp 73 13
imp 16 74
imp 75 13
imp 60 76
imp 77 13
* 38 10
= 4 79
imp 78 80
imp 58 81
imp 37 82
all 83
all 84
all 85
all 86
all 87"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 8 0
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
* 117 1
= 247 17
imp 248 89
all 249
imp 250 89
= 247 18
imp 252 89
all 253
imp 254 89
= 247 5
imp 256 89
all 257
imp 258 89
imp 255 259
imp 251 260
all 261
all 262
all 263
imp 255 251
imp 259 265
all 266
all 267
all 268
+ 17 153
+ 0 247
= 270 271
imp 272 89
all 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 236
all 279
all 280
+ 17 132
v n5
* 283 5
+ 282 284
+ 17 117
* 283 1
+ 286 287
= 285 288
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
+ 132 284
+ 117 287
= 296 297
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 295 304
all 305
all 306
all 307
all 308
* 132 5
+ 117 310
* 132 1
+ 17 312
= 311 313
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
+ 17 310
+ 117 312
= 321 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 320 329
all 330
all 331
all 332
imp 304 295
all 334
all 335
all 336
all 337
imp 236 278
all 339
all 340
+ 117 17
+ 342 312
= 311 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 259
imp 259 350
imp 352 89
imp 351 353
imp 354 89
all 355
all 356
all 357
+ 286 1
= 359 5
imp 360 89
all 361
imp 362 89
imp 191 363
imp 320 364
all 365
all 366
all 367
= 7 17
imp 369 89
all 370
imp 371 89
imp 205 372
all 373
all 374
+ 5 117
= 174 376
imp 377 89
all 378
imp 379 89
imp 380 113
imp 320 381
all 382
all 383
all 384
= 174 117
imp 386 89
all 387
imp 388 89
= 7 117
imp 390 89
all 391
imp 392 89
imp 393 109
imp 389 394
imp 320 395
all 396
all 397
all 398
+ 117 284
+ 17 287
= 400 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
= 296 401
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 408 415
imp 304 416
all 417
all 418
all 419
all 420
imp 225 202
all 422
= 221 6
imp 424 89
all 425
imp 426 89
all 427
s 117
= 7 429
imp 430 89
all 431
imp 432 89
* 429 1
+ 434 5
= 435 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
+ 69 1
= 448 117
imp 449 89
imp 393 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 225 458
all 459
all 460
= 17 0
= 5 0
imp 462 463
= 221 117
imp 465 89
all 466
imp 467 89
= 7 132
imp 469 89
all 470
imp 471 89
* 117 17
+ 473 1
= 474 132
imp 475 89
imp 472 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 468 481
imp 482 89
imp 464 483
imp 484 89
imp 452 485
all 486
all 487
all 488
all 489
imp 463 196
= 221 17
imp 492 89
all 493
imp 494 89
imp 495 455
imp 496 89
imp 491 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
all 503
s 132
+ 505 1
s 283
= 506 507
imp 508 89
all 509
imp 510 89
* 505 5
+ 512 117
= 513 283
* 505 1
+ 515 17
= 516 283
imp 517 209
imp 514 518
imp 511 519
all 520
all 521
all 522
all 523
all 524
all 525
+ 429 1
= 527 283
imp 528 89
all 529
imp 530 89
* 132 117
+ 532 17
= 533 283
imp 534 89
imp 531 535
imp 536 89
= 7 283
imp 538 89
all 539
imp 540 89
+ 310 1
= 542 283
imp 543 89
imp 541 544
imp 545 89
= 117 5
= 17 1
imp 548 89
imp 547 549
imp 550 89
imp 546 551
imp 537 552
all 553
all 554
all 555
all 556
all 557
all 558
= 1 117
imp 462 560
+ 247 5
= 562 132
imp 563 89
all 564
imp 565 89
imp 566 89
imp 393 567
imp 568 89
imp 468 569
imp 570 89
imp 561 571
imp 572 89
imp 573 452
imp 485 574
imp 468 575
all 576
all 577
all 578
all 579
imp 573 449
imp 485 581
all 582
all 583
all 584
all 585
= 1 17
imp 463 587
+ 70 5
= 589 117
imp 590 89
all 591
imp 592 89
imp 593 89
imp 372 594
imp 595 89
imp 495 596
imp 597 89
imp 588 598
imp 599 89
+ 132 247
= 270 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 600 608
all 609
all 610
all 611
+ 17 247
= 270 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
all 621
* 0 5
+ 117 623
+ 17 48
= 624 625
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 109
imp 109 632
imp 634 89
imp 633 635
imp 636 89
all 637
all 638
= 132 0
= 5 117
imp 640 641
= 221 283
imp 643 89
all 644
imp 645 89
= 174 283
imp 647 89
all 648
imp 649 89
+ 287 17
= 651 132
imp 652 89
all 653
imp 654 89
imp 655 89
imp 650 656
imp 657 89
imp 646 658
imp 659 89
imp 642 660
imp 661 89
imp 640 587
+ 287 5
= 664 117
imp 665 89
all 666
imp 667 89
imp 668 89
imp 541 669
imp 670 89
imp 646 671
imp 672 89
imp 663 673
imp 674 89
v n6
* 676 5
+ 283 677
* 676 1
+ 132 679
= 678 680
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 109
imp 109 687
imp 689 89
imp 688 690
imp 691 89
imp 675 692
imp 662 693
all 694
all 695
all 696
all 697
all 698
imp 452 573
all 700
all 701
all 702
all 703
imp 178 113
all 705
all 706
+ 151 284
+ 473 287
= 708 709
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 304 716
all 717
all 718
all 719
all 720
* 17 132
+ 722 284
* 17 117
+ 724 287
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 304 732
all 733
all 734
all 735
all 736
+ 117 677
+ 17 679
= 738 739
imp 740 89
all 741
imp 742 89
imp 743 89
all 744
imp 745 89
* 283 117
+ 747 677
+ 151 679
= 748 749
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 746 756
imp 687 757
all 758
all 759
all 760
all 761
all 762
* 676 283
s 51
* 765 5
+ 764 766
* 765 1
+ 473 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
= 17 59
imp 776 777
imp 777 776
imp 779 89
imp 778 780
= 765 0
= 59 59
imp 782 783
= 221 765
imp 785 89
all 786
imp 787 89
s 69
+ 789 1
= 790 765
imp 791 89
all 792
imp 793 89
+ 768 69
= 795 69
imp 796 89
all 797
imp 798 89
imp 799 89
imp 794 800
imp 801 89
imp 788 802
imp 803 89
imp 784 804
imp 805 89
= 17 532
imp 782 807
= 527 765
imp 809 89
all 810
imp 811 89
+ 768 117
* 283 132
= 813 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 812 819
imp 820 89
imp 788 821
imp 822 89
imp 808 823
imp 824 89
= 117 814
imp 782 826
= 506 765
imp 828 89
all 829
imp 830 89
+ 768 132
= 832 764
imp 833 89
all 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
imp 788 839
imp 840 89
imp 827 841
imp 842 89
= 1 69
imp 782 844
= 7 765
imp 846 89
all 847
imp 848 89
+ 768 5
= 850 473
imp 851 89
all 852
imp 853 89
imp 854 89
imp 849 855
imp 856 89
imp 788 857
imp 858 89
imp 845 859
imp 860 89
v n7
* 862 676
+ 863 766
+ 532 768
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
= 117 1
imp 872 873
imp 873 872
imp 875 89
imp 874 876
imp 877 89
imp 861 878
imp 843 879
= 5 764
imp 782 881
= 174 765
imp 883 89
all 884
imp 885 89
+ 768 17
= 887 863
imp 888 89
all 889
imp 890 89
imp 891 89
imp 886 892
imp 893 89
imp 788 894
imp 895 89
imp 882 896
imp 897 89
= 1 473
imp 782 899
= 850 532
imp 901 89
all 902
imp 903 89
imp 904 89
imp 849 905
imp 906 89
imp 788 907
imp 908 89
imp 900 909
imp 910 89
v n8
* 912 862
+ 913 766
+ 814 768
= 914 915
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 109
imp 109 922
imp 924 89
imp 923 925
imp 926 89
imp 911 927
imp 898 928
all 929
= 5 863
imp 782 931
= 887 913
imp 933 89
all 934
imp 935 89
imp 936 89
imp 886 937
imp 938 89
imp 788 939
imp 940 89
imp 932 941
imp 942 89
imp 782 587
= 850 117
imp 945 89
all 946
imp 947 89
imp 948 89
imp 849 949
imp 950 89
imp 788 951
imp 952 89
imp 944 953
imp 954 89
v n9
* 956 912
+ 957 766
+ 132 768
= 958 959
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 109
imp 109 966
imp 968 89
imp 967 969
imp 970 89
imp 955 971
imp 943 972
all 973
all 974
imp 782 641
= 887 132
imp 977 89
all 978
imp 979 89
imp 980 89
imp 886 981
imp 982 89
imp 788 983
imp 984 89
imp 976 985
imp 986 89
+ 283 766
= 988 959
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 109
imp 109 995
imp 997 89
imp 996 998
imp 999 89
imp 955 1000
imp 987 1001
all 1002
all 1003
all 1004
hyp
spec 698 765 1006
spec 1005 532 1007
spec 975 59 1008
spec 930 17 1009
spec 880 59 1010
mp 825 1011 1006
* 765 0
+ 1013 59
= 1014 59
imp 1015 89
imp 794 1016
imp 1017 89
+ 1013 1
= 1019 69
imp 1020 89
imp 849 1021
imp 1022 89
imp 1023 861
+ 766 1
= 1025 473
imp 1026 89
imp 849 1027
imp 1028 89
imp 1029 911
all 1030
= 448 532
imp 1032 89
imp 393 1033
imp 1034 89
= 1 532
imp 462 1036
= 562 814
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 393 1042
imp 1043 89
imp 468 1044
imp 1045 89
imp 1037 1046
imp 1047 89
imp 1035 1048
all 1049
all 1050
spec 703 59 1006
spec 1051 765 1052
spec 1031 0 1053
spec 1024 59 1054
= 448 51
imp 1056 89
all 1057
imp 1058 89
= 474 5
imp 1060 89
all 1061
imp 1062 89
s 473
+ 1064 1
= 1065 6
imp 1066 89
all 1067
imp 1068 89
imp 1063 1069
spec 180 59 1006
spec 1070 51 1071
= 448 69
imp 1073 89
all 1074
imp 1075 89
= 474 473
imp 1077 89
all 1078
imp 1079 89
imp 1063 1063
imp 1080 1081
+ 532 1
= 1083 17
imp 1084 89
all 1085
imp 1086 89
= 1083 5
imp 1088 89
all 1089
imp 1090 89
imp 113 1091
imp 1087 1092
all 1093
spec 130 59 1006
spec 1094 59 1095
spec 1082 51 1096
= 69 1
imp 1098 1063
spec 115 59 1006
spec 1099 59 1100
refl 59
law 1102
mp 783 1101 1103
mp 1076 1097 1104
* 51 51
+ 1106 1
= 1107 51
imp 1108 89
all 1109
imp 1110 89
= 448 1106
imp 1112 89
all 1113
imp 1114 89
= 474 1106
imp 1116 89
all 1117
imp 1118 89
= 1107 5
imp 1120 89
all 1121
imp 1122 89
imp 1123 1063
imp 1119 1124
spec 1094 1106 1095
spec 1125 51 1126
= 8 51
imp 1128 89
all 1129
imp 1130 89
= 25 51
imp 1132 89
all 1133
imp 1134 89
= 118 51
imp 1136 89
all 1137
imp 1138 89
* 51 5
= 474 1140
imp 1141 89
all 1142
imp 1143 89
imp 113 1144
imp 1139 1145
= 133 51
imp 1147 89
all 1148
imp 1149 89
= 152 1140
imp 1151 89
all 1152
imp 1153 89
imp 113 1154
imp 1150 1155
all 1156
+ 283 1
= 1158 117
imp 1159 89
all 1160
imp 1161 89
* 283 17
+ 1163 1
= 1164 153
imp 1165 89
all 1166
imp 1167 89
imp 113 1168
imp 1162 1169
all 1170
all 1171
spec 162 5 1006
spec 1172 51 1173
spec 1157 1 1174
spec 1146 51 1175
= 527 6
imp 1177 89
all 1178
imp 1179 89
imp 1180 126
spec 706 5 1006
spec 1181 51 1182
= 887 283
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 886 1188
= 5 132
imp 782 1190
imp 1189 89
imp 788 1192
imp 1193 89
imp 1191 1194
mp 1193 1006 1006
intro 1196
intro 1197
mp 1195 1006 1198
intro 1199
dne 1200
spec 427 51 1006
mp 788 1201 1202
mp 886 1006 1006
intro 1204
intro 1205
mp 1189 1203 1206
intro 1207
dne 1208
mp 886 1183 1209
mp 1135 1176 1210
spec 706 1 1006
spec 705 51 1212
= 850 132
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 849 1218
imp 782 560
imp 1219 89
imp 788 1221
imp 1222 89
imp 1220 1223
mp 1222 1006 1006
intro 1225
intro 1226
mp 1224 1006 1227
intro 1228
dne 1229
mp 788 1230 1202
mp 849 1006 1006
intro 1232
intro 1233
mp 1219 1231 1234
intro 1235
dne 1236
mp 849 1213 1237
mp 1131 1211 1238
mp 1115 1127 1239
= 1106 51
= 1106 1
imp 1242 1123
spec 115 1106 1006
spec 1243 51 1244
spec 56 51 1006
mp 1241 1245 1246
mp 1111 1240 1247
mp 1059 1105 1248
mp 1059 1072 1249
mp 794 1006 1250
+ 1013 69
= 1252 1
* 1 17
= 70 1254
spec 66 5 1006
spec 1255 1 1256
subst 844 59 64 1257 1103
+ 0 64
spec 3 64 1006
+ 0 59
+ 0 69
= 1262 2
refl 1261
law 1264
subst 1263 59 64 1257 1265
+ 1 69
= 1252 1267
= 1013 1
+ 51 51
* 1270 0
mul0 1270
law 1272
* 1 0
= 1013 1274
= 1 1270
= 1270 1
+ 51 0
s 1278
= 1279 198
add0 51
law 1281
refl 1279
law 1283
subst 1280 1278 51 1282 1284
addS 51 0
law 1286
subst 1277 1279 765 1285 1287
refl 1270
law 1289
subst 1276 1270 765 1288 1290
refl 1013
law 1292
subst 1275 765 1270 1291 1293
subst 1269 1271 0 1273 1294
refl 1014
law 1296
subst 1268 1013 0 1295 1297
subst 1253 1261 1259 1266 1298
subst 1253 1259 64 1260 1299
subst 1253 64 59 1258 1300
mp 1015 1251 1301
intro 1302
mp 1018 1055 1303
mp 806 1012 1304
mp 778 1006 1006
intro 1306
intro 1307
mp 781 1305 1308
intro 1309
dne 1310
+ 17 768
= 988 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 676 766
+ 117 768
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
+ 862 766
= 1329 959
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 1320 1312
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
+ 151 768
= 864 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1343 1351
imp 1336 1352
+ 912 766
+ 283 768
= 1354 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
+ 117 766
= 1363 1312
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
* 912 117
+ 1371 766
+ 1163 768
= 1372 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1370 1380
imp 1362 1381
all 1382
+ 956 766
= 1384 959
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
* 956 117
+ 1392 766
= 1393 1344
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1370 1400
imp 1391 1401
all 1402
all 1403
+ 747 766
= 1405 1344
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1370 1412
imp 995 1413
all 1414
all 1415
all 1416
spec 762 765 1006
spec 1417 132 1418
spec 1404 5 1419
spec 1383 117 1420
spec 1353 1 1421
= 5 5
imp 1328 1423
imp 1423 1328
imp 1425 89
imp 1424 1426
imp 782 1423
= 887 17
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 886 1433
imp 1434 89
imp 788 1435
imp 1436 89
imp 1428 1437
imp 1438 89
imp 1195 89
= 17 283
imp 782 1441
= 813 676
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 812 1447
imp 1448 89
imp 788 1449
imp 1450 89
imp 1442 1451
imp 1452 89
imp 1336 548
imp 548 1336
imp 1455 89
imp 1454 1456
imp 1457 89
imp 955 1458
imp 1453 1459
= 5 676
imp 782 1461
= 887 862
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 886 1467
imp 1468 89
imp 788 1469
imp 1470 89
imp 1462 1471
imp 1472 89
imp 1224 89
imp 1362 109
imp 109 1362
imp 1476 89
imp 1475 1477
imp 1478 89
imp 1474 1479
imp 1473 1480
all 1481
= 5 862
imp 782 1483
= 887 912
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 886 1489
imp 1490 89
imp 788 1491
imp 1492 89
imp 1484 1493
imp 1494 89
imp 1391 109
imp 109 1391
imp 1497 89
imp 1496 1498
imp 1499 89
imp 955 1500
imp 1495 1501
all 1502
all 1503
spec 1005 132 1007
spec 1504 5 1505
spec 1482 5 1506
spec 1460 5 1507
mp 1440 1508 1006
+ 1013 5
= 1510 5
imp 1511 89
imp 886 1512
imp 1513 89
= 1019 17
imp 1515 89
imp 849 1516
imp 1517 89
imp 1518 955
= 1025 117
imp 1520 89
imp 849 1521
imp 1522 89
imp 1523 1474
all 1524
= 448 132
imp 1526 89
imp 393 1527
imp 1528 89
= 1 132
imp 462 1530
= 562 283
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 393 1536
imp 1537 89
imp 468 1538
imp 1539 89
imp 1531 1540
imp 1541 89
imp 1529 1542
all 1543
all 1544
spec 703 5 1006
spec 1545 765 1546
spec 1525 0 1547
spec 1519 5 1548
imp 126 1180
spec 180 5 1006
spec 1550 51 1551
mp 1135 1552 1210
mp 886 1006 1553
+ 1013 17
= 1555 1
+ 0 5
spec 3 5 1006
= 1555 42
refl 1510
law 1560
subst 1559 1013 0 1295 1561
subst 1556 1557 5 1558 1562
mp 1511 1554 1563
intro 1564
mp 1514 1549 1565
mp 1439 1509 1566
mp 1425 1006 1006
intro 1568
intro 1569
mp 1427 1567 1570
intro 1571
dne 1572
refl 5
law 1574
mp 1423 1573 1575
mp 1328 1422 1576
= 1 1
imp 1319 1578
imp 1578 1319
imp 1580 89
imp 1579 1581
imp 782 1578
= 850 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 849 1588
imp 1589 89
imp 788 1590
imp 1591 89
imp 1583 1592
imp 1593 89
= 1 5
imp 782 1595
= 850 17
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 849 1601
imp 1602 89
imp 788 1603
imp 1604 89
imp 1596 1605
imp 1606 89
imp 1328 109
imp 109 1328
imp 1609 89
imp 1608 1610
imp 1611 89
imp 1607 1612
imp 1440 1613
= 5 283
imp 782 1615
= 887 676
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 886 1621
imp 1622 89
imp 788 1623
imp 1624 89
imp 1616 1625
imp 1626 89
imp 1336 109
imp 109 1336
imp 1629 89
imp 1628 1630
imp 1631 89
imp 955 1632
imp 1627 1633
all 1634
= 1354 959
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 109
imp 109 1642
imp 1644 89
imp 1643 1645
imp 1646 89
imp 955 1647
imp 1473 1648
all 1649
all 1650
spec 1005 117 1007
spec 1651 1 1652
spec 1635 1 1653
spec 1614 1 1654
mp 1474 1655 1006
= 1019 1
imp 1657 89
imp 849 1658
imp 1659 89
= 1019 5
imp 1661 89
imp 849 1662
imp 1663 89
imp 1664 1607
= 1025 17
imp 1666 89
imp 849 1667
imp 1668 89
imp 1669 955
all 1670
spec 703 1 1006
spec 702 765 1672
spec 1671 0 1673
spec 1665 1 1674
spec 180 1 1006
spec 179 51 1676
mp 1131 1677 1238
mp 849 1006 1678
= 1510 1
spec 3 1 1006
= 1510 13
refl 1019
law 1683
subst 1682 1013 0 1295 1684
subst 1680 2 1 1681 1685
mp 1657 1679 1686
intro 1687
mp 1660 1675 1688
mp 1594 1656 1689
mp 1580 1006 1006
intro 1691
intro 1692
mp 1582 1690 1693
intro 1694
dne 1695
refl 1
law 1697
mp 1578 1696 1698
mp 1319 1577 1699
mp 776 1311 1700
intro 1701
intro 1702
intro 1703
gen 1704
gen 1705
gen 1706
gen 1707
gen 1708
intro 1709
+ 532 677
= 1711 749
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
+ 532 679
= 748 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
* 676 132
* 862 5
+ 1727 1728
* 862 1
+ 814 1730
= 1729 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
+ 814 1728
+ 17 1730
= 1739 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
= 1729 1740
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1747 1754
imp 1738 1755
* 862 283
* 912 5
+ 1757 1758
* 912 1
+ 117 1760
= 1759 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
+ 117 1758
+ 17 1760
= 1769 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 1759 1770
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1777 1784
imp 1768 1785
all 1786
* 956 5
+ 132 1788
* 956 1
+ 117 1790
= 1789 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
+ 117 1788
+ 17 1790
= 1799 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 1789 1800
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1807 1814
imp 1798 1815
all 1816
all 1817
spec 420 132 1006
spec 1818 153 1819
spec 1787 69 1820
spec 1756 70 1821
+ 676 1728
+ 283 1730
= 1823 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
* 676 17
+ 1832 1728
+ 1163 1730
= 1833 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1831 1841
+ 862 1758
= 1843 1761
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
* 862 17
+ 1851 1758
+ 473 1760
= 1852 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1850 1860
all 1861
+ 151 1788
+ 473 1790
= 1863 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1798 1871
all 1872
all 1873
spec 720 132 1006
spec 1874 117 1875
spec 1862 17 1876
spec 1842 5 1877
mp 687 1878 1006
mp 1726 1822 1879
+ 132 1728
+ 117 1730
= 1881 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
+ 722 1728
+ 724 1730
= 1890 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1889 1898
+ 283 1758
= 1900 1761
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
* 17 283
+ 1908 1758
+ 724 1760
= 1909 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1907 1917
all 1918
+ 722 1788
+ 724 1790
= 1920 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1798 1928
all 1929
all 1930
spec 736 132 1006
spec 1931 5 1932
spec 1919 1 1933
spec 1899 17 1934
mp 746 1935 1006
mp 1718 1880 1936
intro 1937
intro 1938
gen 1939
gen 1940
gen 1941
gen 1942
gen 1943
mp 763 1710 1944
intro 1945
* 117 283
+ 1947 677
* 117 132
+ 1949 679
= 1948 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
* 132 676
+ 1958 1728
* 132 283
+ 1960 1730
= 1959 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
* 676 473
+ 1947 1969
= 1970 1950
imp 1971 89
all 1972
imp 1973 89
spec 1966 69 1006
* 283 69
+ 722 1976
* 283 70
+ 724 1978
= 1977 1979
spec 1972 70 1006
= 1970 1
* 17 296
+ 283 1832
* 117 1984
= 1985 1
* 17 297
+ 132 677
* 117 1988
= 1989 1
* 1 1908
+ 1991 724
* 676 153
+ 1949 1993
= 1 1994
= 1994 1
+ 724 1991
+ 1949 1
+ 1 1949
= 1998 1999
spec 15 724 1006
spec 2000 1991 2001
= 1994 1998
= 1993 1
* 283 1254
* 5 117
* 676 2006
= 2007 1
* 1 1163
* 676 117
* 5 2010
= 2011 59
* 1 676
= 679 2013
spec 66 283 1006
spec 2014 17 2015
refl 2009
law 2017
subst 2012 1163 1908 2016 2018
* 1 283
* 2020 17
* 5 676
* 2022 1
* 5 679
= 2023 2024
spec 86 1 1006
spec 85 283 2026
spec 2025 17 2027
* 287 17
* 677 117
* 1 117
= 2030 2031
spec 2014 1 2015
refl 2029
law 2034
subst 2032 287 2020 2033 2035
= 1 2030
* 677 1
* 676 59
= 2038 2039
* 1728 1
* 862 59
= 2041 2042
all 2043
spec 86 283 1006
spec 2044 1 2045
spec 2040 17 2046
subst 2037 2029 2005 2047 2035
subst 2008 2029 2021 2036 2048
subst 2008 2021 2009 2028 2049
subst 2008 2009 1991 2019 2050
= 1993 679
= 247 2031
spec 66 17 1006
spec 2053 1 2054
refl 1978
law 2056
subst 2052 70 1254 2055 2057
subst 2004 2005 1991 2051 2058
refl 1979
law 2060
subst 2003 1978 1991 2059 2061
subst 1996 1997 1992 2002 2062
subst 1995 1979 1992 2063 2061
+ 2020 117
* 17 2065
+ 2022 132
* 117 2067
= 2068 1
* 17 2020
+ 2070 724
* 117 2022
+ 2072 1949
= 2073 1999
= 2072 1
* 1254 283
* 2006 1
* 5 247
= 2077 2078
spec 85 17 2026
spec 2079 283 2080
* 70 283
* 153 676
= 2083 2013
refl 2082
law 2085
subst 2084 70 1254 2055 2086
= 1 2083
* 153 1
* 117 59
= 2089 2090
* 310 1
* 132 59
= 2092 2093
all 2094
spec 86 17 1006
spec 2095 1 2096
spec 2091 283 2097
subst 2088 2082 2070 2098 2086
subst 2075 2082 2076 2087 2099
subst 2075 2076 1991 2081 2100
refl 2071
law 2102
subst 2074 2070 1991 2101 2103
+ 2022 1
* 117 2105
+ 2072 247
= 2106 2107
* 132 8
+ 310 312
= 2109 2110
all 2111
spec 74 17 1006
spec 2112 2020 2113
spec 2108 117 2114
subst 2069 2071 1992 2104 2115
= 1989 247
= 1988 1
+ 117 2020
+ 1 132
= 133 2120
spec 15 117 1006
spec 2121 2020 2122
= 1988 133
refl 297
law 2125
subst 2124 287 2020 2033 2126
subst 2118 2119 2065 2123 2127
refl 1987
law 2129
subst 2117 297 2065 2128 2130
subst 1990 2066 1992 2116 2131
subst 1990 1992 1979 2064 2132
= 1985 247
refl 1983
law 2135
subst 2134 296 297 1006 2136
subst 1986 1987 1979 2133 2137
* 5 1908
+ 2139 722
= 1 1985
* 5 283
+ 2142 132
* 17 2143
* 17 676
+ 2145 283
* 117 2146
= 2147 1
* 17 2142
+ 2149 722
* 117 2145
+ 2151 1947
+ 1 1947
= 2152 2153
= 2151 1
* 5 17
* 2156 283
* 724 1
* 17 247
= 2158 2159
all 2091
spec 86 5 1006
spec 2161 17 2162
spec 2160 283 2163
* 69 283
* 473 676
= 2166 2013
spec 2053 5 2054
refl 2165
law 2169
subst 2167 69 2156 2168 2170
= 1 2166
* 473 1
* 117 70
= 2173 2174
spec 2095 5 2096
spec 2175 283 2176
subst 2172 2165 2149 2177 2170
subst 2155 2165 2157 2171 2178
subst 2155 2157 2139 2164 2179
refl 2150
law 2181
subst 2154 2149 2139 2180 2182
+ 2145 1
* 117 2184
+ 2151 247
= 2185 2186
spec 2112 2142 2113
spec 2187 132 2188
subst 2148 2150 2140 2183 2189
= 1984 1
+ 132 2142
+ 1 283
= 1158 2193
spec 15 132 1006
spec 2194 2142 2195
= 1984 1158
spec 2014 5 2015
refl 296
law 2199
subst 2197 284 2142 2198 2200
subst 2191 2192 2143 2196 2201
subst 2134 296 2143 2202 2136
subst 1986 2144 2140 2190 2203
subst 2141 1983 2140 2204 2136
+ 722 2139
+ 1947 1
= 2207 2153
spec 15 722 1006
spec 2208 2139 2209
= 1970 2207
= 1969 1
* 283 2156
* 676 724
= 2214 1
* 5 1163
* 17 2010
= 2217 70
refl 2216
law 2219
subst 2218 1163 1908 2016 2220
* 2142 17
* 2145 1
* 17 679
= 2223 2224
spec 2161 283 2162
spec 2225 17 2226
* 284 17
* 1832 117
= 2229 2031
refl 2228
law 2231
subst 2230 284 2142 2198 2232
= 1 2229
* 1832 1
* 676 70
= 2235 2236
spec 2044 5 2045
spec 2237 17 2238
subst 2234 2228 2213 2239 2232
subst 2215 2228 2222 2233 2240
subst 2215 2222 2216 2227 2241
subst 2215 2216 2139 2221 2242
= 1969 679
refl 1976
law 2245
subst 2244 69 2156 2168 2246
subst 2212 2213 2139 2243 2247
refl 1977
law 2249
subst 2211 1976 2139 2248 2250
subst 1982 2206 2140 2210 2251
subst 1982 2140 1983 2205 2252
subst 1982 1983 1979 2138 2253
mp 1980 1981 2254
intro 2255
mp 1974 1975 2256
intro 2257
mp 1968 1006 2258
intro 2259
gen 2260
mp 300 1006 2261
intro 2262
dne 2263
mp 1957 1006 2264
intro 2265
gen 2266
mp 303 1006 2267
intro 2268
dne 2269
intro 2270
gen 2271
gen 2272
gen 2273
gen 2274
mp 737 1946 2275
intro 2276
+ 747 1969
= 2278 1719
imp 2279 89
all 2280
imp 2281 89
spec 1736 69 1006
+ 151 1976
+ 473 1978
= 2284 2285
spec 2280 70 1006
= 2278 1
* 296 17
* 1984 117
= 2290 1
* 297 17
* 1988 117
= 2293 1
+ 532 1993
= 1 2295
= 2295 1
+ 1 1993
= 2295 2298
* 1 132
= 312 2300
spec 66 117 1006
spec 2301 17 2302
refl 2285
law 2304
subst 2299 473 724 2303 2305
subst 2297 1979 1997 2062 2306
subst 2297 1997 1992 2002 2307
subst 2296 2285 1992 2308 2305
* 2065 17
* 2067 117
= 2311 1
+ 2021 473
* 2022 117
+ 2314 532
= 2315 1
+ 1991 473
* 117 676
* 5 2318
+ 2319 532
+ 2319 1
= 2320 2321
refl 2317
law 2323
subst 2322 473 724 2303 2324
+ 1 532
= 2315 2326
= 2314 1
subst 2328 2009 1991 2019 2028
refl 2313
law 2330
subst 2327 2021 1991 2329 2331
subst 2316 2317 1992 2325 2332
* 2067 1
+ 2023 312
= 2334 2335
* 17 862
+ 2337 5
* 2338 1
* 2337 1
+ 2340 59
= 2339 2341
all 2342
spec 80 2020 1006
spec 2343 117 2344
spec 2336 17 2345
subst 2312 2313 1992 2333 2346
= 2293 2031
refl 2292
law 2349
subst 2348 297 2065 2128 2350
subst 2294 2310 1992 2347 2351
subst 2294 1992 2285 2309 2352
= 2290 2031
refl 2289
law 2355
subst 2354 296 297 1006 2356
subst 2291 2292 2285 2353 2357
= 1 2290
* 2143 17
* 2146 117
= 2361 1
+ 2222 151
* 2145 117
+ 2364 747
= 2365 1
+ 2139 151
* 17 2318
+ 2368 747
+ 2368 1
= 2369 2370
= 287 2020
spec 66 132 1006
spec 2372 17 2373
refl 2367
law 2375
subst 2371 151 722 2374 2376
+ 1 747
= 2365 2378
= 2364 1
subst 2380 2216 2139 2221 2227
refl 2363
law 2382
subst 2379 2222 2139 2381 2383
subst 2366 2367 2140 2377 2384
* 2146 1
+ 2223 287
= 2386 2387
* 117 862
+ 2389 5
* 2390 1
* 2389 1
+ 2392 59
= 2391 2393
all 2394
spec 80 2142 1006
spec 2395 132 2396
spec 2388 17 2397
subst 2362 2363 2140 2385 2398
subst 2354 296 2143 2202 2356
subst 2291 2360 2140 2399 2400
subst 2359 2289 2140 2401 2356
+ 1 1969
= 2278 2403
refl 2284
law 2405
subst 2404 151 722 2374 2406
subst 2288 1977 2206 2251 2407
subst 2288 2206 2140 2210 2408
subst 2288 2140 2289 2402 2409
subst 2288 2289 2285 2358 2410
mp 2286 2287 2411
intro 2412
mp 2282 2283 2413
intro 2414
mp 1738 1006 2415
intro 2416
gen 2417
mp 300 1006 2418
intro 2419
dne 2420
mp 1726 1006 2421
intro 2422
gen 2423
mp 303 1006 2424
intro 2425
dne 2426
intro 2427
gen 2428
gen 2429
gen 2430
gen 2431
mp 721 2277 2432
intro 2433
+ 17 51
+ 2435 1
+ 5 51
= 2436 2437
imp 2438 89
all 2439
imp 2440 89
+ 132 5
+ 2442 1
= 2443 18
imp 2444 89
all 2445
imp 2446 89
= 133 17
imp 2448 89
all 2449
imp 2450 89
imp 2447 2451
all 2452
spec 171 5 1006
spec 2453 1 2454
spec 169 51 2455
= 174 2437
imp 2457 89
all 2458
imp 2459 89
= 2436 173
imp 2461 89
all 2462
imp 2463 89
+ 117 51
+ 2465 1
= 2466 429
imp 2467 89
all 2468
imp 2469 89
= 527 5
imp 2471 89
all 2472
imp 2473 89
= 2466 5
imp 2475 89
all 2476
imp 2477 89
imp 2474 2478
imp 2470 2479
+ 1 51
+ 132 51
+ 2482 1
= 2483 17
imp 2484 89
all 2485
imp 2486 89
= 2483 5
imp 2488 89
all 2489
imp 2490 89
imp 113 2491
imp 2487 2492
all 2493
spec 130 2437 1006
spec 2494 6 2495
spec 2480 2481 2496
= 2437 6
= 2435 1
imp 2499 2478
spec 115 2437 1006
spec 2500 6 2501
+ 51 5
= 1 173
= 173 1
= 25 42
spec 15 5 1006
spec 2506 51 2507
= 1 2435
+ 5 0
s 2510
+ 17 0
s 2512
= 2513 198
add0 5
law 2515
refl 2511
law 2517
subst 2514 2510 5 2516 2518
addS 5 0
law 2520
subst 2499 2511 6 2519 2521
refl 2437
law 2523
subst 2509 2437 6 2522 2524
subst 2505 2437 2503 2508 2525
refl 6
law 2527
subst 2504 6 2503 2526 2528
subst 2499 2503 6 2529 2508
mp 2498 2502 2530
mp 2464 2497 2531
= 7 2437
imp 2533 89
all 2534
imp 2535 89
= 527 173
imp 2537 89
all 2538
imp 2539 89
imp 191 2474
imp 2540 2541
= 506 17
imp 2543 89
all 2544
imp 2545 89
= 506 5
imp 2547 89
all 2548
imp 2549 89
imp 113 2550
imp 2546 2551
all 2552
spec 130 6 1006
spec 2553 198 2554
spec 2542 2481 2555
mp 178 2556 1006
= 198 2481
= 6 1
imp 2559 191
spec 115 198 1006
spec 2560 2481 2561
= 1 2437
spec 15 1 1006
spec 14 51 2564
refl 2481
law 2566
subst 2563 2481 221 2565 2567
= 2437 1
+ 1 0
s 2570
= 2511 198
add0 1
law 2573
refl 2571
law 2575
subst 2572 2570 1 2574 2576
addS 1 0
law 2578
subst 2569 2571 198 2577 2579
subst 2563 2481 198 2580 2567
subst 2559 2481 221 2565 2581
subst 2559 221 2481 2568 2582
mp 2558 2562 2583
mp 2536 2557 2584
mp 2460 2532 2585
mp 2441 2456 2586
intro 2587
gen 2588
gen 2589
mp 707 2434 2590
intro 2591
= 0 17
= 0 1
imp 2594 89
imp 225 2595
spec 194 0 1006
spec 2596 17 2597
= 221 173
imp 2599 89
all 2600
imp 2601 89
imp 191 225
imp 2602 2603
imp 113 225
imp 495 2605
all 2606
spec 130 51 1006
spec 2607 198 2608
spec 2604 17 2609
imp 102 427
spec 180 0 1006
spec 2611 1 2612
spec 102 1 1006
mp 102 2613 2614
mp 427 2610 2615
mp 393 1006 1006
intro 2617
intro 2618
mp 451 1006 2619
intro 2620
dne 2621
mp 393 2616 2622
mp 468 2598 2623
refl 17
law 2625
subst 560 17 0 1006 2626
mp 2593 2624 2627
intro 2628
dne 2629
intro 2630
mp 561 1006 2631
mp 393 1006 2622
spec 564 5 1006
mp 449 1006 1006
intro 2635
intro 2636
mp 451 1006 2637
intro 2638
dne 2639
mp 449 2634 2640
intro 2641
mp 566 2633 2642
intro 2643
intro 2644
mp 570 2632 2645
intro 2646
intro 2647
gen 2648
gen 2649
gen 2650
gen 2651
mp 704 2592 2652
intro 2653
imp 640 89
= 1881 1740
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
= 527 676
imp 2663 89
all 2664
imp 2665 89
= 7 676
imp 2667 89
all 2668
imp 2669 89
imp 2670 548
imp 2666 2671
imp 2662 2672
= 174 862
imp 2674 89
all 2675
imp 2676 89
= 7 862
imp 2678 89
all 2679
imp 2680 89
imp 2681 109
imp 2677 2682
imp 1777 2683
all 2684
spec 398 132 1006
spec 2685 5 2686
spec 2673 1 2687
= 678 739
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
+ 283 679
= 738 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
+ 676 1730
= 1881 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 1823 1740
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 2662
imp 2711 2719
= 1900 1770
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 1777 2727
imp 1907 2728
all 2729
spec 1818 5 1819
spec 2730 117 2731
spec 2720 1 2732
= 283 0
imp 2734 1530
= 221 676
imp 2736 89
all 2737
imp 2738 89
+ 679 5
= 2740 283
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2670 2745
imp 2746 89
imp 2739 2747
imp 2748 89
imp 2735 2749
imp 2750 89
+ 17 1728
= 2752 2704
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2751 2759
= 1 283
imp 463 2761
= 589 676
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 372 2767
imp 2768 89
imp 495 2769
imp 2770 89
imp 2762 2771
imp 2772 89
+ 862 247
= 270 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2773 2781
all 2782
spec 611 117 1006
spec 2783 132 2784
spec 2760 5 2785
mp 662 2786 1006
mp 2703 2733 2787
= 1988 739
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
+ 283 1728
= 2796 1740
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 2718
imp 1831 2804
= 1843 1770
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 1777 2812
imp 1850 2813
all 2814
spec 1818 117 1819
spec 2815 17 2816
spec 2805 1 2817
mp 687 2818 1006
+ 17 677
= 2820 680
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
+ 117 1728
= 2828 1740
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
= 2752 1882
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2835 2842
+ 17 1758
= 2844 1761
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 1777 2851
all 2852
spec 332 132 1006
spec 2853 1 2854
spec 2843 17 2855
imp 2734 560
= 2740 132
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2670 2862
imp 2863 89
imp 2739 2864
imp 2865 89
imp 2857 2866
imp 2867 89
= 2752 1824
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2868 2875
imp 463 1530
= 589 283
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 372 2882
imp 2883 89
imp 495 2884
imp 2885 89
imp 2877 2886
imp 2887 89
+ 676 247
= 270 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2888 2896
all 2897
spec 611 17 1006
spec 2898 132 2899
spec 2876 1 2900
mp 675 2901 1006
mp 2827 2856 2902
mp 2795 2819 2903
mp 2695 2788 2904
mp 746 2688 2905
mp 659 1006 1006
intro 2907
intro 2908
mp 661 1006 2909
intro 2910
dne 2911
= 0 132
imp 2913 89
= 2 283
imp 2915 89
all 2916
imp 2917 89
imp 2595 225
imp 102 2919
spec 215 0 1006
spec 2920 132 2921
spec 102 132 1006
mp 2918 2922 2923
refl 0
law 2925
subst 196 0 132 1006 2926
mp 640 1006 2927
intro 2928
mp 2914 2924 2929
mp 646 2912 2930
mp 650 1006 1006
intro 2932
intro 2933
mp 657 2931 2934
intro 2935
dne 2936
mp 650 2906 2937
mp 672 1006 1006
intro 2939
intro 2940
mp 674 1006 2941
intro 2942
dne 2943
mp 646 2944 2930
mp 541 1006 1006
intro 2946
intro 2947
mp 670 2945 2948
intro 2949
dne 2950
mp 541 2938 2951
mp 109 1006 2952
intro 2953
= 132 1
mp 663 1006 1006
intro 2956
intro 2957
mp 674 1006 2958
intro 2959
dne 2960
mp 640 2961 1006
subst 1595 1 17 2962 1698
+ 283 623
+ 132 48
= 2964 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 117 17
imp 2972 2973
imp 2973 2972
imp 2975 89
imp 2974 2976
+ 676 623
= 2978 625
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 2955
imp 2955 2985
imp 2987 89
imp 2986 2988
imp 2989 89
spec 638 117 1006
spec 2990 17 2991
mp 2974 1006 1006
intro 2993
intro 2994
mp 2977 2992 2995
intro 2996
dne 2997
+ 676 69
+ 283 70
= 2999 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
subst 3007 132 0 1006 1006
mp 2972 2998 3008
subst 2955 17 1 2963 3009
mp 642 1006 1006
intro 3011
intro 3012
mp 661 1006 3013
intro 3014
dne 3015
mp 640 3016 1006
subst 548 117 1 3010 3017
mp 109 1006 3018
intro 3019
mp 2655 2954 3020
intro 3021
dne 3022
intro 3023
mp 688 1006 3024
= 738 680
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
+ 117 679
= 678 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
+ 132 1730
= 1823 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 2662 2718
imp 3048 3049
spec 2815 5 2816
spec 3050 17 3051
= 2752 3041
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 2662 3059
spec 2853 5 2854
spec 3060 117 3061
mp 2703 3062 2787
mp 3040 3052 3063
subst 587 5 1 1006 1575
subst 2875 1 5 3065 2902
mp 3032 3064 3066
intro 3067
mp 689 3025 3068
intro 3069
intro 3070
intro 3071
gen 3072
gen 3073
gen 3074
gen 3075
gen 3076
mp 699 2654 3077
intro 3078
* 0 17
+ 132 3080
= 3081 1
= 624 1
add0 17
law 3084
= 624 118
spec 49 1 1006
refl 625
law 3088
subst 3086 48 0 3087 3089
subst 3083 2512 17 3085 3090
subst 3082 625 17 3091 1006
= 1 3081
+ 117 0
add0 117
law 3095
= 3081 133
spec 49 5 1006
refl 624
law 3099
subst 3097 623 0 3098 3100
subst 3082 3094 117 3096 3101
subst 3093 624 117 3102 3100
subst 2955 624 17 3092 3103
mp 2973 1006 3104
intro 3105
gen 3106
mp 628 1006 3107
intro 3108
dne 3109
mp 37 1006 3110
intro 3111
gen 3112
mp 631 1006 3113
intro 3114
dne 3115
intro 3116
mp 633 1006 3117
+ 132 623
= 3119 625
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
+ 17 623
= 3127 625
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
spec 621 0 1006
spec 3134 5 3135
subst 3126 5 1 1006 3136
intro 3137
mp 634 3118 3138
intro 3139
gen 3140
gen 3141
mp 639 3079 3142
intro 3143
* 17 0
+ 5 3145
+ 5 70
= 3146 3147
imp 3148 89
all 3149
imp 3150 89
spec 618 0 1006
* 5 0
+ 1 3153
= 3154 3154
spec 3149 0 1006
refl 3154
law 3157
mp 3155 3156 3158
intro 3159
mp 3151 3152 3160
intro 3161
gen 3162
gen 3163
mp 622 3144 3164
intro 3165
imp 462 196
+ 153 1
= 3168 132
imp 3169 89
imp 472 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 468 3175
imp 3176 89
imp 3167 3177
imp 3178 89
imp 3179 89
all 3180
= 448 283
imp 3182 89
imp 393 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 495 3188
imp 3189 89
imp 491 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
spec 503 17 1006
spec 3195 5 3196
+ 283 312
= 311 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
spec 3203 1 1006
+ 117 3145
= 3147 3207
spec 603 0 1006
= 270 1
+ 153 17
= 3211 1
* 117 0
+ 132 3213
= 1 3214
= 3214 1
= 3214 133
mul0 17
law 3218
refl 3207
law 3220
subst 3217 3145 0 3219 3221
subst 3216 3094 117 3096 3222
subst 3215 3207 117 3223 3221
imp 462 641
+ 247 17
= 3226 132
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 389 3231
imp 3232 89
imp 468 3233
imp 3234 89
imp 3225 3235
imp 3236 89
= 117 0
imp 3238 463
= 221 132
imp 3240 89
all 3241
imp 3242 89
= 152 283
imp 3244 89
imp 541 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3239 3252
imp 3253 89
imp 3238 1530
+ 312 5
= 3256 283
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 472 3261
imp 3262 89
imp 3243 3263
imp 3264 89
imp 3255 3265
imp 3266 89
imp 3267 3169
imp 3254 3268
imp 640 463
= 1164 676
imp 3271 89
imp 2670 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 646 3277
imp 3278 89
imp 3270 3279
imp 3280 89
imp 640 2761
= 664 676
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 541 3287
imp 3288 89
imp 646 3289
imp 3290 89
imp 3282 3291
imp 3292 89
imp 3293 543
imp 3281 3294
all 3295
= 474 862
imp 3297 89
imp 472 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 468 3303
imp 3304 89
imp 464 3305
imp 3306 89
= 1 676
imp 462 3308
= 562 862
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 393 3314
imp 3315 89
imp 468 3316
imp 3317 89
imp 3309 3318
imp 3319 89
= 448 676
imp 3320 3321
imp 3307 3322
all 3323
all 3324
spec 585 117 1006
spec 3325 17 3326
spec 3296 1 3327
spec 3269 5 3328
mp 3179 3329 1006
mp 3237 3330 1006
subst 3212 117 3207 3224 3331
+ 1254 5
= 1 3211
= 3211 42
refl 589
law 3336
subst 3335 70 1254 2055 3337
subst 3334 589 3333 3338 3337
+ 5 1254
spec 2506 1254 2507
= 270 25
refl 3147
law 3343
subst 3342 70 1254 2055 3344
subst 3210 3340 3333 3341 3345
subst 3210 3333 589 3339 3346
subst 3210 589 3207 3332 3347
mp 3208 3209 3348
intro 3349
mp 605 3206 3350
intro 3351
mp 3205 1006 3352
intro 3353
gen 3354
mp 3181 3197 3355
intro 3356
dne 3357
intro 3358
gen 3359
gen 3360
gen 3361
mp 612 3166 3362
intro 3363
imp 462 89
imp 3238 462
= 1083 283
imp 3367 89
imp 541 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3243 3373
imp 3374 89
imp 3366 3375
imp 3376 89
imp 3267 478
imp 3377 3378
imp 3243 3379
imp 3293 546
imp 3281 3381
imp 646 3382
all 3383
imp 3321 89
imp 393 3385
imp 3386 89
imp 3320 3387
imp 3307 3388
imp 468 3389
all 3390
all 3391
spec 579 117 1006
spec 3392 17 3393
spec 3384 5 3394
spec 3380 1 3395
imp 2593 89
= 2 117
imp 3398 89
all 3399
imp 3400 89
spec 2920 17 2921
spec 102 17 1006
mp 3401 3402 3403
subst 196 0 17 1006 2926
mp 462 1006 3405
intro 3406
mp 3397 3404 3407
mp 468 3396 3408
mp 485 3409 1006
mp 573 3410 1006
mp 451 3411 2637
intro 3412
dne 3413
mp 449 1006 3414
intro 3415
+ 473 5
= 3417 1
mp 561 1006 1006
intro 3419
intro 3420
mp 572 1006 3421
intro 3422
dne 3423
mp 462 3424 1006
= 3417 13
= 473 1
= 473 1254
refl 69
law 3429
subst 3428 17 0 1006 3430
subst 3427 623 0 3098 3431
refl 448
law 3433
subst 3426 69 0 3432 3434
subst 3418 2 1 1681 3435
subst 3418 1 117 3425 3436
mp 449 1006 3437
intro 3438
mp 3365 3416 3439
intro 3440
dne 3441
intro 3442
intro 3443
gen 3444
gen 3445
gen 3446
gen 3447
mp 586 3364 3448
intro 3449
mp 482 1006 1006
intro 3451
intro 3452
mp 484 1006 3453
intro 3454
dne 3455
mp 468 3456 1006
= 174 132
imp 3458 89
all 3459
imp 3460 89
= 3417 132
imp 3462 89
imp 3461 3463
imp 3464 89
+ 312 17
= 3466 283
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3461 3471
imp 3472 89
imp 531 3468
imp 3474 89
+ 814 1
= 3476 676
imp 3477 89
imp 2670 3478
imp 3479 89
= 5 17
imp 3481 89
imp 873 3482
+ 532 5
= 3484 283
imp 3485 89
imp 650 3486
imp 3487 89
+ 814 17
= 3489 676
imp 3490 89
imp 2666 3491
imp 3492 89
+ 284 1
= 3494 676
imp 3495 89
imp 2670 3496
imp 3497 89
= 132 5
imp 3499 549
imp 3500 89
imp 3498 3501
imp 3493 3502
= 506 862
imp 3504 89
all 3505
imp 3506 89
+ 764 117
= 3508 862
imp 3509 89
imp 3507 3510
imp 3511 89
+ 677 1
= 3513 862
imp 3514 89
imp 2681 3515
imp 3516 89
= 283 5
imp 873 89
imp 3518 3519
imp 3520 89
imp 3517 3521
imp 3512 3522
all 3523
= 527 912
imp 3525 89
all 3526
imp 3527 89
+ 863 17
= 3529 912
imp 3530 89
imp 3528 3531
imp 3532 89
= 7 912
imp 3534 89
all 3535
imp 3536 89
+ 1728 1
= 3538 912
imp 3539 89
imp 3537 3540
imp 3541 89
= 676 5
imp 3543 549
imp 3544 89
imp 3542 3545
imp 3533 3546
all 3547
all 3548
= 527 956
imp 3550 89
all 3551
imp 3552 89
+ 1371 17
= 3554 956
imp 3555 89
imp 3553 3556
imp 3557 89
= 7 956
imp 3559 89
all 3560
imp 3561 89
+ 1758 1
= 3563 956
imp 3564 89
imp 3562 3565
imp 3566 89
imp 3567 551
imp 3558 3568
all 3569
all 3570
all 3571
v n10
= 533 3573
imp 3574 89
imp 531 3575
imp 3576 89
= 542 3573
imp 3578 89
imp 541 3579
imp 3580 89
imp 3581 551
imp 3577 3582
all 3583
all 3584
all 3585
all 3586
spec 558 283 1006
spec 3587 132 3588
spec 3572 117 3589
spec 3549 5 3590
spec 3524 1 3591
spec 3503 17 3592
mp 3488 3593 1006
mp 3475 3594 1006
mp 3481 1006 1006
intro 3596
intro 3597
mp 3483 3595 3598
intro 3599
dne 3600
subst 3480 5 17 3601 1006
intro 3602
mp 531 1006 1006
mp 3467 3604 1006
intro 3605
mp 3475 3603 3606
mp 537 1006 3607
intro 3608
gen 3609
mp 3469 1006 3610
intro 3611
dne 3612
intro 3613
mp 3470 1006 1006
intro 3615
intro 3616
mp 3472 1006 3617
intro 3618
dne 3619
mp 3470 3614 3620
intro 3621
mp 3461 1006 1006
intro 3623
intro 3624
mp 3472 1006 3625
intro 3626
dne 3627
mp 3461 3622 3628
intro 3629
imp 3238 1190
imp 3243 3473
imp 3632 89
imp 3631 3633
mp 3632 1006 1006
intro 3635
intro 3636
mp 3634 1006 3637
intro 3638
dne 3639
mp 3243 3640 1006
mp 3473 3630 3641
intro 3642
mp 475 1006 1006
intro 3644
intro 3645
mp 477 1006 3646
intro 3647
dne 3648
mp 475 3643 3649
intro 3650
mp 472 1006 1006
intro 3652
intro 3653
mp 477 1006 3654
intro 3655
dne 3656
mp 472 3651 3657
intro 3658
mp 478 3659 1006
mp 3465 1006 3660
intro 3661
gen 3662
mp 480 3457 3663
intro 3664
dne 3665
intro 3666
intro 3667
intro 3668
gen 3669
gen 3670
gen 3671
gen 3672
mp 580 3450 3673
intro 3674
= 283 198
imp 3676 89
all 3677
spec 422 132 1006
= 221 429
imp 3680 89
all 3681
imp 3682 89
= 221 505
imp 3684 89
all 3685
imp 3686 89
imp 2550 225
imp 3687 3688
spec 2607 173 2608
spec 3689 132 3690
spec 2611 17 2612
mp 3401 3692 3403
mp 3683 3691 3693
intro 3604
intro 3695
mp 536 1006 3696
intro 3697
dne 3698
mp 531 3694 3699
mp 646 3679 3700
= 132 17
imp 547 89
imp 3702 3703
imp 3704 89
= 506 6
imp 3706 89
all 3707
imp 3708 89
* 198 132
+ 3710 117
= 3711 676
imp 3712 89
imp 3709 3713
imp 3714 89
* 198 17
+ 3716 5
= 3717 676
imp 3718 89
imp 178 3719
imp 3720 89
= 118 283
imp 3722 89
all 3723
imp 3724 89
+ 676 1
= 3726 5
imp 3727 89
all 3728
imp 3729 89
= 8 676
imp 3731 89
all 3732
imp 3733 89
= 283 1
imp 3734 3735
imp 3730 3736
spec 219 132 1006
spec 3737 17 3738
* 6 117
+ 3740 17
= 3741 862
+ 58 132
= 3743 862
= 8 132
imp 3745 89
all 3746
imp 3747 89
imp 3744 3748
imp 3742 3749
imp 2540 3750
= 506 429
imp 3752 89
all 3753
imp 3754 89
* 173 5
+ 3756 117
= 3757 912
* 173 1
+ 3759 283
= 3760 912
imp 3761 209
imp 3758 3762
imp 3755 3763
all 3764
+ 507 1
= 3766 505
imp 3767 89
all 3768
imp 3769 89
* 429 5
+ 3771 132
= 3772 956
+ 434 17
= 3774 956
imp 3775 209
imp 3773 3776
imp 3770 3777
all 3778
all 3779
= 513 3573
= 516 3573
imp 3782 209
imp 3781 3783
imp 511 3784
all 3785
all 3786
all 3787
v n11
= 513 3789
= 516 3789
imp 3791 209
imp 3790 3792
imp 511 3793
all 3794
all 3795
all 3796
all 3797
spec 525 676 1006
spec 3798 1 3799
spec 3788 5 3800
spec 3780 117 3801
spec 3765 17 3802
spec 3751 132 3803
mp 178 3804 1006
mp 3718 3805 1006
mp 3712 3806 1006
mp 1162 3739 3807
= 3766 173
imp 3809 89
all 3810
imp 3811 89
* 6 283
+ 3813 132
= 3814 862
+ 58 17
= 3816 862
imp 3817 3734
imp 3815 3818
imp 3812 3819
s 676
+ 3821 1
= 3822 429
imp 3823 89
all 3824
imp 3825 89
+ 3756 283
= 3827 912
+ 3759 117
= 3829 912
imp 3830 209
imp 3828 3831
imp 3826 3832
all 3833
s 862
+ 3835 1
= 3836 505
imp 3837 89
all 3838
imp 3839 89
+ 3771 676
= 3841 956
imp 3842 3776
imp 3840 3843
all 3844
all 3845
spec 3788 117 3800
spec 3846 5 3847
spec 3834 132 3848
spec 3820 17 3849
mp 3709 3850 1006
mp 3712 3851 1006
mp 3718 3852 1006
mp 3725 3808 3853
mp 3702 1006 3854
+ 3710 5
= 3711 3856
= 2120 42
imp 3858 3702
= 2193 13
imp 3860 3518
all 3861
spec 46 117 1006
spec 3862 5 3863
spec 3859 3710 3864
= 3814 1
= 862 1
= 3741 3816
refl 132
law 3869
subst 2761 132 17 3854 3870
refl 3717
law 3872
subst 3868 17 132 3871 3873
= 1 3741
subst 3875 3717 676 1006 3873
subst 3867 3717 3856 3874 3876
subst 3866 676 3856 3877 1006
mp 3857 3865 3878
mp 547 3855 3879
intro 3880
intro 3881
mp 3718 1006 1006
intro 3883
intro 3884
mp 3720 1006 3885
intro 3886
dne 3887
mp 3718 3882 3888
intro 3889
mp 178 1006 1006
intro 3891
intro 3892
mp 3720 1006 3893
intro 3894
dne 3895
mp 178 3890 3896
intro 3897
+ 2031 17
= 3899 862
imp 3900 89
imp 2474 3901
imp 3902 89
subst 3903 283 198 1006 1006
mp 3721 3898 3904
intro 3905
mp 3712 1006 1006
intro 3907
intro 3908
mp 3714 1006 3909
intro 3910
dne 3911
mp 3712 3906 3912
intro 3913
mp 3709 1006 1006
intro 3915
intro 3916
mp 3714 1006 3917
intro 3918
dne 3919
mp 3709 3914 3920
intro 3921
= 3766 5
imp 3923 89
all 3924
imp 3925 89
+ 2020 132
= 3927 862
imp 3928 89
imp 3926 3929
imp 3930 89
subst 3931 283 198 1006 1006
mp 3715 3922 3932
mp 3705 1006 3933
intro 3934
gen 3935
mp 3678 3701 3936
intro 3937
dne 3938
intro 3939
intro 3940
gen 3941
gen 3942
gen 3943
gen 3944
gen 3945
gen 3946
mp 559 3675 3947
intro 3948
* 507 17
+ 3950 132
s 3951
+ 3952 1
= 3953 3951
imp 3954 89
all 3955
imp 3956 89
spec 186 513 1006
* 507 5
+ 3959 117
+ 3960 1
= 3961 3951
imp 3962 89
all 3963
imp 3964 89
= 3953 3960
imp 3966 89
all 3967
imp 3968 89
* 3821 117
+ 3970 283
s 3971
+ 3972 1
* 3821 17
+ 3974 132
= 3973 3975
imp 3976 89
all 3977
imp 3978 89
+ 3975 1
= 3980 5
imp 3981 89
all 3982
imp 3983 89
= 3973 5
imp 3985 89
all 3986
imp 3987 89
imp 3984 3988
imp 3979 3989
* 3835 132
+ 3991 676
s 3992
+ 3993 1
= 3994 17
imp 3995 89
all 3996
imp 3997 89
= 3994 5
imp 3999 89
all 4000
imp 4001 89
imp 113 4002
imp 3998 4003
all 4004
s 513
spec 130 4006 1006
spec 4005 516 4007
spec 3990 513 4008
+ 3950 507
+ 4010 1
= 4011 3960
imp 4012 89
all 4013
imp 4014 89
= 3953 4010
imp 4016 89
all 4017
imp 4018 89
+ 3970 3821
= 3973 4020
imp 4021 89
all 4022
imp 4023 89
+ 4020 1
= 4025 5
imp 4026 89
all 4027
imp 4028 89
imp 4029 3988
imp 4024 4030
+ 512 505
spec 4005 4032 4007
spec 4031 516 4033
+ 3950 505
+ 4035 1
= 4036 4010
imp 4037 89
all 4038
imp 4039 89
= 3953 4035
imp 4041 89
all 4042
imp 4043 89
+ 3970 507
= 3973 4045
imp 4046 89
all 4047
imp 4048 89
+ 4045 1
= 4050 5
imp 4051 89
all 4052
imp 4053 89
imp 4054 3988
imp 4049 4055
+ 512 429
spec 4005 4057 4007
spec 4056 4032 4058
= 4006 4057
= 3952 1
imp 4061 3988
spec 115 4006 1006
spec 4062 4057 4063
= 1 4035
addS 512 117
law 4066
refl 4057
law 4068
subst 4065 4057 4006 4067 4069
mp 4060 4064 4070
mp 4044 4059 4071
+ 3950 1
= 4073 3950
imp 4074 89
all 4075
imp 4076 89
+ 3970 1
= 4078 3970
imp 4079 89
all 4080
imp 4081 89
+ 3970 5
= 4050 4083
imp 4084 89
all 4085
imp 4086 89
imp 3926 4087
imp 4082 4088
+ 3991 1
= 4090 3991
imp 4091 89
all 4092
imp 4093 89
+ 3991 17
+ 4095 1
+ 3991 5
= 4096 4097
imp 4098 89
all 4099
imp 4100 89
imp 113 4101
imp 4094 4102
all 4103
s 912
* 4105 283
+ 4106 1
= 4107 117
imp 4108 89
all 4109
imp 4110 89
+ 4106 17
+ 4112 1
= 4113 140
imp 4114 89
all 4115
imp 4116 89
imp 113 4117
imp 4111 4118
all 4119
all 4120
spec 149 512 1006
spec 4121 512 4122
spec 4104 429 4123
spec 4089 505 4124
spec 97 512 1006
mp 4077 4125 4126
mp 511 4127 1006
mp 4040 4072 4128
mp 4019 4034 4129
+ 3959 1
= 4131 3960
imp 4132 89
all 4133
imp 4134 89
= 4011 3959
imp 4136 89
all 4137
imp 4138 89
= 4025 3974
imp 4140 89
all 4141
imp 4142 89
+ 3974 1
= 4144 5
imp 4145 89
all 4146
imp 4147 89
imp 4148 4029
imp 4143 4149
+ 3991 3835
+ 4151 1
= 4152 17
imp 4153 89
all 4154
imp 4155 89
= 4152 5
imp 4157 89
all 4158
imp 4159 89
imp 113 4160
imp 4156 4161
all 4162
spec 130 4032 1006
spec 4163 515 4164
spec 4150 516 4165
* 507 173
+ 4167 1
= 4168 3959
imp 4169 89
all 4170
imp 4171 89
= 4011 4167
imp 4173 89
all 4174
imp 4175 89
* 3821 429
= 4025 4177
imp 4178 89
all 4179
imp 4180 89
+ 4177 1
= 4182 5
imp 4183 89
all 4184
imp 4185 89
imp 4186 4029
imp 4181 4187
* 505 6
spec 4163 4189 4164
spec 4188 515 4190
= 4032 4189
= 4010 1
imp 4193 4029
spec 115 4032 1006
spec 4194 4189 4195
= 1 4167
mulS 505 5
law 4198
refl 4189
law 4200
subst 4197 4189 4032 4199 4201
mp 4192 4196 4202
mp 4176 4191 4203
= 3766 507
imp 4205 89
all 4206
imp 4207 89
= 3822 3821
imp 4209 89
all 4210
imp 4211 89
* 3821 5
= 4182 4213
imp 4214 89
all 4215
imp 4216 89
imp 2474 4217
imp 4212 4218
= 3836 3835
imp 4220 89
all 4221
imp 4222 89
* 3835 17
+ 4224 1
* 3835 5
= 4225 4226
imp 4227 89
all 4228
imp 4229 89
imp 113 4230
imp 4223 4231
all 4232
+ 4105 1
= 4234 117
imp 4235 89
all 4236
imp 4237 89
* 4105 17
+ 4239 1
= 4240 153
imp 4241 89
all 4242
imp 4243 89
imp 113 4244
imp 4238 4245
all 4246
all 4247
spec 162 505 1006
spec 4248 505 4249
spec 4233 6 4250
spec 4219 1 4251
spec 97 505 1006
mp 4208 4252 4253
mp 191 4254 1006
mp 4172 4204 4255
mp 4139 4166 4256
= 516 516
spec 4133 17 1006
refl 516
law 4260
mp 4258 4259 4261
intro 4262
mp 4135 4257 4263
mp 4015 4130 4264
mp 3969 4009 4265
= 516 513
= 3960 1
imp 4268 3984
spec 115 516 1006
spec 4269 513 4270
= 1 3951
refl 513
law 4273
subst 4272 513 283 1006 4274
subst 4268 283 513 4275 1006
mp 4267 4271 4276
mp 3965 4266 4277
mp 3957 3958 4278
intro 4279
imp 209 89
spec 374 1 1006
spec 373 5 4282
mp 4281 4283 1006
mp 191 4280 4284
intro 4285
dne 4286
intro 4287
intro 4288
intro 4289
gen 4290
gen 4291
gen 4292
gen 4293
gen 4294
gen 4295
mp 526 3949 4296
intro 4297
imp 1529 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 225 4304
spec 460 5 1006
spec 4305 1 4306
spec 2920 1 2921
mp 102 4308 2614
subst 196 0 1 1006 2926
mp 196 1006 4310
intro 4311
mp 2595 4309 4312
mp 225 4307 4313
imp 3181 89
imp 3238 196
imp 546 89
all 4317
imp 4318 89
imp 3243 4319
imp 4320 89
imp 4316 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
spec 4324 5 1006
imp 478 3377
imp 546 3281
all 4329
imp 3387 3307
all 4331
all 4332
spec 489 117 1006
spec 4333 17 4334
spec 4330 5 4335
spec 4328 1 4336
mp 452 4337 1006
mp 485 4327 4338
intro 4339
mp 4326 1006 4340
intro 4341
gen 4342
mp 454 1006 4343
intro 4344
dne 4345
mp 4315 1006 4346
intro 4347
gen 4348
mp 457 4314 4349
intro 4350
dne 4351
mp 502 1006 4352
intro 4353
= 0 0
imp 196 4355
+ 3153 1
= 4357 17
imp 4358 89
imp 372 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 225 4364
imp 4365 89
imp 4356 4366
imp 4367 89
spec 500 0 1006
intro 2926
mp 4356 1006 4370
spec 2596 1 2597
mp 225 4372 1006
subst 1595 1 0 1006 1698
mp 2594 4373 4374
intro 4375
dne 4376
intro 4377
mp 4365 4371 4378
intro 4379
mp 4368 4369 4380
intro 4381
mp 502 1006 4382
intro 4383
mp 197 4354 4384
intro 4385
dne 4386
gen 4387
gen 4388
mp 504 4298 4389
intro 4390
mp 464 1006 2631
spec 479 1 1006
mp 452 4393 1006
intro 4394
intro 4395
mp 482 4392 4396
intro 4397
intro 4398
gen 4399
gen 4400
gen 4401
gen 4402
mp 490 4391 4403
intro 4404
spec 422 1 1006
mp 225 4406 1006
imp 3175 89
all 4408
imp 4409 89
imp 3188 89
all 4411
imp 4412 89
subst 587 5 198 1006 1575
= 7 173
imp 4415 89
all 4416
imp 4417 89
+ 3759 5
= 4419 132
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
all 4427
spec 446 1 1006
spec 445 17 4429
= 7 505
imp 4431 89
all 4432
imp 4433 89
+ 3771 1
= 4435 283
imp 4436 89
imp 4434 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
= 7 507
imp 4446 89
all 4447
imp 4448 89
+ 512 1
= 4450 676
imp 4451 89
imp 4449 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
spec 4458 1 1006
= 174 429
imp 4462 89
all 4463
imp 4464 89
imp 4465 4421
imp 4466 89
spec 4440 5 1006
mp 4465 1006 1006
mp 4420 4469 1006
intro 4470
mp 4467 4468 4471
intro 4472
mp 4442 4461 4473
intro 4474
mp 4460 1006 4475
intro 4476
gen 4477
mp 4422 1006 4478
intro 4479
dne 4480
intro 4481
mp 4423 1006 1006
intro 4483
intro 4484
mp 4425 1006 4485
intro 4486
dne 4487
mp 4423 4482 4488
intro 4489
mp 4418 1006 1006
intro 4491
intro 4492
mp 4425 1006 4493
intro 4494
dne 4495
mp 4418 4490 4496
intro 4497
mp 4426 4498 1006
mp 4445 1006 4499
intro 4500
gen 4501
mp 4428 4430 4502
intro 4503
dne 4504
subst 4413 198 5 4414 4505
mp 4410 1006 4506
intro 4507
gen 4508
mp 201 4407 4509
intro 4510
dne 4511
intro 4512
gen 4513
gen 4514
mp 461 4405 4515
intro 4516
= 435 173
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 433 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 445 4527
all 4528
= 4419 0
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4418 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
ind 445
+ 58 0
= 4541 0
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 427 4546
imp 4547 89
spec 4537 0 1006
spec 427 1 1006
mp 427 1006 4550
* 198 0
+ 4552 0
= 4553 0
spec 4543 0 1006
* 6 0
+ 4556 0
= 4557 1
mul0 198
law 4559
add0 4552
law 4561
subst 4558 4552 0 4560 4562
mp 4554 4555 4563
intro 4564
mp 4545 4551 4565
intro 4566
mp 4548 4549 4567
intro 4568
mp 4539 4540 4569
+ 515 5
= 4571 429
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4434 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
mp 439 1006 1006
intro 4582
intro 4583
mp 441 1006 4584
intro 4585
dne 4586
* 507 1
+ 4588 5
= 4589 505
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4449 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 6 429
imp 4600 89
s 173
+ 4602 1
= 4603 505
imp 4604 89
all 4605
imp 4606 89
+ 515 173
= 4608 429
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4607 4613
imp 4614 89
spec 4597 6 1006
= 174 505
imp 4617 89
all 4618
imp 4619 89
imp 2505 89
s 429
+ 4622 1
= 4623 5
imp 4624 89
all 4625
imp 4626 89
imp 4621 4627
imp 2474 4628
spec 215 6 1006
spec 4629 429 4630
mp 4620 4631 1006
mp 4601 4632 1006
mp 4607 1006 4633
+ 434 6
= 4635 173
spec 4610 1 1006
+ 512 173
= 4638 1
s 435
+ 512 17
s 4641
= 4642 198
refl 4640
law 4644
subst 4643 435 17 1006 4645
addS 434 5
law 4647
subst 4639 4640 173 4646 4648
mp 4636 4637 4649
intro 4650
mp 4612 4634 4651
intro 4652
mp 4615 4616 4653
intro 4654
mp 4599 1006 4655
intro 4656
+ 515 0
= 4658 429
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 3687 4663
imp 4664 89
spec 4597 0 1006
spec 427 117 1006
mp 3687 1006 4667
* 429 198
+ 4669 0
= 4670 173
spec 4660 198 1006
+ 4189 0
= 4673 1
+ 434 429
= 4032 1
+ 64 1
+ 64 173
= 4677 4678
= 1 505
subst 2504 6 429 1006 2528
refl 429
law 4682
subst 4680 429 6 4681 4683
+ 58 6
refl 4685
law 4686
subst 4679 6 429 4684 4687
subst 4676 4635 173 4649 4688
mulS 429 1
law 4690
add0 4669
law 4692
subst 4674 4669 4675 4691 4693
subst 4674 4675 173 4689 4694
mp 4671 4672 4695
intro 4696
mp 4662 4668 4697
intro 4698
mp 4665 4666 4699
intro 4700
mp 4599 1006 4701
intro 4702
mp 4601 4657 4703
intro 4704
dne 4705
mp 4599 1006 4706
intro 4707
gen 4708
mp 438 4587 4709
intro 4710
dne 4711
intro 4712
mp 433 1006 1006
intro 4714
intro 4715
mp 441 1006 4716
intro 4717
dne 4718
mp 433 4713 4719
mp 4581 1006 4720
intro 4721
gen 4722
mp 444 1006 4723
intro 4724
dne 4725
intro 4726
gen 4727
mp 4529 4570 4728
gen 4729
mp 447 4517 4730
intro 4731
gen 2615
mp 428 4732 4733
intro 4734
spec 203 1 1006
mp 197 4736 4376
intro 4737
gen 4738
mp 423 4735 4739
intro 4740
= 2796 3041
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
+ 283 1760
= 1843 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
+ 912 1788
+ 676 1790
= 4756 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
* 912 138
+ 862 4765
= 4766 4748
imp 4767 89
all 4768
imp 4769 89
spec 4762 140 1006
* 862 140
+ 676 4772
* 862 25
+ 132 4774
= 4773 4775
spec 4768 25 1006
= 4766 1
* 862 117
+ 676 4779
+ 4780 1728
* 912 132
+ 862 4782
* 912 17
+ 4783 4784
= 4785 1
+ 283 1851
+ 4787 1728
+ 676 1371
+ 4789 4784
= 4790 1
+ 2796 1851
+ 676 4784
+ 4793 1371
= 4794 1
+ 3041 1851
+ 1900 1371
= 4797 1
* 1 862
+ 2337 132
+ 4799 4800
* 912 140
+ 283 4802
= 1 4803
= 4803 1
+ 4799 2337
+ 132 4806
* 5 912
* 117 912
+ 4808 4809
+ 283 4810
= 4811 1
+ 132 2337
+ 4799 4813
+ 283 4809
+ 4808 4815
+ 4808 1
= 4816 4817
spec 2194 2337 2195
refl 4814
law 4820
subst 4818 4813 4800 4819 4821
+ 283 4817
+ 4808 1158
= 4823 4824
+ 676 8
+ 5 3726
= 4826 4827
all 4828
spec 34 132 1006
spec 4829 4799 4830
spec 4825 2337 4831
subst 4812 4814 4801 4822 4832
= 4803 1158
= 4802 1
* 862 42
* 912 376
= 4837 1
+ 1730 1851
+ 1758 1371
= 4840 1
+ 4799 1851
+ 4808 1371
= 4843 4817
* 1 912
= 1760 4845
spec 66 862 1006
spec 4846 17 4847
refl 4842
law 4849
subst 4844 1851 2337 4848 4850
+ 1 1371
= 4840 4852
spec 4846 1 4847
refl 4839
law 4855
subst 4853 1730 4799 4854 4856
subst 4841 4842 4806 4851 4857
* 912 8
+ 1758 1760
= 4859 4860
* 956 8
+ 1788 1790
= 4862 4863
all 4864
spec 74 862 1006
spec 4865 1 4866
spec 4861 17 4867
subst 4838 4839 4806 4858 4868
= 4802 1760
+ 1 117
= 118 4871
spec 15 17 1006
spec 4872 1 4873
refl 4774
law 4875
subst 4870 25 42 4874 4876
subst 4835 4836 4806 4869 4877
refl 4775
law 4879
subst 4834 4774 4806 4878 4880
subst 4805 4807 4801 4833 4881
subst 4804 4775 4801 4882 4880
+ 4799 132
+ 4884 2337
+ 4808 283
+ 4886 4809
= 4887 1
+ 4886 1
= 4889 4824
* 17 956
+ 4891 5
+ 4892 1
+ 4891 8
= 4893 4894
all 4895
spec 23 4799 1006
spec 4896 132 4897
spec 4890 2337 4898
subst 4888 4814 4801 4822 4899
+ 4884 1851
+ 4886 1371
= 4902 4889
refl 4901
law 4904
subst 4903 1851 2337 4848 4905
= 4797 4852
= 1900 1
+ 132 4799
spec 2194 4799 2195
= 1900 1158
refl 3041
law 4912
subst 4911 1730 4799 4854 4913
subst 4908 4909 4884 4910 4914
refl 4796
law 4916
subst 4907 3041 4884 4915 4917
subst 4798 4901 4885 4906 4918
subst 4798 4885 4801 4900 4919
subst 4798 4801 4775 4883 4920
= 4794 4852
refl 4792
law 4923
subst 4922 2796 3041 1006 4924
subst 4795 4796 4775 4921 4925
* 5 862
+ 2337 283
+ 4927 4928
= 1 4794
+ 4927 283
+ 4931 2337
* 17 912
+ 4933 676
+ 4934 4809
= 4935 1
+ 283 2337
+ 4927 4937
+ 676 4809
+ 4933 4939
+ 4933 1
= 4940 4941
+ 1 676
= 3726 4943
spec 15 283 1006
spec 4944 2337 4945
refl 4938
law 4947
subst 4942 4937 4928 4946 4948
+ 4934 1
+ 4933 3726
= 4950 4951
* 117 956
+ 4953 5
+ 4954 1
+ 4953 8
= 4955 4956
all 4957
spec 23 4927 1006
spec 4958 283 4959
spec 4952 2337 4960
subst 4936 4938 4929 4949 4961
+ 4931 1851
+ 4934 1371
= 4964 4950
refl 4963
law 4966
subst 4965 1851 2337 4848 4967
= 4793 1
+ 283 4927
spec 4944 4927 4945
= 4793 3726
spec 4846 5 4847
refl 2796
law 4974
subst 4972 1728 4927 4973 4975
subst 4969 4970 4931 4971 4976
subst 4922 2796 4931 4977 4924
subst 4795 4963 4932 4968 4978
subst 4795 4932 4929 4962 4979
subst 4930 4792 4929 4980 4924
+ 4928 4927
+ 4809 676
+ 4983 4933
= 4984 1
+ 2337 4931
+ 4809 4941
+ 4809 1
+ 4933 4988
= 4987 4989
* 132 956
+ 4991 8
+ 4991 1
+ 5 4993
= 4992 4994
all 4995
spec 34 2337 1006
spec 4996 4927 4997
spec 4990 283 4998
+ 2337 4970
+ 676 4933
+ 4809 5001
= 5002 4988
refl 5000
law 5004
subst 5003 4970 4931 4971 5005
+ 4983 1
+ 4809 3726
= 5007 5008
+ 4991 5
+ 5010 1
= 5011 4992
all 5012
spec 23 2337 1006
spec 5013 283 5014
spec 5009 4927 5015
subst 4985 5000 4986 5006 5016
subst 4985 4986 4929 4999 5017
+ 4928 1728
+ 4983 4784
= 5020 5007
refl 5019
law 5022
subst 5021 1728 4927 4973 5023
+ 1 4784
= 4790 5025
= 4789 1
= 4789 3726
refl 4787
law 5029
subst 5028 1851 2337 4848 5030
subst 5027 4937 4928 4946 5031
refl 4788
law 5033
subst 5026 4787 4928 5032 5034
subst 4791 5019 4982 5024 5035
subst 4791 4982 4929 5018 5036
subst 4791 4929 4792 4981 5037
subst 4791 4792 4775 4926 5038
= 4785 5025
refl 4781
law 5041
subst 5040 4780 4787 1006 5042
subst 4786 4788 4775 5039 5043
+ 2389 676
+ 4927 5045
= 1 4785
+ 5045 4927
* 132 912
+ 5049 862
+ 5050 4933
= 5051 1
+ 4927 676
+ 2389 5053
+ 5049 4941
+ 5049 1
+ 4933 5056
= 5055 5057
* 283 956
+ 5059 8
+ 5059 1
+ 5 5061
= 5060 5062
all 5063
spec 34 2389 1006
spec 5064 4927 5065
spec 5058 676 5066
+ 676 4927
+ 2389 5068
+ 862 4933
+ 5049 5070
= 5071 5056
+ 862 1
+ 1 862
= 5073 5074
spec 15 676 1006
spec 5075 4927 5076
refl 5069
law 5078
subst 5072 5068 5053 5077 5079
+ 5050 1
+ 5049 5073
= 5081 5082
+ 5059 5
+ 5084 1
= 5085 5060
all 5086
spec 23 2389 1006
spec 5087 676 5088
spec 5083 4927 5089
subst 5052 5069 5054 5080 5090
subst 5052 5054 5046 5067 5091
+ 5045 1728
+ 5050 4784
= 5094 5081
refl 5093
law 5096
subst 5095 1728 4927 4973 5097
= 4783 1
+ 676 2389
spec 5075 2389 5076
= 4783 5073
spec 4846 117 4847
refl 4780
law 5104
subst 5102 4779 2389 5103 5105
subst 5099 5100 5045 5101 5106
subst 5040 4780 5045 5107 5042
subst 4786 5093 5048 5098 5108
subst 4786 5048 5046 5092 5109
subst 5047 4781 5046 5110 5042
+ 4927 2389
+ 676 5112
+ 4933 5049
+ 862 5114
= 5115 1
+ 4927 5100
+ 862 5049
+ 4933 5118
= 5119 4941
refl 5117
law 5121
subst 5120 5100 5045 5101 5122
+ 862 4941
+ 4933 5073
= 5124 5125
+ 912 8
+ 912 1
+ 5 5128
= 5127 5129
all 5130
spec 34 676 1006
spec 5131 4927 5132
spec 5126 2389 5133
subst 5116 5117 5046 5123 5134
= 4766 5073
= 4765 1
* 862 376
* 912 282
= 5139 1
+ 1728 4779
+ 4784 4782
= 5142 1
+ 4927 4779
+ 4933 4782
= 5145 4941
refl 5144
law 5147
subst 5146 4779 2389 5103 5148
+ 1 4782
= 5142 5150
refl 5141
law 5152
subst 5151 1728 4927 4973 5153
subst 5143 5144 5112 5149 5154
* 912 25
+ 4784 1760
= 5156 5157
spec 4865 5 4866
spec 5158 117 5159
subst 5140 5141 5112 5155 5160
= 4765 1760
spec 2121 5 2122
refl 4772
law 5164
subst 5162 140 376 5163 5165
subst 5137 5138 5112 5161 5166
refl 4773
law 5168
subst 5136 4772 5112 5167 5169
subst 4778 5113 5046 5135 5170
subst 4778 5046 4781 5111 5171
subst 4778 4781 4775 5044 5172
mp 4776 4777 5173
intro 5174
mp 4770 4771 5175
intro 5176
mp 4764 1006 5177
intro 5178
gen 5179
mp 4744 1006 5180
intro 5181
dne 5182
mp 4755 1006 5183
intro 5184
gen 5185
mp 4747 1006 5186
intro 5187
dne 5188
mp 3048 1006 5189
intro 5190
gen 5191
mp 300 1006 5192
intro 5193
dne 5194
mp 3040 1006 5195
intro 5196
gen 5197
mp 303 1006 5198
intro 5199
dne 5200
intro 5201
intro 5202
gen 5203
gen 5204
gen 5205
gen 5206
mp 421 4741 5207
intro 5208
= 8 117
imp 5210 89
all 5211
imp 5212 89
imp 5213 548
imp 126 5214
spec 219 5 1006
spec 5215 1 5216
+ 5 132
= 527 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 126
imp 415 5223
+ 5 283
= 174 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 113
imp 746 5230
all 5231
spec 384 17 1006
spec 5232 5 5233
spec 5224 1 5234
mp 320 5235 1006
= 118 376
imp 5237 89
all 5238
imp 5239 89
= 527 132
imp 5241 89
all 5242
imp 5243 89
= 133 5
imp 5245 89
all 5246
imp 5247 89
imp 5248 2474
imp 5244 5249
spec 2553 17 2554
spec 5250 42 5251
mp 389 5252 1006
spec 5238 1 1006
mp 2506 5254 4874
intro 5255
mp 5240 5253 5256
mp 380 5236 5257
mp 113 5217 5258
= 7 286
imp 5260 89
all 5261
imp 5262 89
= 174 5218
imp 5264 89
all 5265
imp 5266 89
imp 5267 113
imp 408 5268
spec 5232 1 5233
spec 5269 5 5270
+ 17 284
+ 132 287
= 5272 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 415 5280
= 2820 3033
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 746 5288
all 5289
spec 332 17 1006
spec 5290 5 5291
spec 5281 1 5292
mp 320 5293 1006
mp 329 5271 5294
= 118 286
imp 5296 89
all 5297
imp 5298 89
imp 5248 191
imp 3461 5300
+ 5 17
= 527 17
imp 5303 89
all 5304
imp 5305 89
imp 113 2474
imp 5306 5307
all 5308
spec 130 198 1006
spec 5309 17 5310
spec 5301 5302 5311
mp 393 5312 1006
= 18 5302
spec 5297 5 1006
spec 4872 5 4873
mp 5314 5315 5316
intro 5317
mp 5299 5313 5318
mp 5263 5295 5319
mp 209 5259 5320
intro 5321
intro 5322
intro 5323
gen 5324
gen 5325
gen 5326
mp 399 5209 5327
intro 5328
= 174 17
imp 5330 89
all 5331
imp 5332 89
spec 186 5 1006
+ 376 1
= 5335 17
imp 5336 89
all 5337
imp 5338 89
= 527 282
imp 5340 89
all 5341
imp 5342 89
+ 282 1
= 5344 5
imp 5345 89
all 5346
imp 5347 89
imp 5348 2474
imp 5343 5349
spec 2553 42 2554
spec 5350 5 5351
mp 380 5352 1006
imp 191 5348
imp 408 5354
+ 17 283
+ 5356 1
= 5357 5
imp 5358 89
all 5359
imp 5360 89
imp 191 5361
imp 746 5362
all 5363
spec 367 17 1006
spec 5364 1 5365
spec 5355 5 5366
mp 329 5367 5294
imp 126 89
imp 5369 393
spec 374 5 1006
spec 5370 1 5371
mp 205 5372 1006
mp 372 5368 5373
mp 5339 5353 5374
mp 5333 5334 5375
intro 5376
dne 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
mp 385 5329 5383
intro 5384
imp 1595 89
spec 215 1 1006
spec 214 5 5387
imp 5369 5213
spec 211 5 1006
spec 5389 1 5390
mp 205 5391 1006
mp 209 5388 5392
imp 548 126
spec 115 5 1006
spec 5394 1 5395
subst 1595 1 5 1006 1698
mp 109 5396 5397
mp 113 1006 5398
intro 5399
mp 5386 5393 5400
intro 5401
gen 5402
gen 5403
mp 375 5385 5404
intro 5405
= 25 173
imp 5407 89
all 5408
imp 5409 89
= 118 429
imp 5411 89
all 5412
imp 5413 89
imp 2474 126
imp 5414 5415
imp 113 5248
imp 2451 5417
all 5418
spec 130 5 1006
spec 5419 6 5420
spec 5416 1 5421
spec 107 5 1006
mp 5410 5422 5423
mp 191 5424 1006
+ 117 132
+ 5426 1
= 5427 17
imp 5428 89
all 5429
imp 5430 89
= 164 17
imp 5432 89
all 5433
imp 5434 89
= 5427 140
imp 5436 89
all 5437
imp 5438 89
+ 132 283
+ 5440 1
= 5441 138
imp 5442 89
all 5443
imp 5444 89
= 139 5
imp 5446 89
all 5447
imp 5448 89
= 5441 5
imp 5450 89
all 5451
imp 5452 89
imp 5449 5453
imp 5445 5454
+ 283 676
+ 5456 1
= 5457 17
imp 5458 89
all 5459
imp 5460 89
= 5457 5
imp 5462 89
all 5463
imp 5464 89
imp 113 5465
imp 5461 5466
all 5467
spec 130 286 1006
spec 5468 25 5469
spec 5455 5 5470
= 118 117
imp 5472 89
all 5473
imp 5474 89
= 133 132
imp 5476 89
all 5477
imp 5478 89
= 1158 5
imp 5480 89
all 5481
imp 5482 89
= 5441 2442
imp 5484 89
all 5485
imp 5486 89
imp 5483 5487
imp 5479 5488
= 1158 283
imp 5490 89
all 5491
imp 5492 89
+ 283 17
+ 5494 1
+ 283 5
= 5495 5496
imp 5497 89
all 5498
imp 5499 89
imp 113 5500
imp 5493 5501
all 5502
= 3726 117
imp 5504 89
all 5505
imp 5506 89
+ 676 17
+ 5508 1
= 5509 140
imp 5510 89
all 5511
imp 5512 89
imp 113 5513
imp 5507 5514
all 5515
all 5516
spec 149 17 1006
spec 5517 17 5518
spec 5503 117 5519
spec 5489 1 5520
spec 97 17 1006
mp 5475 5521 5522
= 312 5
imp 5524 89
all 5525
imp 5526 89
= 287 5
imp 5528 89
all 5529
imp 5530 89
imp 197 5483
imp 5531 5532
spec 239 117 1006
spec 5533 1 5534
+ 138 287
= 296 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 5527
imp 5527 5543
imp 5545 89
imp 5544 5546
+ 5494 679
= 678 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 5531
imp 5531 5555
imp 5557 89
imp 5556 5558
imp 5559 89
+ 342 1730
= 2828 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
= 679 5
imp 5569 89
all 5570
imp 5571 89
imp 5568 5572
imp 5572 5568
imp 5574 89
imp 5573 5575
imp 5576 89
all 5577
spec 357 117 1006
spec 5578 17 5579
spec 5560 1 5580
mp 5544 1006 1006
intro 5582
intro 5583
mp 5547 5581 5584
intro 5585
dne 5586
= 1 140
refl 25
law 5589
subst 5588 25 5 1006 5590
subst 2695 5 25 5591 1006
mp 5543 5587 5592
mp 5527 5535 5593
mp 197 5594 1006
mp 5248 5523 5595
mp 5439 5471 5596
= 140 1
imp 5598 5449
spec 115 25 1006
spec 5599 5 5600
mp 110 5601 1006
mp 5435 5597 5602
intro 5603
imp 2550 3519
spec 194 17 1006
spec 5605 5 5606
mp 5306 5607 1006
= 3094 1
= 3094 118
refl 2512
law 5611
subst 5610 0 1 4374 5612
subst 5609 25 5 1006 5613
= 1 3094
subst 5615 2512 17 3085 5612
subst 873 2512 5 5614 5616
mp 37 5608 5617
intro 5618
mp 197 5604 5619
mp 5431 1006 5620
intro 5621
gen 5622
mp 112 5425 5623
intro 5624
dne 5625
intro 5626
intro 5627
gen 5628
gen 5629
gen 5630
mp 368 5406 5631
intro 5632
+ 0 312
= 321 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
+ 0 287
= 5272 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 5527
spec 280 17 1006
spec 5650 1 5651
+ 342 310
+ 3094 312
= 5653 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
+ 286 284
+ 2512 287
= 5662 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 400 5642
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5670 5677
+ 282 677
+ 286 679
= 5679 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
= 1988 3033
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5687 5694
all 5695
+ 282 1728
+ 286 1730
= 5697 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 1889
all 5706
all 5707
spec 308 17 1006
spec 5708 1 5709
spec 5696 0 5710
spec 5678 5 5711
+ 132 117
+ 5713 284
= 5714 401
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
= 1 2512
refl 2510
law 5723
subst 5722 2510 5 2516 5724
refl 8
law 5726
spec 5281 8 5292
mp 350 5728 1006
subst 5280 8 8 5727 5729
subst 5721 5 2510 5725 5730
mp 5661 5712 5731
mp 5641 5652 5732
intro 5733
mp 351 1006 5734
= 5653 322
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
+ 5713 287
= 5272 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5721 5750
spec 5290 8 5291
spec 5751 5 5752
+ 132 0
+ 5754 287
= 5272 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5677 5670
imp 5694 5687
all 5764
imp 1889 5705
all 5766
all 5767
spec 337 17 1006
spec 5768 1 5769
spec 5765 0 5770
spec 5763 5 5771
imp 5527 5649
spec 340 17 1006
spec 5773 1 5774
mp 259 5775 1006
mp 5641 5772 5776
subst 5762 8 8 5727 5777
subst 5721 2510 5 2516 5778
mp 5742 5753 5779
intro 5780
mp 352 5735 5781
intro 5782
gen 5783
gen 5784
gen 5785
mp 358 5633 5786
intro 5787
= 311 5634
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
+ 17 3213
= 5796 271
imp 5797 89
all 5798
imp 5799 89
spec 5793 0 1006
+ 0 70
= 3146 5802
spec 5798 1 1006
= 5796 1
= 153 1
+ 0 153
= 1 5807
= 5807 1
+ 0 1254
spec 3 1254 1006
= 5807 2
refl 5802
law 5813
subst 5812 70 1254 2055 5814
subst 5809 5810 1254 5811 5815
subst 5808 5802 1254 5816 5814
subst 5806 1254 5802 5817 2055
= 1 153
refl 70
law 5820
subst 5819 70 5 1006 5821
subst 548 70 5802 5818 5822
= 5796 25
refl 3146
law 5825
subst 5824 3145 0 3219 5826
subst 5805 2510 5 2516 5827
subst 5805 5 5802 5823 5828
mp 5803 5804 5829
intro 5830
mp 5800 5801 5831
intro 5832
mp 5795 1006 5833
intro 5834
gen 5835
mp 235 1006 5836
intro 5837
dne 5838
intro 5839
gen 5840
gen 5841
mp 341 5788 5842
intro 5843
+ 117 283
+ 5845 677
+ 5426 679
= 5846 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
+ 132 676
+ 5855 1728
+ 5440 1730
= 5856 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
+ 5845 1832
= 5865 5847
imp 5866 89
all 5867
imp 5868 89
spec 5862 5 1006
spec 5867 1 1006
= 5865 1
+ 17 296
+ 117 1984
= 5874 1
+ 17 297
+ 117 1988
= 5877 1
+ 2020 286
+ 5426 677
= 1 5880
= 5880 1
+ 286 2020
+ 5426 2022
= 5884 1
+ 17 2065
+ 117 2105
+ 2022 118
= 5887 5888
+ 132 8
+ 5 133
= 5890 5891
all 5892
spec 34 17 1006
spec 5893 2020 5894
spec 5889 117 5895
+ 17 2119
+ 132 2022
+ 117 5898
= 5899 118
refl 5897
law 5901
subst 5900 2119 2065 2123 5902
+ 117 133
= 5427 5904
= 2443 5890
all 5906
spec 23 17 1006
spec 5907 117 5908
spec 5905 2020 5909
subst 5885 5897 5886 5903 5910
subst 5885 5886 5879 5896 5911
= 5880 5427
refl 288
law 5914
subst 5913 287 2020 2033 5915
subst 5882 5883 5879 5912 5916
subst 5881 288 5879 5917 5915
= 5877 118
refl 5876
law 5920
subst 5919 297 2065 2128 5921
subst 5878 5886 5879 5896 5922
subst 5878 5879 288 5918 5923
= 5874 118
refl 5873
law 5926
subst 5925 296 297 1006 5927
subst 5875 5876 288 5924 5928
+ 2142 282
= 1 5874
+ 17 2143
+ 117 2184
+ 2145 118
= 5933 5934
spec 5893 2142 5894
spec 5935 132 5936
subst 5925 296 2143 2202 5927
subst 5875 5932 5930 5937 5938
subst 5931 5873 5930 5939 5927
+ 282 2142
+ 5845 2145
= 5942 1
+ 17 2192
+ 283 2145
+ 117 5945
= 5946 118
refl 5944
law 5948
subst 5947 2192 2143 2196 5949
+ 5845 1
+ 117 1158
= 5951 5952
spec 5907 132 5908
spec 5953 2142 5954
subst 5943 5944 5932 5950 5955
subst 5943 5932 5930 5937 5956
= 5865 5951
refl 285
law 5959
subst 5958 284 2142 2198 5960
subst 5872 5941 5930 5957 5961
subst 5872 5930 5873 5940 5962
subst 5872 5873 288 5929 5963
mp 289 5871 5964
intro 5965
mp 5869 5870 5966
intro 5967
mp 5864 1006 5968
intro 5969
gen 5970
mp 300 1006 5971
intro 5972
dne 5973
mp 5854 1006 5974
intro 5975
gen 5976
mp 303 1006 5977
intro 5978
dne 5979
intro 5980
gen 5981
gen 5982
gen 5983
gen 5984
mp 338 5844 5985
intro 5986
= 400 5273
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
= 1988 2696
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
spec 5999 1 1006
= 313 311
spec 5989 5 1006
+ 132 1163
= 1 6005
refl 311
law 6007
subst 6006 311 313 1006 6008
mp 6003 6004 6009
intro 6010
mp 5991 6002 6011
intro 6012
mp 6001 1006 6013
intro 6014
gen 6015
mp 316 1006 6016
intro 6017
dne 6018
mp 5994 1006 6019
intro 6020
gen 6021
mp 319 1006 6022
intro 6023
dne 6024
intro 6025
gen 6026
gen 6027
gen 6028
mp 333 5987 6029
intro 6030
= 1984 680
imp 6032 89
all 6033
imp 6034 89
spec 1829 5 1006
spec 6033 1 1006
= 5873 5876
+ 1 1984
+ 1 1988
= 6039 6040
= 1984 1988
imp 6041 6042
+ 1 4780
= 6044 13
= 4780 5
imp 6045 6046
all 6047
spec 46 296 1006
spec 6048 297 6049
spec 6043 17 6050
= 1 5877
subst 6052 5876 5879 5923 5921
subst 5882 5879 5876 6053 5917
subst 5872 288 5876 6054 1006
= 1 5865
subst 6056 285 5930 5962 5960
subst 5875 5930 285 6057 5939
subst 5875 285 5876 6055 6058
mp 6038 6051 6059
mp 298 6037 6060
intro 6061
mp 6035 6036 6062
intro 6063
mp 1831 1006 6064
intro 6065
gen 6066
mp 291 1006 6067
intro 6068
dne 6069
mp 687 1006 6070
intro 6071
gen 6072
mp 294 1006 6073
intro 6074
dne 6075
intro 6076
gen 6077
gen 6078
gen 6079
gen 6080
mp 309 6031 6081
intro 6082
= 312 117
imp 6084 89
all 6085
imp 6086 89
+ 117 151
= 312 6088
imp 6089 89
all 6090
imp 6091 89
= 312 151
imp 6093 89
all 6094
imp 6095 89
= 287 2442
imp 6097 89
all 6098
imp 6099 89
= 287 132
imp 6101 89
all 6102
imp 6103 89
imp 6100 6104
imp 5531 6105
= 679 18
imp 6107 89
all 6108
imp 6109 89
= 679 17
imp 6111 89
all 6112
imp 6113 89
imp 6110 6114
imp 5572 6115
all 6116
spec 268 117 1006
spec 6117 17 6118
spec 6106 153 6119
= 153 153
spec 6094 5 1006
refl 153
law 6123
mp 6121 6122 6124
intro 6125
mp 6096 6120 6126
= 247 270
spec 6090 1 1006
= 310 1
= 1 6088
refl 270
law 6132
subst 6131 270 271 1006 6133
+ 0 310
= 1 6135
= 6135 1
+ 0 2031
spec 3 2031 1006
= 6135 2
spec 2301 1 2302
refl 271
law 6142
subst 6140 247 2031 6141 6143
subst 6137 6138 2031 6139 6144
subst 6136 271 2031 6145 6143
subst 6130 2031 271 6146 6141
subst 6130 271 270 6134 6147
mp 6128 6129 6148
intro 6149
mp 6092 6127 6150
mp 6087 1006 6151
intro 6152
gen 6153
mp 274 1006 6154
intro 6155
dne 6156
mp 251 1006 6157
intro 6158
gen 6159
mp 277 1006 6160
intro 6161
dne 6162
intro 6163
gen 6164
gen 6165
mp 281 6083 6166
intro 6167
= 247 5302
imp 6169 89
all 6170
imp 6171 89
= 312 17
imp 6173 89
all 6174
imp 6175 89
= 312 18
imp 6177 89
all 6178
imp 6179 89
imp 6180 5527
imp 6176 6181
= 287 17
imp 6183 89
all 6184
imp 6185 89
= 287 18
imp 6187 89
all 6188
imp 6189 89
imp 6190 5531
imp 6186 6191
all 6192
spec 263 17 1006
spec 6193 1 6194
spec 6182 5 6195
mp 259 6196 1006
spec 2506 1 2507
subst 5527 8 13 6198 1006
mp 6172 6197 6199
intro 6200
intro 6201
gen 6202
gen 6203
gen 6204
mp 269 6168 6205
intro 6206
= 312 342
imp 6208 89
all 6209
= 287 117
imp 6211 89
all 6212
imp 6213 89
+ 5713 1
= 6215 132
imp 6216 89
all 6217
imp 6218 89
spec 92 132 1006
subst 5572 0 17 2627 6220
intro 6221
= 118 0
imp 6223 89
all 6224
imp 6225 89
spec 245 17 1006
+ 0 132
= 5427 6228
imp 6229 89
all 6230
imp 6231 89
= 2443 1557
imp 6233 89
all 6234
imp 6235 89
= 133 0
imp 6237 89
all 6238
imp 6239 89
imp 6236 6240
+ 5496 1
= 6242 18
imp 6243 89
all 6244
imp 6245 89
= 1158 17
imp 6247 89
all 6248
imp 6249 89
imp 6246 6250
all 6251
spec 171 17 1006
spec 6252 0 6253
spec 6241 117 6254
= 6215 6228
imp 6256 89
all 6257
imp 6258 89
= 5427 5713
imp 6260 89
all 6261
imp 6262 89
+ 283 132
= 5441 6264
imp 6265 89
all 6266
imp 6267 89
+ 6264 1
= 6269 5
imp 6270 89
all 6271
imp 6272 89
imp 6273 5453
imp 6268 6274
+ 0 117
spec 5468 342 5469
spec 6275 6276 6277
= 286 342
= 5426 1
imp 6280 5453
spec 115 286 1006
spec 6281 342 6282
= 1 5713
spec 2121 17 2122
refl 342
law 6286
subst 6284 342 286 6285 6287
mp 6279 6283 6288
mp 6263 6278 6289
= 133 6228
imp 6291 89
all 6292
imp 6293 89
= 6269 283
imp 6295 89
all 6296
imp 6297 89
imp 5483 6273
imp 6298 6299
+ 676 283
+ 6301 1
= 6302 17
imp 6303 89
all 6304
imp 6305 89
= 6302 5
imp 6307 89
all 6308
imp 6309 89
imp 113 6310
imp 6306 6311
all 6312
spec 130 342 1006
spec 6313 117 6314
spec 6300 6276 6315
mp 6219 6316 1006
= 117 6276
imp 2955 5483
spec 115 117 1006
spec 6319 6276 6320
= 1 6228
spec 3 117 1006
refl 6276
law 6324
subst 6322 6276 117 6323 6325
mp 6318 6321 6326
mp 6294 6317 6327
mp 6259 6290 6328
mp 6232 6255 6329
mp 6226 6227 6330
mp 462 6222 6331
intro 6332
= 3494 132
imp 6334 89
all 6335
imp 6336 89
= 6215 284
imp 6338 89
all 6339
imp 6340 89
= 6269 1832
imp 6342 89
all 6343
imp 6344 89
+ 1832 1
= 6346 5
imp 6347 89
all 6348
imp 6349 89
imp 6350 6273
imp 6345 6351
spec 6313 312 6314
spec 6352 117 6353
= 342 312
= 5713 1
imp 6356 6273
spec 115 342 1006
spec 6357 312 6358
= 1 284
refl 312
law 6361
subst 6360 312 342 1006 6362
mp 6355 6359 6363
mp 6341 6354 6364
= 1164 132
imp 6366 89
all 6367
imp 6368 89
= 3494 1163
imp 6370 89
all 6371
imp 6372 89
= 6346 2010
imp 6374 89
all 6375
imp 6376 89
+ 2010 1
= 6378 5
imp 6379 89
all 6380
imp 6381 89
imp 6382 6350
imp 6377 6383
+ 4779 1
= 6385 17
imp 6386 89
all 6387
imp 6388 89
= 6385 5
imp 6390 89
all 6391
imp 6392 89
imp 113 6393
imp 6389 6394
all 6395
spec 130 312 1006
spec 6396 310 6397
spec 6384 117 6398
= 3726 676
imp 6400 89
all 6401
imp 6402 89
= 6346 677
imp 6404 89
all 6405
imp 6406 89
imp 113 6407
imp 6403 6408
= 5073 862
imp 6410 89
all 6411
imp 6412 89
+ 1851 1
= 6414 1728
imp 6415 89
all 6416
imp 6417 89
imp 113 6418
imp 6413 6419
all 6420
= 5128 117
imp 6422 89
all 6423
imp 6424 89
+ 4784 1
= 6426 153
imp 6427 89
all 6428
imp 6429 89
imp 113 6430
imp 6425 6431
all 6432
all 6433
spec 162 132 1006
spec 6434 132 6435
spec 6421 1 6436
spec 6409 5 6437
spec 97 132 1006
mp 5493 6438 6439
mp 209 6440 5392
mp 6373 6399 6441
= 310 117
= 1163 1
imp 6444 6382
spec 115 310 1006
spec 6445 117 6446
mp 6443 6447 1006
mp 6369 6442 6448
mp 6337 6365 6449
mp 6219 6333 6450
mp 6214 1006 6451
intro 6452
= 679 132
imp 6454 89
all 6455
imp 6456 89
spec 6455 1 1006
= 5273 5713
+ 1 677
= 6460 2120
= 677 132
imp 6461 6462
+ 1 1851
= 6464 13
= 1851 5
imp 6465 6466
all 6467
spec 46 287 1006
spec 6468 117 6469
spec 6463 132 6470
= 678 1
+ 1163 287
+ 2010 677
= 6474 1
* 283 25
* 676 140
= 6477 1
= 6477 679
refl 6476
law 6480
subst 6479 25 5 1006 6481
subst 6478 284 5713 1006 6482
= 1 6477
* 676 118
+ 2010 679
= 6485 6486
* 862 8
+ 1728 1730
= 6488 6489
all 6490
spec 74 283 1006
spec 6491 17 6492
spec 6487 1 6493
subst 6484 6476 6473 6494 6481
subst 6475 6476 5713 6483 6495
= 678 6460
= 1 2010
refl 1163
law 6499
subst 6498 1163 132 1006 6500
refl 5273
law 6502
subst 6497 132 1163 6501 6503
subst 6472 6473 5713 6496 6504
mp 6459 6471 6505
mp 6211 6458 6506
intro 6507
mp 6457 1006 6508
intro 6509
gen 6510
mp 112 1006 6511
intro 6512
dne 6513
mp 6214 1006 6514
intro 6515
mp 205 6453 6516
intro 6517
dne 6518
mp 6214 1006 6519
intro 6520
gen 6521
mp 6210 1006 6522
intro 6523
dne 6524
mp 6176 1006 6525
intro 6526
gen 6527
mp 250 1006 6528
intro 6529
dne 6530
intro 6531
intro 6532
gen 6533
gen 6534
gen 6535
mp 264 6207 6536
intro 6537
spec 219 1 1006
spec 218 0 6539
mp 244 6540 1006
mp 102 6541 2614
intro 6542
gen 6543
mp 246 6538 6544
intro 6545
= 3168 17
imp 6547 89
all 6548
imp 6549 89
= 118 153
imp 6551 89
all 6552
imp 6553 89
= 133 151
imp 6555 89
all 6556
imp 6557 89
= 152 5
imp 6559 89
all 6560
imp 6561 89
imp 6562 5248
imp 6558 6563
imp 113 5483
imp 6250 6565
all 6566
spec 130 17 1006
spec 6567 70 6568
spec 6564 5 6569
= 133 310
imp 6571 89
all 6572
imp 6573 89
imp 225 6574
spec 231 17 1006
spec 6575 1 6576
mp 225 6577 4313
mp 6554 6570 6578
imp 5806 6562
spec 115 70 1006
spec 6580 5 6581
mp 233 6582 1006
mp 6550 6579 6583
intro 6584
= 153 247
subst 6586 1 0 1006 5821
subst 5806 3145 0 3219 6587
subst 548 70 0 6588 5822
mp 463 1006 6589
intro 6590
mp 197 6585 6591
mp 122 1006 6592
intro 6593
gen 6594
mp 235 1006 6595
intro 6596
dne 6597
intro 6598
intro 6599
gen 6600
gen 6601
mp 240 6546 6602
intro 6603
* 17 51
+ 6605 1
= 6606 69
imp 6607 89
all 6608
imp 6609 89
= 25 6605
imp 6611 89
all 6612
imp 6613 89
* 117 51
= 118 6615
imp 6616 89
all 6617
imp 6618 89
+ 6615 1
= 6620 5
imp 6621 89
all 6622
imp 6623 89
imp 6624 126
imp 6619 6625
* 5 51
spec 5419 6627 5420
spec 6626 59 6628
= 5 6627
spec 5394 6627 5395
= 1 6605
spec 53 5 1006
refl 6627
law 6634
subst 6632 6627 5 6633 6635
mp 6630 6631 6636
mp 6614 6629 6637
= 25 17
imp 6639 89
all 6640
imp 6641 89
= 6620 153
imp 6643 89
all 6644
imp 6645 89
imp 225 6646
imp 5475 6647
= 152 310
imp 6649 89
all 6650
imp 6651 89
imp 113 6652
imp 5479 6653
all 6654
spec 1172 5 1173
spec 6655 51 6656
spec 6648 1 6657
spec 97 5 1006
mp 6642 6658 6659
mp 225 6660 1006
mp 6610 6638 6661
intro 6662
gen 6663
gen 6664
mp 232 6604 6665
intro 6666
spec 2553 1 2554
spec 5308 5 6668
imp 549 2474
imp 126 6670
spec 215 5 1006
spec 6671 1 6672
mp 113 6673 1006
mp 192 6674 1006
mp 191 6669 6675
mp 209 6676 1006
mp 5333 5334 6677
intro 6678
dne 6679
intro 6680
intro 6681
gen 6682
gen 6683
mp 220 6667 6684
intro 6685
mp 197 4736 1006
= 506 117
imp 6688 89
all 6689
imp 6690 89
spec 6689 1 1006
+ 505 5
= 6693 1
= 1 138
refl 140
law 6696
subst 6695 140 17 1006 6697
subst 560 17 140 6698 2626
= 6693 133
+ 51 4871
+ 117 198
+ 132 6
= 1 6703
= 6703 1
+ 117 221
+ 132 2503
= 6707 1
+ 51 118
+ 51 2442
= 6710 221
spec 2121 1 2122
refl 6709
law 6713
subst 6711 118 4871 6712 6714
+ 132 221
+ 51 133
= 6716 6717
+ 283 8
+ 5 1158
= 6719 6720
all 6721
spec 34 117 1006
spec 6722 51 6723
spec 6718 1 6724
subst 6708 6709 6701 6715 6725
= 6703 133
refl 6702
law 6728
subst 6727 198 221 2582 6729
subst 6705 6706 6701 6726 6730
subst 6704 6702 6701 6731 6729
+ 51 117
+ 6733 1
+ 51 132
+ 6735 5
= 6736 1
+ 6735 1
= 6738 6717
+ 2503 1
+ 51 8
= 6740 6741
all 6742
spec 23 51 1006
spec 6743 117 6744
spec 6739 1 6745
subst 6737 6709 6701 6715 6746
= 6693 13
= 505 1
spec 2121 51 2122
= 1 2482
= 2482 1
s 3094
s 5754
= 6754 198
refl 6753
law 6756
subst 6755 3094 117 3096 6757
addS 117 0
law 6759
subst 6752 6753 429 6758 6760
refl 2465
law 6762
subst 6751 2465 429 6761 6763
subst 6749 2465 6733 6750 6764
refl 527
law 6766
subst 6748 429 6733 6765 6767
subst 6694 6734 6701 6747 6768
subst 6694 6701 6702 6732 6769
subst 6700 198 5 4414 6770
subst 6694 140 17 6699 6771
mp 5303 6692 6772
intro 6773
mp 6691 1006 6774
intro 6775
gen 6776
mp 201 6687 6777
intro 6778
dne 6779
mp 5306 1006 6780
intro 6781
= 117 118
subst 6783 0 1 4374 5616
subst 873 25 5 1006 6784
mp 37 1006 6785
intro 6786
dne 6787
mp 5306 1006 6788
intro 6789
mp 197 6782 6790
intro 6791
dne 6792
mp 5306 1006 6793
intro 6794
gen 6795
mp 112 1006 6796
intro 6797
dne 6798
intro 6799
intro 6800
gen 6801
gen 6802
mp 216 6686 6803
intro 6804
imp 191 89
= 8 173
imp 6807 89
all 6808
imp 6809 89
imp 6806 6810
all 6811
imp 211 6812
all 6813
imp 102 89
imp 6815 244
all 6816
ind 211
mp 102 1006 2614
intro 6819
dne 6820
intro 6821
gen 6822
mp 6817 6818 6823
= 25 429
imp 6825 89
all 6826
imp 6827 89
= 8 505
imp 6829 89
all 6830
imp 6831 89
spec 179 17 1676
imp 5248 89
imp 6834 3748
spec 6835 1 1006
imp 5248 3709
spec 180 17 1006
spec 6837 1 6838
mp 126 6839 1006
subst 2550 198 5 4414 6840
mp 5306 1006 6841
intro 6842
mp 5369 6836 6843
mp 5213 6833 6844
subst 6832 198 5 4414 6845
mp 6828 1006 6846
intro 6847
gen 6848
mp 201 6687 6849
intro 6850
dne 6851
mp 6810 1006 6852
intro 6853
= 8 429
imp 6855 89
all 6856
imp 6857 89
spec 102 6 1006
subst 6858 0 1 4374 6859
mp 6810 1006 6860
intro 6861
mp 197 6854 6862
intro 6863
dne 6864
intro 6865
gen 6866
intro 6867
gen 6868
mp 6814 6824 6869
mp 212 6805 6870
intro 6871
= 198 0
imp 6873 89
= 6 198
imp 6875 89
all 6876
imp 6877 89
imp 6874 6878
imp 203 6879
all 6880
imp 4355 89
= 0 198
imp 6883 89
all 6884
imp 6885 89
imp 6882 6886
ind 203
mp 4355 1006 2926
intro 6889
dne 6890
intro 6891
mp 6887 6888 6892
= 198 198
spec 6876 1 1006
refl 198
law 6896
mp 6894 6895 6897
intro 6898
intro 6899
intro 6900
gen 6901
mp 6881 6893 6902
mp 204 6872 6903
intro 6904
mp 191 6669 1006
spec 115 1 1006
spec 114 5 6907
mp 1595 6908 3065
mp 209 6906 6909
mp 5333 5334 6910
intro 6911
intro 6912
gen 6913
gen 6914
mp 195 6905 6915
intro 6916
nz 1
law 6918
+ 5 198
= 6920 2510
+ 1 6
= 6922 2570
= 6 0
imp 6923 6924
+ 1 173
= 6926 13
= 173 5
imp 6927 6928
all 6929
spec 46 198 1006
spec 6930 0 6931
spec 6925 5 6932
+ 17 6
= 6934 1
+ 173 5
= 6936 1
subst 6937 5 2510 5725 1006
+ 51 13
= 1 6936
+ 51 17
+ 6941 5
= 6942 1
+ 51 18
= 6944 221
refl 6741
law 6946
subst 6945 8 13 6198 6947
+ 6941 1
+ 51 25
= 6949 6950
spec 6743 5 6744
spec 6951 1 6952
subst 6943 6741 6939 6948 6953
= 6936 13
refl 7
law 6956
subst 6955 6 2503 2526 6957
subst 6937 6740 6939 6954 6958
subst 6940 7 6939 6959 6957
+ 5 221
+ 17 2503
= 6962 1
+ 17 221
= 6964 6950
+ 117 8
+ 5 118
= 6966 6967
all 6968
spec 34 5 1006
spec 6969 51 6970
spec 6965 1 6971
subst 6963 6741 6939 6948 6972
= 6934 25
refl 6920
law 6975
subst 6974 198 221 2582 6976
subst 6935 6961 6939 6973 6977
subst 6935 6939 7 6960 6978
subst 6935 7 2510 6938 6979
mp 6921 6933 6980
mp 6873 6919 6981
mp 89 1006 6982
intro 6983
gen 6984
mp 184 1006 6985
intro 6986
dne 6987
intro 6988
gen 6989
mp 187 6917 6990
intro 6991
spec 2538 1 1006
+ 429 5
= 6994 198
subst 587 5 25 5591 1575
= 6994 1
+ 51 42
s 25
s 140
= 1 7000
= 7000 1
+ 42 51
+ 376 51
= 7004 1
+ 1 6941
= 6961 6741
spec 34 1 1006
spec 33 51 7008
spec 7007 17 7009
+ 1 2435
+ 5 2465
= 7012 8
spec 4872 51 4873
refl 7011
law 7015
subst 7013 2435 6941 7014 7016
= 5335 6967
spec 23 1 1006
spec 22 17 7019
spec 7018 51 7020
subst 7005 7011 7006 7017 7021
subst 7005 7006 6998 7010 7022
s 42
= 1 7004
+ 42 0
s 7026
+ 376 0
s 7028
= 7029 198
add0 42
law 7031
refl 7027
law 7033
subst 7030 7026 42 7032 7034
addS 42 0
law 7036
subst 7005 7027 7024 7035 7037
refl 7003
law 7039
subst 7025 7003 7024 7038 7040
= 7000 198
refl 6999
law 7043
subst 7042 25 42 4874 7044
subst 7002 7024 7003 7041 7045
subst 7002 7003 6998 7023 7046
subst 7001 6999 6998 7047 7044
+ 6733 5
= 7049 1
+ 51 140
= 7051 221
refl 6950
law 7053
subst 7052 25 42 4874 7054
= 6734 6709
spec 6743 17 6744
spec 7056 1 7057
subst 7050 6950 6998 7055 7058
= 6994 13
= 429 1
= 1 2465
= 2465 1
= 6753 198
refl 2513
law 7065
subst 7064 2512 17 3085 7066
addS 17 0
law 7068
subst 7063 2513 173 7067 7069
refl 2435
law 7071
subst 7062 2435 173 7070 7072
subst 7061 2435 6941 7014 7073
refl 174
law 7075
subst 7060 173 6941 7074 7076
subst 6997 6949 6998 7059 7077
subst 6997 6998 6999 7048 7078
subst 6995 25 5 6996 7079
mp 175 6993 7080
intro 7081
mp 2540 1006 7082
intro 7083
gen 7084
mp 112 1006 7085
intro 7086
dne 7087
intro 7088
gen 7089
gen 7090
mp 181 6992 7091
intro 7092
spec 135 1 1006
+ 118 5
= 7095 18
= 2443 118
= 2442 117
imp 7097 7098
= 5495 8
= 5494 5
imp 7100 7101
all 7102
spec 40 118 1006
spec 7103 17 7104
spec 7099 5 7105
+ 2442 17
= 7107 1
+ 1 376
+ 138 5
= 1 7110
= 7110 1
+ 282 5
= 7113 1
+ 5 4871
spec 6969 1 6970
spec 32 117 7116
+ 17 2442
= 7118 25
refl 6967
law 7120
subst 7119 118 4871 6712 7121
+ 17 133
= 5344 7123
= 164 6966
all 7125
spec 23 5 1006
spec 7126 117 7127
spec 7124 1 7128
subst 7114 6967 7115 7122 7129
subst 7114 7115 7109 7117 7130
= 7110 13
refl 164
law 7133
subst 7132 140 376 5163 7134
subst 7112 5335 7109 7131 7135
subst 7111 164 7109 7136 7134
+ 4871 5
+ 5218 17
= 7139 1
+ 1 140
+ 5 138
= 7142 8
refl 7141
law 7144
subst 7143 140 376 5163 7145
+ 5218 1
= 7147 5891
spec 22 117 7019
spec 7148 5 7149
subst 7140 7141 7109 7146 7150
= 7107 42
refl 7095
law 7153
subst 7152 118 4871 6712 7154
subst 7108 7138 7109 7151 7155
subst 7108 7109 164 7137 7156
subst 7108 164 18 1006 7157
mp 7096 7106 7158
mp 119 7094 7159
intro 7160
mp 137 1006 7161
intro 7162
gen 7163
mp 167 1006 7164
intro 7165
dne 7166
intro 7167
gen 7168
gen 7169
gen 7170
mp 172 7093 7171
intro 7172
+ 747 1
= 7174 151
imp 7175 89
all 7176
imp 7177 89
+ 1727 1
= 7179 747
imp 7180 89
all 7181
imp 7182 89
+ 2006 312
+ 747 7184
= 7185 151
spec 7181 7184 1006
+ 722 64
+ 1727 7188
= 7189 2031
= 1 5508
refl 5496
law 7192
subst 7191 5496 132 1006 7193
subst 2761 132 5496 7194 3870
* 5508 5
+ 722 7196
+ 1727 7197
* 5508 1
= 7198 7199
= 1 2442
refl 118
law 7202
subst 7201 118 17 1006 7203
subst 560 17 118 7204 2626
= 7198 1
+ 2006 1947
+ 2020 7207
+ 64 7208
* 5496 118
* 5508 2442
= 1 7211
= 7211 1
* 5225 4871
+ 17 676
* 7215 5218
= 7216 1
+ 64 2006
+ 2020 1947
+ 7218 7219
+ 2156 722
+ 2022 1958
+ 7221 7222
= 7223 1
+ 2006 7219
+ 64 7225
+ 722 7222
+ 2156 7227
+ 2156 1
= 7228 7229
+ 722 2105
+ 722 1
+ 2022 7232
= 7231 7233
+ 1947 8
+ 5 2207
= 7235 7236
all 7237
spec 34 2006 1006
spec 7238 2020 7239
spec 7234 1947 7240
refl 7226
law 7242
subst 7230 7225 7208 7241 7243
+ 7221 1
+ 2156 7232
= 7245 7246
+ 724 5
+ 7248 1
+ 724 8
= 7249 7250
all 7251
spec 23 64 1006
spec 7252 2006 7253
spec 7247 7219 7254
subst 7224 7226 7209 7244 7255
* 5 4871
* 283 4871
+ 7257 7258
* 17 5218
* 676 5218
+ 7260 7261
= 7262 1
+ 7218 7258
+ 7221 7261
= 7265 7245
= 7261 1
+ 287 747
+ 677 1727
= 7269 1
+ 2020 747
+ 2022 1727
= 7272 2105
spec 2014 117 2015
refl 7271
law 7275
subst 7273 747 1947 7274 7276
+ 1 1727
= 7269 7278
refl 7268
law 7280
subst 7279 287 2020 2033 7281
subst 7270 7271 7219 7277 7282
* 676 8
+ 677 679
= 7284 7285
spec 6491 1 6492
spec 7286 117 7287
subst 7267 7268 7219 7283 7288
refl 7264
law 7290
subst 7266 7258 7219 7289 7291
+ 1 7261
= 7262 7293
= 7260 1
+ 59 2006
+ 69 722
+ 1 722
= 7297 7298
refl 7296
law 7300
subst 7299 59 64 1257 7301
* 117 8
+ 153 247
= 7303 7304
all 7305
spec 74 5 1006
spec 7306 1 7307
spec 72 117 7308
subst 7295 7296 7218 7302 7309
refl 7259
law 7311
subst 7294 7257 7218 7310 7312
subst 7263 7264 7220 7292 7313
* 7215 1
+ 70 679
= 7315 7316
* 140 1
+ 247 59
= 7318 7319
all 7320
spec 80 5 1006
spec 7321 283 7322
spec 7317 4871 7323
subst 7217 7259 7220 7314 7324
subst 7217 7220 7209 7256 7325
* 5225 118
* 7215 2442
= 7328 7315
refl 7327
law 7330
subst 7329 118 4871 6712 7331
* 1 2442
= 7211 7333
spec 4944 5 4945
refl 7210
law 7336
subst 7334 5496 5225 7335 7337
subst 7213 7327 7214 7332 7338
subst 7213 7214 7209 7326 7339
subst 7212 7210 7209 7340 7337
+ 2020 2006
+ 64 7342
+ 1947 7343
+ 2022 722
+ 2156 7345
+ 1958 7346
= 7347 1
+ 1947 7342
+ 64 7349
+ 1958 7345
+ 2156 7351
= 7352 7229
= 7351 1
+ 1947 2006
+ 2020 7355
+ 1958 722
+ 2022 7357
= 7358 2105
+ 1958 1
+ 1 1958
= 7360 7361
spec 15 1947 1006
spec 7362 2006 7363
refl 7356
law 7365
subst 7359 7355 7207 7364 7366
+ 1958 2105
+ 2022 7360
= 7368 7369
* 283 862
+ 7371 8
+ 7371 1
+ 5 7373
= 7372 7374
all 7375
spec 34 1947 1006
spec 7376 2020 7377
spec 7370 2006 7378
subst 7354 7356 7208 7367 7379
refl 7350
law 7381
subst 7353 7349 7208 7380 7382
+ 1958 7229
+ 2156 7360
= 7384 7385
spec 7376 64 7377
spec 7386 7342 7387
subst 7348 7350 7209 7383 7388
* 5496 1
+ 2006 7390
+ 1947 7391
+ 1958 7197
= 7393 7360
= 7197 1
+ 64 2020
+ 2006 7396
+ 2156 2022
+ 722 7398
= 7399 1
+ 2006 2020
+ 64 7401
+ 722 2022
+ 2156 7403
= 7404 7229
= 7232 7298
spec 15 2006 1006
spec 7406 2020 7407
refl 7402
law 7409
subst 7405 7401 7342 7408 7410
+ 722 7229
= 7412 7246
spec 7238 64 7239
spec 7413 2020 7414
subst 7400 7402 7343 7411 7415
= 7197 7232
= 7196 1
* 5225 1
* 7215 5
= 7420 1
+ 59 287
+ 69 677
= 7423 1
+ 64 287
+ 2156 677
= 7426 7229
refl 7425
law 7428
subst 7427 287 2020 2033 7429
= 7423 6460
refl 7422
law 7432
subst 7431 59 64 1257 7433
subst 7424 7425 7396 7430 7434
spec 7317 1 7323
subst 7421 7422 7396 7435 7436
= 7196 64
refl 7390
law 7439
subst 7438 5496 5225 7335 7440
subst 7418 7419 7396 7437 7441
refl 7391
law 7443
subst 7417 7390 7396 7442 7444
subst 7395 7397 7343 7416 7445
refl 7392
law 7447
subst 7394 7391 7343 7446 7448
+ 1 7197
= 7198 7450
+ 747 7391
refl 7452
law 7453
subst 7451 747 1947 7274 7454
subst 7206 7392 7344 7449 7455
subst 7206 7344 7209 7389 7456
subst 7206 7209 7210 7341 7457
subst 7200 118 17 7205 7458
subst 7190 5496 132 7195 7459
mp 7186 7187 7460
intro 7461
mp 7183 1006 7462
intro 7463
gen 7464
mp 121 1006 7465
intro 7466
dne 7467
mp 7178 1006 7468
intro 7469
gen 7470
mp 136 1006 7471
intro 7472
dne 7473
intro 7474
intro 7475
gen 7476
gen 7477
gen 7478
gen 7479
mp 163 7173 7480
intro 7481
+ 283 117
+ 7483 1
= 7484 138
imp 7485 89
all 7486
imp 7487 89
+ 676 132
+ 7489 1
= 7490 7483
imp 7491 89
all 7492
imp 7493 89
+ 7483 8
= 7495 138
spec 7492 8 1006
+ 7489 18
= 7498 4871
= 7498 5509
= 7498 1
+ 5 5845
+ 1 7502
+ 5496 118
+ 5508 2442
= 1 7505
= 7505 1
+ 5225 4871
+ 7215 5218
= 7509 1
+ 1 5845
+ 5 7511
spec 32 5845 7116
+ 283 4871
+ 5 7514
+ 676 5218
+ 17 7516
= 7517 25
= 7516 1
+ 1 7483
+ 5 7489
= 7521 8
spec 4944 117 4945
refl 7520
law 7524
subst 7522 7483 5845 7523 7525
+ 862 8
+ 5 5073
= 7527 7528
all 7529
spec 34 283 1006
spec 7530 1 7531
spec 4828 117 7532
subst 7519 7520 7511 7526 7533
refl 7515
law 7535
subst 7518 7514 7511 7534 7536
+ 7215 1
+ 17 3726
= 7538 7539
spec 7126 283 7127
spec 7540 4871 7541
subst 7510 7515 7512 7537 7542
subst 7510 7512 7503 7513 7543
+ 5225 118
+ 7215 2442
= 7546 7538
refl 7545
law 7548
subst 7547 118 4871 6712 7549
+ 1 2442
= 7505 7551
refl 7504
law 7553
subst 7552 5496 5225 7335 7554
subst 7507 7545 7508 7550 7555
subst 7507 7508 7503 7544 7556
subst 7506 7504 7503 7557 7554
+ 5845 13
+ 5855 5302
= 7560 1
+ 1 5225
+ 117 7562
+ 5 7215
+ 132 7564
= 7565 1
+ 117 5225
+ 1 7567
+ 132 7215
+ 5 7569
= 7570 8
+ 132 25
= 7572 7123
spec 6722 5 6723
spec 7573 283 7574
refl 7568
law 7576
subst 7571 7567 7502 7575 7577
spec 6722 1 6723
spec 5892 5225 7579
subst 7566 7568 7503 7578 7580
+ 283 13
+ 117 7582
+ 676 5302
+ 132 7584
= 7585 133
= 7584 1
+ 1 5496
+ 5 5508
= 7589 8
refl 7588
law 7591
subst 7590 5496 5225 7335 7592
spec 4828 5 7532
subst 7587 7588 7562 7593 7594
refl 7583
law 7596
subst 7586 7582 7562 7595 7597
+ 5855 1
+ 132 3726
= 7599 7600
= 6242 6719
all 7602
spec 23 117 1006
spec 7603 283 7604
spec 7601 13 7605
subst 7561 7583 7563 7598 7606
subst 7561 7563 7503 7581 7607
+ 5845 8
+ 5855 18
= 7610 7599
refl 7609
law 7612
subst 7611 8 13 6198 7613
+ 1 18
= 7498 7615
refl 7495
law 7617
subst 7616 7483 5845 7523 7618
subst 7501 7609 7559 7614 7619
subst 7501 7559 7503 7608 7620
subst 7501 7503 7504 7558 7621
subst 7500 118 17 7205 7622
subst 7499 5496 132 7195 7623
mp 7496 7497 7624
intro 7625
mp 7494 1006 7626
intro 7627
gen 7628
mp 121 1006 7629
intro 7630
dne 7631
mp 7488 1006 7632
intro 7633
gen 7634
mp 136 1006 7635
intro 7636
dne 7637
intro 7638
intro 7639
gen 7640
gen 7641
gen 7642
gen 7643
mp 150 7482 7644
intro 7645
= 5890 17
spec 1160 8 1006
+ 283 18
= 7649 1
= 7649 13
= 1 5494
refl 2442
law 7653
subst 7652 2442 117 1006 7654
refl 117
law 7656
subst 1530 117 2442 7655 7657
+ 1 5218
+ 5494 5
= 1 7660
= 7660 1
+ 5356 5
= 7663 1
+ 5 2120
spec 32 132 7116
+ 17 5496
= 7667 25
spec 2194 1 2195
refl 5891
law 7670
subst 7668 133 2120 7669 7671
+ 17 1158
= 5357 7673
spec 7126 132 7127
spec 7674 1 7675
subst 7664 5891 7665 7672 7676
subst 7664 7665 7659 7666 7677
= 7660 13
spec 2194 5 2195
refl 2443
law 7681
subst 7679 2442 5218 7680 7682
subst 7662 7147 7659 7678 7683
subst 7661 2443 7659 7684 7682
+ 132 13
+ 283 5302
= 7687 1
+ 5 5494
= 7689 8
refl 7551
law 7691
subst 7690 2442 5218 7680 7692
spec 4829 1 4830
spec 6721 5 7694
subst 7688 7551 7659 7693 7695
= 7649 1158
refl 5890
law 7698
subst 7697 8 13 6198 7699
subst 7650 7686 7659 7696 7700
subst 7650 7659 2443 7685 7701
subst 7651 2442 117 7658 7702
subst 7650 118 17 7205 7703
mp 7647 7648 7704
intro 7705
mp 1162 1006 7706
intro 7707
gen 7708
mp 121 1006 7709
intro 7710
dne 7711
mp 2451 1006 7712
intro 7713
gen 7714
mp 121 1006 7715
intro 7716
dne 7717
intro 7718
intro 7719
gen 7720
gen 7721
gen 7722
mp 131 7646 7723
intro 7724
= 2510 1
spec 111 0 1006
= 2512 1
subst 7728 5 1 1006 2516
mp 7726 7727 7729
intro 7730
intro 7731
gen 7732
gen 7733
mp 116 7725 7734
intro 7735
= 2481 198
spec 105 51 1006
= 1 6
subst 7739 198 221 2582 6897
subst 2569 221 198 7740 2565
mp 7737 7738 7741
intro 7742
gen 7743
mp 108 7736 7744
intro 7745
spec 100 1 1006
mp 3 7747 1681
intro 7748
gen 7749
mp 103 7746 7750
intro 7751
= 2570 1
spec 95 0 1006
mp 7753 7754 2574
intro 7755
gen 7756
mp 98 7752 7757
intro 7758
= 1274 0
spec 90 0 1006
mul0 1
law 7762
mp 7760 7761 7763
intro 7764
gen 7765
mp 93 7759 7766
intro 7767
* 69 198
* 5 198
* 17 7770
= 7769 7771
imp 84 7772
all 7773
* 59 0
* 5 1274
= 7775 7776
ind 84
* 69 0
= 7779 1
= 3145 70
= 1 3153
refl 1274
law 7783
subst 7782 1274 0 7763 7784
refl 3153
law 7786
subst 7781 0 1274 7785 7787
= 1 3145
mul0 5
law 7790
subst 7789 3153 0 7791 7787
subst 2594 3153 7776 7788 7792
mul0 59
law 7794
subst 7780 0 7776 7793 7795
mp 7777 7778 7796
* 473 6
= 7798 1
+ 82 69
* 473 5
+ 7801 473
= 7802 1
+ 83 69
* 117 69
+ 7805 473
= 7806 1
+ 59 5
* 17 7808
+ 69 17
* 117 7810
= 7811 247
* 17 6
= 1 7813
mulS 5 1
law 7815
refl 7770
law 7817
subst 7814 7770 7808 7816 7818
refl 7809
law 7820
subst 7812 7808 7770 7819 7821
= 1 7811
* 117 448
+ 7805 247
= 7824 7825
spec 2112 59 2113
spec 7826 5 7827
subst 7823 7809 7804 7828 7821
subst 7807 7809 7771 7822 7829
+ 1 473
= 7802 7831
refl 7800
law 7833
subst 7832 82 83 1006 7834
subst 7803 7804 7771 7830 7835
mulS 69 1
law 7837
subst 7799 7800 7771 7836 7838
intro 7839
gen 7840
mp 7774 7797 7841
gen 7842
gen 7843
mp 87 7768 7844
intro 7845
* 342 5
= 7847 1
* 1 18
* 5 342
= 7850 1
+ 1254 64
+ 2006 2156
= 7853 1
+ 70 64
+ 153 2156
= 7856 3168
spec 66 1 1006
spec 65 5 7858
refl 7855
law 7860
subst 7857 64 59 7859 7861
+ 1 2156
= 7853 7863
spec 65 17 7858
refl 7852
law 7866
subst 7864 1254 70 7865 7867
subst 7854 7855 77 7862 7868
* 5 118
+ 2006 59
= 7870 7871
spec 74 1 1006
spec 73 17 7873
spec 7872 5 7874
subst 7851 7852 77 7869 7875
* 342 1
* 1 342
= 7877 7878
spec 66 18 1006
spec 7879 1 7880
subst 7848 7849 77 7876 7881
gen 7882
gen 7883
gen 7884
mp 81 7846 7885
intro 7886
* 17 6920
* 17 198
+ 69 7889
= 7888 7890
imp 72 7891
all 7892
* 5 2570
+ 59 3153
= 7894 7895
ind 72
* 17 2510
= 7898 1
+ 59 0
+ 69 0
= 7901 448
refl 7900
law 7903
subst 7902 0 3153 7792 7904
= 1 7901
add0 59
law 7907
subst 7906 7900 59 7908 7904
subst 1098 7900 7895 7905 7909
= 7898 70
refl 7894
law 7912
subst 7911 2570 1 2574 7913
subst 7899 59 7895 7910 7914
mp 7896 7897 7915
* 117 6934
= 7917 1
* 17 9
s 18
* 117 7920
= 7921 1
+ 68 17
* 117 18
+ 7924 117
= 7925 1
+ 71 17
+ 473 153
+ 7928 117
= 7929 1
+ 70 17
+ 69 7931
+ 153 117
+ 473 7933
= 7934 474
* 117 6
= 1 7936
mulS 17 1
law 7938
refl 7889
law 7940
subst 7937 7889 7931 7939 7941
refl 7932
law 7943
subst 7935 7931 7889 7942 7944
+ 7928 1
+ 473 3168
= 7946 7947
+ 3484 1
+ 532 8
= 7949 7950
all 7951
spec 23 69 1006
spec 7952 70 7953
spec 7948 17 7954
subst 7930 7932 7890 7945 7955
= 7925 4871
refl 7923
law 7958
subst 7957 68 71 1006 7959
subst 7926 7927 7890 7956 7960
mulS 17 8
law 7962
subst 7922 7923 7890 7961 7963
= 7917 247
addS 5 1
law 7966
refl 7888
law 7968
subst 7965 6920 9 7967 7969
subst 7918 7919 7890 7964 7970
intro 7971
gen 7972
mp 7893 7916 7973
gen 7974
gen 7975
mp 75 7887 7976
intro 7977
* 198 5
= 7770 7979
imp 65 7980
all 7981
= 1274 48
ind 65
= 3153 1
= 1 623
refl 48
law 7987
subst 7986 48 0 3087 7988
subst 7985 0 48 7989 7763
mp 7983 7984 7990
= 7813 1
= 7810 1
+ 64 5
* 6 17
= 1 7995
spec 62 1 1006
spec 61 5 7997
refl 7979
law 7999
subst 7996 7979 7994 7998 8000
= 7810 42
refl 7808
law 8003
subst 8002 59 64 1006 8004
subst 7993 7994 7979 8001 8005
subst 7992 7808 7979 8006 7816
intro 8007
gen 8008
mp 7982 7991 8009
gen 8010
mp 67 7978 8011
intro 8012
* 6 198
+ 7770 198
= 8014 8015
imp 61 8016
all 8017
+ 1274 0
= 4552 8019
ind 61
= 4556 1
+ 3153 0
= 1 8023
add0 1274
law 8025
refl 8019
law 8027
subst 8024 8019 1274 8026 8028
subst 2594 1274 8019 8029 7785
subst 8022 0 8019 8030 4560
mp 8020 8021 8031
* 173 6
= 8033 1
+ 3756 173
= 8035 1
+ 60 6
+ 69 5
+ 8038 173
= 8039 1
+ 60 5
s 8041
+ 8038 17
s 8043
= 8044 1
+ 7808 1
s 8046
+ 7810 5
s 8048
= 8049 1
+ 7808 198
+ 7810 6
= 8052 6922
refl 8051
law 8054
subst 8053 7808 7770 7819 8055
= 1 8052
addS 7808 1
law 8058
subst 8057 8051 8047 8059 8055
subst 8050 8051 8015 8056 8060
= 8044 198
+ 8038 1
+ 448 5
= 8063 8064
+ 3417 1
+ 474 5
= 8066 8067
all 8068
spec 29 59 1006
spec 8069 1 8070
spec 8065 5 8071
refl 8042
law 8073
subst 8062 8041 8046 8072 8074
subst 8045 8047 8015 8061 8075
addS 60 5
law 8077
subst 8040 8042 8015 8076 8078
= 8035 6926
subst 8080 58 60 1006 4687
subst 8036 8037 8015 8079 8081
mulS 6 1
law 8083
subst 8034 4685 8015 8082 8084
intro 8085
gen 8086
mp 8018 8032 8087
gen 8088
mp 63 8013 8089
intro 8090
* 51 198
= 8092 198
imp 56 8093
all 8094
* 51 0
= 8096 0
ind 56
mul0 51
law 8099
mp 8097 8098 8100
* 51 6
= 8102 1
+ 55 51
+ 1140 51
= 8105 1
+ 55 0
s 8107
+ 1140 0
s 8109
= 8110 1
s 55
s 1140
= 8113 198
refl 8112
law 8115
subst 8114 55 1 1006 8116
= 8110 198
add0 55
law 8119
refl 8108
law 8121
subst 8118 8107 55 8120 8122
subst 8111 8112 198 8117 8123
addS 55 0
law 8125
subst 8106 8108 198 8124 8126
mulS 51 1
law 8128
subst 8103 8104 198 8127 8129
intro 8130
gen 8131
mp 8095 8101 8132
mp 57 8091 8133
intro 8134
= 6627 1
+ 1274 1
+ 3153 5
= 8138 1
= 8138 13
refl 8137
law 8141
subst 8140 1274 0 7763 8142
subst 8139 2 1 1681 8143
mulS 1 0
law 8145
subst 8136 8137 1 8144 8146
gen 8147
mp 54 8135 8148
intro 8149
* 0 198
= 8151 0
imp 49 8152
all 8153
* 0 0
= 8155 0
ind 49
mul0 0
law 8158
mp 8156 8157 8159
* 0 6
= 8161 1
+ 48 0
+ 623 0
= 8164 1
add0 48
law 8166
subst 8165 48 0 1006 8167
mulS 0 1
law 8169
subst 8162 8163 0 8168 8170
intro 8171
gen 8172
mp 8154 8160 8173
mp 50 8150 8174
intro 8175
= 118 25
imp 8177 2973
= 133 8
imp 8179 3499
all 8180
spec 40 17 1006
spec 8181 5 8182
spec 8178 1 8183
= 376 1
spec 14 5 2564
subst 8185 13 8 8186 1006
subst 5598 42 8 8187 4874
mp 36 8184 8188
intro 8189
gen 8190
gen 8191
gen 8192
mp 47 8176 8193
intro 8194
+ 17 198
= 8196 6920
imp 8197 37
imp 38 8198
all 8199
= 2510 2570
imp 8201 109
ind 38
subst 7728 2570 1 2574 1006
subst 548 2510 1 8204 5725
intro 8205
mp 8202 8203 8206
= 6999 9
inj 25 8
law 8209
+ 117 6
= 8211 1
subst 8212 6920 9 7967 1006
= 1 8211
addS 17 1
law 8215
refl 8196
law 8217
subst 8214 8196 6999 8216 8218
subst 7002 8196 9 8213 8219
mp 8208 8210 8220
mp 36 1006 8221
intro 8222
intro 8223
gen 8224
mp 8200 8207 8225
gen 8226
gen 8227
mp 41 8195 8228
intro 8229
+ 117 18
= 8231 1
+ 342 5
= 8233 1
+ 5302 1
+ 17 118
= 359 8236
spec 7126 17 7127
spec 8237 1 8238
= 8233 13
refl 19
law 8241
subst 8240 18 5302 5316 8242
subst 8234 8235 31 8239 8243
= 1 8233
+ 342 1
+ 117 25
= 8246 8247
spec 5907 5 5908
spec 8248 1 8249
subst 8245 19 20 8250 8242
subst 8232 19 31 8244 8251
gen 8252
gen 8253
gen 8254
mp 35 8230 8255
intro 8256
+ 17 13
+ 140 17
= 1 8259
spec 5907 1 5908
spec 7125 5 8261
refl 26
law 8263
subst 8260 26 8258 8262 8264
= 8231 118
refl 20
law 8267
subst 8266 8 13 6198 8268
subst 8232 8258 26 8265 8269
subst 8234 20 26 8270 8250
gen 8271
gen 8272
gen 8273
mp 30 8257 8274
intro 8275
+ 18 198
+ 17 6920
= 8277 8278
imp 21 8279
all 8280
+ 8 0
+ 5 2570
= 8282 8283
ind 21
+ 18 0
= 8286 1
= 18 25
= 1 2510
refl 2570
law 8290
subst 8289 2570 1 2574 8291
subst 8288 1 2570 8292 5727
add0 8
law 8294
subst 8287 8 8283 8293 8295
mp 8284 8285 8296
+ 342 6
= 8298 1
s 19
s 8233
= 8301 1
s 20
s 8231
= 8304 1
+ 17 9
+ 117 7920
= 8307 118
= 1 6934
subst 8309 6920 9 7967 6976
refl 8306
law 8311
subst 8308 9 6920 8310 8312
= 1 8307
addS 17 8
law 8315
subst 8314 8306 8303 8316 8312
subst 8305 8306 8278 8313 8317
= 8301 198
refl 8300
law 8320
subst 8319 19 20 1006 8321
subst 8302 8303 8278 8318 8322
addS 18 1
law 8324
subst 8299 8300 8278 8323 8325
intro 8326
gen 8327
mp 8281 8297 8328
gen 8329
gen 8330
mp 24 8276 8331
intro 8332
+ 198 5
= 6920 8334
imp 14 8335
all 8336
= 2570 2
ind 14
= 1 1557
refl 2
law 8341
subst 8340 2 1 1681 8342
subst 7726 1 2 8343 2574
mp 8338 8339 8344
= 7920 1
s 13
+ 6 17
= 1 8348
spec 11 1 1006
spec 10 5 8350
refl 8334
law 8352
subst 8349 8334 8347 8351 8353
= 7920 198
refl 9
law 8356
subst 8355 8 13 1006 8357
subst 8346 8347 8334 8354 8358
subst 6935 9 8334 8359 7967
intro 8360
gen 8361
mp 8337 8345 8362
gen 8363
mp 16 8333 8364
intro 8365
+ 6 198
s 6920
= 8367 8368
imp 10 8369
all 8370
+ 198 0
= 8372 2571
ind 10
+ 6 0
= 8375 1
subst 6875 1 2570 8292 6897
add0 198
law 8378
subst 8376 198 2571 8377 8379
mp 8373 8374 8380
+ 173 6
= 8382 1
s 7
s 6936
= 8385 1
s 9
s 7920
= 8388 198
refl 8387
law 8390
subst 8389 9 6920 8310 8391
= 8385 198
refl 8384
law 8394
subst 8393 7 9 1006 8395
subst 8386 8387 8368 8392 8396
addS 6 1
law 8398
subst 8383 8384 8368 8397 8399
intro 8400
gen 8401
mp 8371 8381 8402
gen 8403
mp 12 8366 8404
intro 8405
+ 0 198
= 8407 198
imp 3 8408
all 8409
+ 0 0
= 8411 0
ind 3
add0 0
law 8414
mp 8412 8413 8415
+ 0 6
= 8417 1
s 2
s 1557
= 8420 198
refl 8419
law 8422
subst 8421 2 1 1006 8423
addS 0 1
law 8425
subst 8418 8419 198 8424 8426
intro 8427
gen 8428
mp 8410 8416 8429
mp 4 8406 8430"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 4 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 * n1))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n2) = (n0 * n1)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (n2 = (n3 * n4)))))))))) :=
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
