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
v n1
* 10 12
+ 13 0
= 1 14
imp 11 15
+ 4 1
= 17 10
imp 18 6
all 19
imp 20 6
s 12
+ 22 1
= 23 10
imp 24 6
all 25
imp 26 6
* 10 1
+ 28 12
* 10 0
v n3
+ 30 31
= 29 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 27 37
imp 38 6
imp 21 39
imp 40 6
imp 16 41
imp 42 6
= 1 4
imp 43 44
all 45
= 12 4
imp 46 47
imp 47 46
imp 49 6
imp 48 50
imp 51 6
imp 9 52
all 53
all 54"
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
= 202 6
imp 209 89
all 210
imp 211 89
all 212
s 107
= 7 214
imp 215 89
all 216
imp 217 89
* 214 1
+ 219 5
= 220 17
imp 221 89
all 222
imp 223 89
imp 224 89
imp 218 225
imp 226 89
imp 227 89
all 228
imp 229 89
all 230
all 231
= 7 107
imp 233 89
all 234
imp 235 89
+ 69 1
= 237 107
imp 238 89
imp 236 239
imp 240 89
imp 241 89
all 242
imp 243 89
imp 244 89
all 245
imp 246 89
imp 206 247
all 248
all 249
= 17 0
= 1 107
imp 251 252
= 202 107
imp 254 89
all 255
imp 256 89
* 107 1
+ 258 5
= 259 122
imp 260 89
all 261
imp 262 89
imp 263 89
imp 236 264
imp 265 89
imp 257 266
imp 267 89
imp 253 268
imp 269 89
imp 241 270
all 271
all 272
all 273
all 274
= 5 0
= 1 17
imp 276 277
= 202 17
imp 279 89
all 280
imp 281 89
= 7 17
imp 283 89
all 284
imp 285 89
+ 70 5
= 287 107
imp 288 89
all 289
imp 290 89
imp 291 89
imp 286 292
imp 293 89
imp 282 294
imp 295 89
imp 278 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
all 302
imp 186 286
all 304
all 305
s 122
+ 307 1
v n5
s 309
= 308 310
imp 311 89
all 312
imp 313 89
* 307 5
+ 315 107
= 316 309
* 307 1
+ 318 17
= 319 309
imp 320 190
imp 317 321
imp 314 322
all 323
all 324
all 325
all 326
all 327
all 328
+ 214 1
= 330 309
imp 331 89
all 332
imp 333 89
* 122 107
+ 335 17
= 336 309
imp 337 89
imp 334 338
imp 339 89
= 7 309
imp 341 89
all 342
imp 343 89
* 122 5
+ 345 1
= 346 309
imp 347 89
imp 344 348
imp 349 89
= 107 5
= 17 1
imp 352 89
imp 351 353
imp 354 89
imp 350 355
imp 340 356
all 357
all 358
all 359
all 360
all 361
all 362
= 5 107
imp 251 364
= 155 107
imp 366 89
all 367
imp 368 89
+ 258 17
= 370 122
imp 371 89
all 372
imp 373 89
imp 374 89
imp 369 375
imp 376 89
imp 257 377
imp 378 89
imp 365 379
imp 380 89
imp 270 99
imp 381 382
all 383
all 384
all 385
all 386
= 5 51
s 51
= 389 0
* 389 5
+ 391 17
= 1 392
imp 390 393
= 202 389
imp 395 89
all 396
imp 397 89
= 7 389
imp 399 89
all 400
imp 401 89
* 389 1
+ 403 5
* 389 17
+ 405 107
= 404 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 402 411
imp 412 89
imp 398 413
imp 414 89
imp 394 415
imp 416 89
= 1 51
imp 417 418
all 419
imp 388 420
imp 420 388
hyp
imp 417 89
all 424
= 1 406
imp 276 426
* 389 107
+ 428 122
= 287 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 286 434
imp 435 89
imp 282 436
imp 437 89
imp 427 438
imp 439 89
imp 440 89
all 441
imp 442 89
spec 302 404 423
spec 443 389 444
= 17 51
= 107 1
imp 390 426
= 404 429
imp 449 89
all 450
imp 451 89
imp 452 89
imp 402 453
imp 454 89
imp 398 455
imp 456 89
imp 448 457
imp 458 89
imp 459 418
spec 460 1 423
mp 417 461 423
= 1 5
= 17 392
imp 390 464
= 330 389
imp 466 89
all 467
imp 468 89
+ 403 107
= 470 406
imp 471 89
all 472
imp 473 89
imp 474 89
imp 469 475
imp 476 89
imp 398 477
imp 478 89
imp 465 479
imp 480 89
= 5 406
imp 390 482
= 155 389
imp 484 89
all 485
imp 486 89
+ 403 17
= 488 429
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 398 495
imp 496 89
imp 483 497
imp 498 89
imp 459 99
imp 499 500
= 5 429
imp 390 502
* 389 122
+ 504 309
= 488 505
imp 506 89
all 507
imp 508 89
imp 509 89
imp 487 510
imp 511 89
imp 398 512
imp 513 89
imp 503 514
imp 515 89
= 1 429
imp 390 517
= 404 505
imp 519 89
all 520
imp 521 89
imp 522 89
imp 402 523
imp 524 89
imp 398 525
imp 526 89
imp 518 527
imp 528 89
imp 529 99
imp 516 530
all 531
= 5 505
imp 251 533
* 389 309
v n6
+ 535 536
= 370 537
imp 538 89
all 539
imp 540 89
imp 541 89
imp 369 542
imp 543 89
imp 257 544
imp 545 89
imp 534 546
imp 547 89
= 1 505
imp 251 549
= 259 537
imp 551 89
all 552
imp 553 89
imp 554 89
imp 236 555
imp 556 89
imp 257 557
imp 558 89
imp 550 559
imp 560 89
imp 561 99
imp 548 562
all 563
all 564
spec 386 392 423
spec 565 389 566
spec 532 1 567
spec 501 17 568
mp 417 569 423
= 392 392
imp 571 89
imp 469 572
imp 573 89
+ 405 1
= 575 406
imp 576 89
imp 402 577
imp 578 89
imp 579 459
+ 391 1
= 581 429
imp 582 89
imp 402 583
imp 584 89
imp 585 529
all 586
= 237 505
imp 588 89
imp 236 589
imp 590 89
imp 591 561
all 592
all 593
spec 274 392 423
spec 594 389 595
spec 587 5 596
spec 580 17 597
= 108 51
imp 599 89
all 600
imp 601 89
= 123 5
imp 603 89
all 604
imp 605 89
= 308 6
imp 607 89
all 608
imp 609 89
imp 606 610
spec 161 17 423
spec 611 51 612
mp 602 613 423
mp 469 423 614
refl 392
law 616
mp 571 615 617
intro 618
mp 574 598 619
mp 481 570 620
refl 1
law 622
subst 463 1 17 621 623
subst 447 1 51 462 624
mp 446 423 625
intro 626
gen 627
mp 425 445 628
intro 629
dne 630
intro 631
mp 422 423 632
subst 99 17 51 423 621
intro 634
gen 635
intro 636
mp 421 633 637
intro 638
intro 639
gen 640
gen 641
intro 642
imp 251 89
= 330 122
imp 645 89
all 646
imp 647 89
imp 648 372
imp 649 89
= 155 122
imp 651 89
all 652
imp 653 89
* 122 1
+ 655 17
= 656 309
imp 657 89
all 658
imp 659 89
imp 660 89
imp 654 661
imp 662 89
= 107 17
imp 334 658
imp 665 89
imp 664 89
imp 99 667
= 308 309
imp 669 89
all 670
imp 671 89
+ 345 107
= 673 309
imp 674 89
imp 672 675
imp 676 89
+ 310 1
= 678 536
imp 679 89
all 680
imp 681 89
* 309 17
+ 683 122
= 684 536
imp 685 89
imp 682 686
imp 687 89
= 7 536
imp 689 89
all 690
imp 691 89
* 309 5
+ 693 1
= 694 536
imp 695 89
imp 692 696
imp 697 89
= 122 1
imp 699 89
imp 37 700
imp 701 89
imp 698 702
imp 688 703
s 536
+ 705 1
v n7
= 706 707
imp 708 89
all 709
imp 710 89
* 536 107
+ 712 309
= 713 707
imp 714 89
imp 711 715
imp 716 89
= 7 707
imp 718 89
all 719
imp 720 89
* 536 5
+ 722 1
= 723 707
imp 724 89
imp 721 725
imp 726 89
= 309 1
imp 728 89
imp 351 729
imp 730 89
imp 727 731
imp 717 732
all 733
v n8
= 330 735
imp 736 89
all 737
imp 738 89
* 707 122
+ 740 17
= 741 735
imp 742 89
imp 739 743
imp 744 89
= 7 735
imp 746 89
all 747
imp 748 89
* 707 5
+ 750 1
= 751 735
imp 752 89
imp 749 753
imp 754 89
= 122 5
imp 756 353
imp 757 89
imp 755 758
imp 745 759
all 760
all 761
v n9
= 330 763
imp 764 89
all 765
imp 766 89
* 735 107
+ 768 17
= 769 763
imp 770 89
imp 767 771
imp 772 89
= 7 763
imp 774 89
all 775
imp 776 89
* 735 5
+ 778 1
= 779 763
imp 780 89
imp 777 781
imp 782 89
imp 783 355
imp 773 784
all 785
all 786
all 787
v n10
= 336 789
imp 790 89
imp 334 791
imp 792 89
= 346 789
imp 794 89
imp 344 795
imp 796 89
imp 797 355
imp 793 798
all 799
all 800
all 801
all 802
spec 362 309 423
spec 803 122 804
spec 788 5 805
spec 762 107 806
spec 734 1 807
spec 704 17 808
mp 677 809 423
mp 666 810 423
mp 664 423 423
intro 812
intro 813
mp 668 811 814
intro 815
dne 816
intro 817
mp 334 423 423
mp 657 819 423
intro 820
mp 666 818 821
mp 664 423 822
intro 823
gen 824
mp 659 423 825
intro 826
dne 827
intro 828
mp 660 423 423
intro 830
intro 831
mp 662 423 832
intro 833
dne 834
mp 660 829 835
intro 836
mp 654 423 423
intro 838
intro 839
mp 662 423 840
intro 841
dne 842
mp 654 837 843
intro 844
= 202 122
imp 846 89
all 847
imp 848 89
= 107 0
= 5 122
imp 850 851
imp 849 663
imp 853 89
imp 852 854
mp 853 423 423
intro 856
intro 857
mp 855 423 858
intro 859
dne 860
= 0 107
imp 862 89
= 2 122
imp 864 89
all 865
imp 866 89
= 0 1
imp 868 89
imp 869 206
imp 97 870
spec 196 0 423
spec 871 107 872
spec 97 107 423
mp 867 873 874
refl 0
law 876
subst 177 0 107 423 877
mp 850 423 878
intro 879
mp 863 875 880
mp 849 861 881
mp 663 845 882
intro 883
mp 648 423 423
mp 371 885 423
intro 886
mp 650 884 887
mp 37 423 888
intro 889
gen 890
mp 373 423 891
intro 892
dne 893
intro 894
mp 374 423 423
intro 896
intro 897
mp 376 423 898
intro 899
dne 900
mp 374 895 901
intro 902
mp 369 423 423
intro 904
intro 905
mp 376 423 906
intro 907
dne 908
mp 369 903 909
intro 910
mp 378 423 423
intro 912
intro 913
mp 380 423 914
intro 915
dne 916
= 0 17
imp 918 89
= 2 107
imp 920 89
all 921
imp 922 89
spec 871 17 872
spec 97 17 423
mp 923 924 925
subst 177 0 17 423 877
mp 251 423 927
intro 928
mp 919 926 929
mp 257 917 930
mp 377 911 931
mp 99 423 932
intro 933
mp 253 423 423
intro 935
intro 936
mp 269 423 937
intro 938
dne 939
mp 251 940 423
subst 463 1 107 941 623
mp 365 423 423
intro 943
intro 944
mp 380 423 945
intro 946
dne 947
mp 251 948 423
subst 352 107 1 942 949
mp 99 423 950
intro 951
mp 644 934 952
intro 953
dne 954
intro 955
intro 956
gen 957
gen 958
gen 959
gen 960
mp 387 643 961
intro 962
= 309 179
imp 964 89
all 965
= 202 309
imp 967 89
all 968
imp 969 89
spec 207 122 423
= 202 214
imp 972 89
all 973
imp 974 89
= 202 307
imp 976 89
all 977
imp 978 89
= 308 5
imp 980 89
all 981
imp 982 89
imp 983 206
imp 979 984
imp 103 206
imp 282 986
all 987
spec 120 51 423
spec 988 154 989
spec 985 122 990
imp 97 212
spec 161 0 423
spec 992 17 993
mp 923 994 925
mp 975 991 995
intro 819
intro 997
mp 339 423 998
intro 999
dne 1000
mp 334 996 1001
mp 970 971 1002
= 122 17
imp 351 89
imp 1004 1005
imp 1006 89
* 179 122
+ 1008 107
= 1009 536
imp 1010 89
imp 610 1011
imp 1012 89
* 179 17
+ 1014 5
= 1015 536
imp 1016 89
imp 159 1017
imp 1018 89
= 108 309
imp 1020 89
all 1021
imp 1022 89
+ 309 1
= 1024 107
imp 1025 89
all 1026
imp 1027 89
+ 536 1
= 1029 5
imp 1030 89
all 1031
imp 1032 89
= 8 536
imp 1034 89
all 1035
imp 1036 89
imp 1037 728
imp 1033 1038
spec 200 122 423
spec 1039 17 1040
= 330 154
imp 1042 89
all 1043
imp 1044 89
* 6 107
+ 1046 17
= 1047 707
+ 58 122
= 1049 707
= 8 122
imp 1051 89
all 1052
imp 1053 89
imp 1050 1054
imp 1048 1055
imp 1045 1056
= 308 214
imp 1058 89
all 1059
imp 1060 89
* 154 5
+ 1062 107
= 1063 735
* 154 1
+ 1065 309
= 1066 735
imp 1067 190
imp 1064 1068
imp 1061 1069
all 1070
= 678 307
imp 1072 89
all 1073
imp 1074 89
* 214 5
+ 1076 122
= 1077 763
+ 219 17
= 1079 763
imp 1080 190
imp 1078 1081
imp 1075 1082
all 1083
all 1084
= 316 789
= 319 789
imp 1087 190
imp 1086 1088
imp 314 1089
all 1090
all 1091
all 1092
v n11
= 316 1094
= 319 1094
imp 1096 190
imp 1095 1097
imp 314 1098
all 1099
all 1100
all 1101
all 1102
spec 328 536 423
spec 1103 1 1104
spec 1093 5 1105
spec 1085 107 1106
spec 1071 17 1107
spec 1057 122 1108
mp 159 1109 423
mp 1016 1110 423
mp 1010 1111 423
mp 1028 1041 1112
= 678 154
imp 1114 89
all 1115
imp 1116 89
* 6 309
+ 1118 122
= 1119 707
+ 58 17
= 1121 707
imp 1122 1037
imp 1120 1123
imp 1117 1124
= 706 214
imp 1126 89
all 1127
imp 1128 89
+ 1062 309
= 1130 735
+ 1065 107
= 1132 735
imp 1133 190
imp 1131 1134
imp 1129 1135
all 1136
s 707
+ 1138 1
= 1139 307
imp 1140 89
all 1141
imp 1142 89
+ 1076 536
= 1144 763
imp 1145 1081
imp 1143 1146
all 1147
all 1148
spec 1093 107 1105
spec 1149 5 1150
spec 1137 122 1151
spec 1125 17 1152
mp 610 1153 423
mp 1010 1154 423
mp 1016 1155 423
mp 1023 1113 1156
mp 1004 423 1157
+ 1008 5
= 1009 1159
+ 1 122
= 1161 42
imp 1162 1004
+ 1 309
= 1164 13
= 309 5
imp 1165 1166
all 1167
spec 46 107 423
spec 1168 5 1169
spec 1163 1008 1170
= 1119 1
= 707 1
= 1047 1121
= 1 309
refl 122
law 1176
subst 1175 122 17 1157 1177
refl 1015
law 1179
subst 1174 17 122 1178 1180
= 1 1047
subst 1182 1015 536 423 1180
subst 1173 1015 1159 1181 1183
subst 1172 536 1159 1184 423
mp 1160 1171 1185
mp 351 1158 1186
intro 1187
intro 1188
mp 1016 423 423
intro 1190
intro 1191
mp 1018 423 1192
intro 1193
dne 1194
mp 1016 1189 1195
intro 1196
mp 159 423 423
intro 1198
intro 1199
mp 1018 423 1200
intro 1201
dne 1202
mp 159 1197 1203
intro 1204
= 330 5
imp 1206 89
all 1207
imp 1208 89
* 1 107
+ 1210 17
= 1211 707
imp 1212 89
imp 1209 1213
imp 1214 89
subst 1215 309 179 423 423
mp 1019 1205 1216
intro 1217
mp 1010 423 423
intro 1219
intro 1220
mp 1012 423 1221
intro 1222
dne 1223
mp 1010 1218 1224
intro 1225
mp 610 423 423
intro 1227
intro 1228
mp 1012 423 1229
intro 1230
dne 1231
mp 610 1226 1232
intro 1233
= 678 5
imp 1235 89
all 1236
imp 1237 89
* 1 309
+ 1239 122
= 1240 707
imp 1241 89
imp 1238 1242
imp 1243 89
subst 1244 309 179 423 423
mp 1013 1234 1245
mp 1007 423 1246
intro 1247
gen 1248
mp 966 1003 1249
intro 1250
dne 1251
intro 1252
intro 1253
gen 1254
gen 1255
gen 1256
gen 1257
gen 1258
gen 1259
mp 363 963 1260
intro 1261
* 310 17
+ 1263 122
s 1264
+ 1265 1
= 1266 1264
imp 1267 89
all 1268
imp 1269 89
spec 167 316 423
* 310 5
+ 1272 107
+ 1273 1
= 1274 1264
imp 1275 89
all 1276
imp 1277 89
= 1266 1273
imp 1279 89
all 1280
imp 1281 89
* 705 107
+ 1283 309
s 1284
+ 1285 1
* 705 17
+ 1287 122
= 1286 1288
imp 1289 89
all 1290
imp 1291 89
+ 1288 1
= 1293 5
imp 1294 89
all 1295
imp 1296 89
= 1286 5
imp 1298 89
all 1299
imp 1300 89
imp 1297 1301
imp 1292 1302
* 1138 122
+ 1304 536
s 1305
+ 1306 1
= 1307 17
imp 1308 89
all 1309
imp 1310 89
= 1307 5
imp 1312 89
all 1313
imp 1314 89
imp 103 1315
imp 1311 1316
all 1317
s 316
spec 120 1319 423
spec 1318 319 1320
spec 1303 316 1321
+ 1263 310
+ 1323 1
= 1324 1273
imp 1325 89
all 1326
imp 1327 89
= 1266 1323
imp 1329 89
all 1330
imp 1331 89
+ 1283 705
= 1286 1333
imp 1334 89
all 1335
imp 1336 89
+ 1333 1
= 1338 5
imp 1339 89
all 1340
imp 1341 89
imp 1342 1301
imp 1337 1343
+ 315 307
spec 1318 1345 1320
spec 1344 319 1346
+ 1263 307
+ 1348 1
= 1349 1323
imp 1350 89
all 1351
imp 1352 89
= 1266 1348
imp 1354 89
all 1355
imp 1356 89
+ 1283 310
= 1286 1358
imp 1359 89
all 1360
imp 1361 89
+ 1358 1
= 1363 5
imp 1364 89
all 1365
imp 1366 89
imp 1367 1301
imp 1362 1368
+ 315 214
spec 1318 1370 1320
spec 1369 1345 1371
= 1319 1370
= 1265 1
imp 1374 1301
spec 105 1319 423
spec 1375 1370 1376
= 1 1348
addS 315 107
law 1379
refl 1370
law 1381
subst 1378 1370 1319 1380 1382
mp 1373 1377 1383
mp 1357 1372 1384
+ 1263 1
= 1386 1263
imp 1387 89
all 1388
imp 1389 89
+ 1283 1
= 1391 1283
imp 1392 89
all 1393
imp 1394 89
+ 1283 5
= 1363 1396
imp 1397 89
all 1398
imp 1399 89
imp 1238 1400
imp 1395 1401
+ 1304 1
= 1403 1304
imp 1404 89
all 1405
imp 1406 89
+ 1304 17
+ 1408 1
+ 1304 5
= 1409 1410
imp 1411 89
all 1412
imp 1413 89
imp 103 1414
imp 1407 1415
all 1416
s 735
* 1418 309
+ 1419 1
= 1420 107
imp 1421 89
all 1422
imp 1423 89
+ 1419 17
+ 1425 1
= 1426 130
imp 1427 89
all 1428
imp 1429 89
imp 103 1430
imp 1424 1431
all 1432
all 1433
spec 139 315 423
spec 1434 315 1435
spec 1417 214 1436
spec 1402 307 1437
spec 92 315 423
mp 1390 1438 1439
mp 314 1440 423
mp 1353 1385 1441
mp 1332 1347 1442
+ 1272 1
= 1444 1273
imp 1445 89
all 1446
imp 1447 89
= 1324 1272
imp 1449 89
all 1450
imp 1451 89
= 1338 1287
imp 1453 89
all 1454
imp 1455 89
+ 1287 1
= 1457 5
imp 1458 89
all 1459
imp 1460 89
imp 1461 1342
imp 1456 1462
+ 1304 1138
+ 1464 1
= 1465 17
imp 1466 89
all 1467
imp 1468 89
= 1465 5
imp 1470 89
all 1471
imp 1472 89
imp 103 1473
imp 1469 1474
all 1475
spec 120 1345 423
spec 1476 318 1477
spec 1463 319 1478
* 310 154
+ 1480 1
= 1481 1272
imp 1482 89
all 1483
imp 1484 89
= 1324 1480
imp 1486 89
all 1487
imp 1488 89
* 705 214
= 1338 1490
imp 1491 89
all 1492
imp 1493 89
+ 1490 1
= 1495 5
imp 1496 89
all 1497
imp 1498 89
imp 1499 1342
imp 1494 1500
* 307 6
spec 1476 1502 1477
spec 1501 318 1503
= 1345 1502
= 1323 1
imp 1506 1342
spec 105 1345 423
spec 1507 1502 1508
= 1 1480
mulS 307 5
law 1511
refl 1502
law 1513
subst 1510 1502 1345 1512 1514
mp 1505 1509 1515
mp 1489 1504 1516
= 678 310
imp 1518 89
all 1519
imp 1520 89
= 706 705
imp 1522 89
all 1523
imp 1524 89
* 705 5
= 1495 1526
imp 1527 89
all 1528
imp 1529 89
imp 1209 1530
imp 1525 1531
= 1139 1138
imp 1533 89
all 1534
imp 1535 89
* 1138 17
+ 1537 1
* 1138 5
= 1538 1539
imp 1540 89
all 1541
imp 1542 89
imp 103 1543
imp 1536 1544
all 1545
+ 1418 1
= 1547 107
imp 1548 89
all 1549
imp 1550 89
* 1418 17
+ 1552 1
= 1553 143
imp 1554 89
all 1555
imp 1556 89
imp 103 1557
imp 1551 1558
all 1559
all 1560
spec 152 307 423
spec 1561 307 1562
spec 1546 6 1563
spec 1532 1 1564
spec 92 307 423
mp 1521 1565 1566
mp 172 1567 423
mp 1485 1517 1568
mp 1452 1479 1569
= 319 319
spec 1446 17 423
refl 319
law 1573
mp 1571 1572 1574
intro 1575
mp 1448 1570 1576
mp 1328 1443 1577
mp 1282 1322 1578
= 319 316
= 1273 1
imp 1581 1297
spec 105 319 423
spec 1582 316 1583
= 1 1264
refl 316
law 1586
subst 1585 316 309 423 1587
subst 1581 309 316 1588 423
mp 1580 1584 1589
mp 1278 1579 1590
mp 1270 1271 1591
intro 1592
imp 190 89
spec 305 1 423
spec 304 5 1595
mp 1594 1596 423
mp 172 1593 1597
intro 1598
dne 1599
intro 1600
intro 1601
intro 1602
gen 1603
gen 1604
gen 1605
gen 1606
gen 1607
gen 1608
mp 329 1262 1609
intro 1610
imp 463 89
spec 196 1 423
spec 195 5 1613
imp 116 89
= 8 107
imp 1616 89
all 1617
imp 1618 89
imp 1615 1619
spec 192 5 423
spec 1620 1 1621
mp 186 1622 423
mp 190 1614 1623
imp 352 116
spec 105 5 423
spec 1625 1 1626
subst 463 1 5 423 623
mp 99 1627 1628
mp 103 423 1629
intro 1630
mp 1612 1624 1631
intro 1632
gen 1633
gen 1634
mp 306 1611 1635
intro 1636
= 237 122
imp 1638 89
imp 236 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 206 1647
spec 249 5 423
spec 1648 1 1649
spec 871 1 872
spec 97 1 423
mp 97 1651 1652
subst 177 0 1 423 877
mp 177 423 1654
intro 1655
mp 869 1653 1656
mp 206 1650 1657
imp 270 89
all 1659
imp 1660 89
= 1 122
imp 850 1662
= 7 122
imp 1664 89
all 1665
imp 1666 89
+ 655 5
= 1668 309
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
imp 849 1675
imp 1676 89
imp 1663 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
spec 1680 1 423
* 107 17
+ 1684 1
= 1685 122
imp 1686 89
imp 1667 1687
imp 1688 89
imp 1689 1679
= 122 0
imp 1691 1175
* 309 1
+ 1693 5
= 1694 536
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 344 1699
imp 1700 89
imp 970 1701
imp 1702 89
imp 1692 1703
imp 1704 89
imp 350 1705
all 1706
= 237 536
imp 1708 89
imp 236 1709
imp 1710 89
= 1 536
imp 251 1712
= 259 707
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 236 1718
imp 1719 89
imp 257 1720
imp 1721 89
imp 1713 1722
imp 1723 89
imp 1711 1724
all 1725
all 1726
spec 274 107 423
spec 1727 17 1728
spec 1707 5 1729
spec 1690 1 1730
mp 241 1731 423
mp 270 1683 1732
intro 1733
mp 1682 423 1734
intro 1735
gen 1736
mp 243 423 1737
intro 1738
dne 1739
mp 1661 423 1740
intro 1741
gen 1742
mp 246 1658 1743
intro 1744
dne 1745
mp 301 423 1746
intro 1747
= 5 5
imp 177 1749
+ 59 17
= 1751 17
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 172 1756
imp 1757 89
imp 206 1758
imp 1759 89
imp 1750 1760
imp 1761 89
spec 299 5 423
refl 5
law 1764
intro 1765
mp 1750 423 1766
imp 206 869
spec 175 0 423
spec 1768 1 1769
mp 206 1770 423
subst 463 1 0 423 623
mp 868 1771 1772
intro 1773
dne 1774
intro 1775
mp 1759 1767 1776
intro 1777
mp 1762 1763 1778
intro 1779
mp 301 423 1780
intro 1781
mp 178 1748 1782
intro 1783
dne 1784
gen 1785
gen 1786
mp 303 1637 1787
intro 1788
spec 1768 17 1769
= 202 154
imp 1791 89
all 1792
imp 1793 89
imp 172 206
imp 1794 1795
spec 988 179 989
spec 1796 17 1797
spec 992 1 993
mp 97 1799 1652
mp 212 1798 1800
mp 236 423 423
intro 1802
intro 1803
mp 240 423 1804
intro 1805
dne 1806
mp 236 1801 1807
mp 257 1790 1808
refl 17
law 1810
subst 252 17 0 423 1811
mp 918 1809 1812
intro 1813
dne 1814
intro 1815
mp 253 423 1816
mp 236 423 1807
spec 261 5 423
mp 238 423 423
intro 1820
intro 1821
mp 240 423 1822
intro 1823
dne 1824
mp 238 1819 1825
intro 1826
mp 263 1818 1827
intro 1828
intro 1829
mp 267 1817 1830
intro 1831
intro 1832
gen 1833
gen 1834
gen 1835
gen 1836
mp 275 1789 1837
intro 1838
spec 207 1 423
mp 206 1840 423
+ 143 1
= 1842 122
imp 1843 89
imp 1667 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
= 237 309
imp 1853 89
imp 236 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
subst 277 5 179 423 1765
= 7 154
imp 1864 89
all 1865
imp 1866 89
+ 1065 5
= 1868 122
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 1875 89
all 1876
spec 231 1 423
spec 230 17 1878
= 7 307
imp 1880 89
all 1881
imp 1882 89
+ 1076 1
= 1884 309
imp 1885 89
imp 1883 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
= 7 310
imp 1895 89
all 1896
imp 1897 89
+ 315 1
= 1899 536
imp 1900 89
imp 1898 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
spec 1907 1 423
= 155 214
imp 1911 89
all 1912
imp 1913 89
imp 1914 1870
imp 1915 89
spec 1889 5 423
mp 1914 423 423
mp 1869 1918 423
intro 1919
mp 1916 1917 1920
intro 1921
mp 1891 1910 1922
intro 1923
mp 1909 423 1924
intro 1925
gen 1926
mp 1871 423 1927
intro 1928
dne 1929
intro 1930
mp 1872 423 423
intro 1932
intro 1933
mp 1874 423 1934
intro 1935
dne 1936
mp 1872 1931 1937
intro 1938
mp 1867 423 423
intro 1940
intro 1941
mp 1874 423 1942
intro 1943
dne 1944
mp 1867 1939 1945
intro 1946
mp 1875 1947 423
mp 1894 423 1948
intro 1949
gen 1950
mp 1877 1879 1951
intro 1952
dne 1953
subst 1862 179 5 1863 1954
mp 1852 423 1955
intro 1956
gen 1957
mp 182 1841 1958
intro 1959
dne 1960
intro 1961
gen 1962
gen 1963
mp 250 1839 1964
intro 1965
= 220 154
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 218 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 230 1976
all 1977
= 1868 0
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1867 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
ind 230
+ 58 0
= 1990 0
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 212 1995
imp 1996 89
spec 1986 0 423
spec 212 1 423
mp 212 423 1999
* 179 0
+ 2001 0
= 2002 0
spec 1992 0 423
* 6 0
+ 2005 0
= 2006 1
mul0 179
law 2008
add0 2001
law 2010
subst 2007 2001 0 2009 2011
mp 2003 2004 2012
intro 2013
mp 1994 2000 2014
intro 2015
mp 1997 1998 2016
intro 2017
mp 1988 1989 2018
+ 318 5
= 2020 214
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 1883 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
mp 224 423 423
intro 2031
intro 2032
mp 226 423 2033
intro 2034
dne 2035
* 310 1
+ 2037 5
= 2038 307
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 1898 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 6 214
imp 2049 89
s 154
+ 2051 1
= 2052 307
imp 2053 89
all 2054
imp 2055 89
+ 318 154
= 2057 214
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
spec 2046 6 423
= 155 307
imp 2066 89
all 2067
imp 2068 89
= 154 1
imp 2070 89
s 214
+ 2072 1
= 2073 5
imp 2074 89
all 2075
imp 2076 89
imp 2071 2077
imp 1209 2078
spec 196 6 423
spec 2079 214 2080
mp 2069 2081 423
mp 2050 2082 423
mp 2056 423 2083
+ 219 6
= 2085 154
spec 2059 1 423
+ 315 154
= 2088 1
s 220
+ 315 17
s 2091
= 2092 179
refl 2090
law 2094
subst 2093 220 17 423 2095
addS 219 5
law 2097
subst 2089 2090 154 2096 2098
mp 2086 2087 2099
intro 2100
mp 2061 2084 2101
intro 2102
mp 2064 2065 2103
intro 2104
mp 2048 423 2105
intro 2106
+ 318 0
= 2108 214
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 979 2113
imp 2114 89
spec 2046 0 423
spec 212 107 423
mp 979 423 2117
* 214 179
+ 2119 0
= 2120 154
spec 2110 179 423
+ 1502 0
= 2123 1
+ 219 214
= 1345 1
+ 64 1
+ 64 154
= 2127 2128
= 1 307
= 1 154
refl 6
law 2132
subst 2131 6 214 423 2133
refl 214
law 2135
subst 2130 214 6 2134 2136
+ 58 6
refl 2138
law 2139
subst 2129 6 214 2137 2140
subst 2126 2085 154 2099 2141
mulS 214 1
law 2143
add0 2119
law 2145
subst 2124 2119 2125 2144 2146
subst 2124 2125 154 2142 2147
mp 2121 2122 2148
intro 2149
mp 2112 2118 2150
intro 2151
mp 2115 2116 2152
intro 2153
mp 2048 423 2154
intro 2155
mp 2050 2107 2156
intro 2157
dne 2158
mp 2048 423 2159
intro 2160
gen 2161
mp 223 2036 2162
intro 2163
dne 2164
intro 2165
mp 218 423 423
intro 2167
intro 2168
mp 226 423 2169
intro 2170
dne 2171
mp 218 2166 2172
mp 2030 423 2173
intro 2174
gen 2175
mp 229 423 2176
intro 2177
dne 2178
intro 2179
gen 2180
mp 1978 2019 2181
gen 2182
mp 232 1966 2183
intro 2184
gen 1800
mp 213 2185 2186
intro 2187
spec 184 1 423
mp 178 2189 1774
intro 2190
gen 2191
mp 208 2188 2192
intro 2193
= 155 17
imp 2195 89
all 2196
imp 2197 89
spec 167 5 423
= 330 17
imp 2200 89
all 2201
imp 2202 89
imp 103 1209
imp 2203 2204
= 308 17
imp 2206 89
all 2207
imp 2208 89
imp 103 983
imp 2209 2210
all 2211
spec 120 6 423
spec 2212 1 2213
spec 2205 5 2214
imp 353 1209
imp 116 2216
spec 196 5 423
spec 2217 1 2218
mp 103 2219 423
mp 173 2220 423
mp 172 2215 2221
mp 190 2222 423
mp 2198 2199 2223
intro 2224
dne 2225
intro 2226
intro 2227
gen 2228
gen 2229
mp 201 2194 2230
intro 2231
mp 178 2189 423
= 308 107
imp 2234 89
all 2235
imp 2236 89
spec 2235 1 423
+ 307 5
= 2239 1
= 1 128
refl 130
law 2242
subst 2241 130 17 423 2243
subst 252 17 130 2244 1811
= 2239 123
+ 1 107
+ 51 2247
+ 107 179
+ 122 6
= 1 2250
= 2250 1
+ 107 202
+ 51 5
+ 122 2254
= 2255 1
+ 51 108
+ 122 5
+ 51 2258
= 2259 202
= 123 1161
spec 15 107 423
spec 2261 1 2262
refl 2257
law 2264
subst 2260 108 2247 2263 2265
+ 122 202
+ 51 123
= 2267 2268
+ 309 8
+ 5 1024
= 2270 2271
all 2272
spec 34 107 423
spec 2273 51 2274
spec 2269 1 2275
subst 2256 2257 2248 2266 2276
= 2250 123
= 6 1
+ 1 51
spec 15 1 423
spec 14 51 2281
+ 5 51
= 1 2283
= 2283 1
+ 1 0
s 2286
+ 5 0
s 2288
= 2289 179
add0 1
law 2291
refl 2287
law 2293
subst 2290 2286 1 2292 2294
addS 1 0
law 2296
subst 2285 2287 179 2295 2297
refl 2280
law 2299
subst 2284 2280 179 2298 2300
subst 2279 2280 202 2282 2301
refl 2249
law 2303
subst 2278 179 202 2302 2304
subst 2252 2253 2248 2277 2305
subst 2251 2249 2248 2306 2304
+ 51 107
+ 2308 1
+ 51 122
+ 2310 5
= 2311 1
+ 2310 1
= 2313 2268
+ 2254 1
+ 51 8
= 2315 2316
all 2317
spec 23 51 423
spec 2318 107 2319
spec 2314 1 2320
subst 2312 2257 2248 2266 2321
= 2239 13
= 307 1
+ 107 51
spec 2261 51 2262
+ 122 51
= 1 2327
= 2327 1
+ 107 0
s 2330
+ 122 0
s 2332
= 2333 179
add0 107
law 2335
refl 2331
law 2337
subst 2334 2330 107 2336 2338
addS 107 0
law 2340
subst 2329 2331 214 2339 2341
refl 2325
law 2343
subst 2328 2325 214 2342 2344
subst 2324 2325 2308 2326 2345
refl 330
law 2347
subst 2323 214 2308 2346 2348
subst 2240 2309 2248 2322 2349
subst 2240 2248 2249 2307 2350
subst 2246 179 5 1863 2351
subst 2240 130 17 2245 2352
mp 2200 2238 2353
intro 2354
mp 2237 423 2355
intro 2356
gen 2357
mp 182 2233 2358
intro 2359
dne 2360
mp 2203 423 2361
intro 2362
= 107 108
= 1 2330
+ 17 0
add0 17
law 2367
refl 2366
law 2369
subst 2365 2366 17 2368 2370
subst 2364 0 1 1772 2371
subst 447 25 5 423 2372
mp 37 423 2373
intro 2374
dne 2375
mp 2203 423 2376
intro 2377
mp 178 2363 2378
intro 2379
dne 2380
mp 2203 423 2381
intro 2382
gen 2383
mp 102 423 2384
intro 2385
dne 2386
intro 2387
intro 2388
gen 2389
gen 2390
mp 197 2232 2391
intro 2392
imp 172 89
= 8 154
imp 2395 89
all 2396
imp 2397 89
imp 2394 2398
all 2399
imp 192 2400
all 2401
imp 97 89
= 8 0
imp 2404 89
all 2405
imp 2406 89
imp 2403 2407
all 2408
ind 192
mp 97 423 1652
intro 2411
dne 2412
intro 2413
gen 2414
mp 2409 2410 2415
= 25 214
imp 2417 89
all 2418
imp 2419 89
= 8 307
imp 2421 89
all 2422
imp 2423 89
spec 161 1 423
spec 160 17 2425
imp 606 89
imp 2427 1054
spec 2428 1 423
spec 611 1 612
mp 116 2430 423
subst 983 179 5 1863 2431
mp 2203 423 2432
intro 2433
mp 1615 2429 2434
mp 1619 2426 2435
subst 2424 179 5 1863 2436
mp 2420 423 2437
intro 2438
gen 2439
mp 182 2233 2440
intro 2441
dne 2442
mp 2398 423 2443
intro 2444
= 8 214
imp 2446 89
all 2447
imp 2448 89
spec 97 6 423
subst 2449 0 1 1772 2450
mp 2398 423 2451
intro 2452
mp 178 2445 2453
intro 2454
dne 2455
intro 2456
gen 2457
intro 2458
gen 2459
mp 2402 2416 2460
mp 193 2393 2461
intro 2462
= 179 0
imp 2464 89
= 6 179
imp 2466 89
all 2467
imp 2468 89
imp 2465 2469
imp 184 2470
all 2471
= 0 0
imp 2473 89
= 0 179
imp 2475 89
all 2476
imp 2477 89
imp 2474 2478
ind 184
mp 2473 423 877
intro 2481
dne 2482
intro 2483
mp 2479 2480 2484
= 179 179
spec 2467 1 423
refl 179
law 2488
mp 2486 2487 2489
intro 2490
intro 2491
intro 2492
gen 2493
mp 2472 2485 2494
mp 185 2463 2495
intro 2496
mp 172 2215 423
spec 105 1 423
spec 104 5 2499
subst 277 5 1 423 1765
mp 463 2500 2501
mp 190 2498 2502
mp 2198 2199 2503
intro 2504
intro 2505
gen 2506
gen 2507
mp 176 2497 2508
intro 2509
nz 1
law 2511
+ 5 179
= 2513 2288
+ 1 6
= 2515 2286
= 6 0
imp 2516 2517
+ 1 154
= 2519 13
= 154 5
imp 2520 2521
all 2522
spec 46 179 423
spec 2523 0 2524
spec 2518 5 2525
+ 17 6
= 2527 1
+ 154 5
= 2529 1
= 1 2366
add0 5
law 2532
refl 2288
law 2534
subst 2531 2288 5 2533 2535
subst 2530 5 2288 2536 423
+ 51 13
= 1 2529
+ 51 17
+ 2540 5
= 2541 1
+ 51 18
= 2543 202
= 25 42
spec 15 5 423
spec 2545 1 2546
refl 2316
law 2548
subst 2544 8 13 2547 2549
+ 2540 1
+ 51 25
= 2551 2552
spec 2318 5 2319
spec 2553 1 2554
subst 2542 2316 2538 2550 2555
= 2529 13
spec 2545 51 2546
+ 17 51
= 1 2559
= 2559 1
s 2366
= 2562 179
refl 2289
law 2564
subst 2563 2288 5 2533 2565
addS 5 0
law 2567
subst 2561 2289 6 2566 2568
refl 2283
law 2570
subst 2560 2283 6 2569 2571
subst 2070 2283 2254 2558 2572
refl 7
law 2574
subst 2557 6 2254 2573 2575
subst 2530 2315 2538 2556 2576
subst 2539 7 2538 2577 2575
+ 5 202
+ 17 2254
= 2580 1
+ 17 202
= 2582 2552
+ 107 8
+ 5 108
= 2584 2585
all 2586
spec 34 5 423
spec 2587 51 2588
spec 2583 1 2589
subst 2581 2316 2538 2550 2590
= 2527 25
refl 2513
law 2593
subst 2592 179 202 2302 2594
subst 2528 2579 2538 2591 2595
subst 2528 2538 7 2578 2596
subst 2528 7 2288 2537 2597
mp 2514 2526 2598
mp 2464 2512 2599
mp 89 423 2600
intro 2601
gen 2602
mp 165 423 2603
intro 2604
dne 2605
intro 2606
gen 2607
mp 168 2510 2608
intro 2609
spec 1043 1 423
+ 214 5
= 2612 179
= 1 130
refl 25
law 2615
subst 2614 25 5 423 2616
subst 277 5 25 2617 1765
= 2612 1
+ 51 42
s 25
s 130
= 1 2622
= 2622 1
+ 42 51
+ 5 107
+ 2626 51
= 2627 1
+ 1 2540
= 2579 2316
spec 34 1 423
spec 33 51 2631
spec 2630 17 2632
+ 1 2559
+ 5 2325
= 2635 8
= 108 2247
spec 15 17 423
spec 2637 51 2638
refl 2634
law 2640
subst 2636 2559 2540 2639 2641
+ 2626 1
= 2643 2585
spec 23 1 423
spec 22 17 2645
spec 2644 51 2646
subst 2628 2634 2629 2642 2647
subst 2628 2629 2620 2633 2648
s 42
= 1 2627
+ 42 0
s 2652
+ 2626 0
s 2654
= 2655 179
add0 42
law 2657
refl 2653
law 2659
subst 2656 2652 42 2658 2660
addS 42 0
law 2662
subst 2628 2653 2650 2661 2663
refl 2625
law 2665
subst 2651 2625 2650 2664 2666
= 2622 179
spec 2637 1 2638
refl 2621
law 2670
subst 2668 25 42 2669 2671
subst 2624 2650 2625 2667 2672
subst 2624 2625 2620 2649 2673
subst 2623 2621 2620 2674 2671
+ 2308 5
= 2676 1
+ 51 130
= 2678 202
refl 2552
law 2680
subst 2679 25 42 2669 2681
= 2309 2257
spec 2318 17 2319
spec 2683 1 2684
subst 2677 2552 2620 2682 2685
= 2612 13
= 214 1
= 1 2325
= 2325 1
= 2331 179
refl 2562
law 2692
subst 2691 2366 17 2368 2693
addS 17 0
law 2695
subst 2690 2562 154 2694 2696
refl 2559
law 2698
subst 2689 2559 154 2697 2699
subst 2688 2559 2540 2639 2700
refl 155
law 2702
subst 2687 154 2540 2701 2703
subst 2619 2551 2620 2686 2704
subst 2619 2620 2621 2675 2705
subst 2613 25 5 2618 2706
mp 156 2611 2707
intro 2708
mp 1045 423 2709
intro 2710
gen 2711
mp 102 423 2712
intro 2713
dne 2714
intro 2715
gen 2716
gen 2717
mp 162 2610 2718
intro 2719
* 309 107
+ 2721 1
= 2722 141
imp 2723 89
all 2724
imp 2725 89
* 536 122
+ 2727 1
= 2728 2721
imp 2729 89
all 2730
imp 2731 89
* 5 107
+ 2733 655
+ 2721 2734
= 2735 141
spec 2730 2734 423
* 17 122
+ 2738 64
+ 2727 2739
= 2740 1210
+ 309 5
+ 536 17
= 1 2743
refl 2742
law 2745
subst 2744 2742 122 423 2746
subst 1175 122 2742 2747 1177
* 2743 5
+ 2738 2749
+ 2727 2750
* 2743 1
= 2751 2752
= 1 2258
refl 108
law 2755
subst 2754 108 17 423 2756
subst 252 17 108 2757 1811
= 2751 1
* 107 309
+ 2733 2760
+ 1239 2761
+ 64 2762
* 2742 108
* 2743 2258
= 1 2765
= 2765 1
+ 5 309
* 2768 2247
+ 17 536
+ 5 122
* 2770 2771
= 2772 1
+ 64 2733
+ 1239 2760
+ 2774 2775
* 5 17
+ 2777 2738
* 5 536
* 122 536
+ 2779 2780
+ 2778 2781
= 2782 1
+ 2733 2775
+ 64 2784
+ 2738 2781
+ 2777 2786
+ 2777 1
= 2787 2788
+ 2779 1
+ 2738 2790
+ 2738 1
+ 2779 2792
= 2791 2793
+ 2760 8
+ 2760 1
+ 5 2796
= 2795 2797
all 2798
spec 34 2733 423
spec 2799 1239 2800
spec 2794 2760 2801
refl 2785
law 2803
subst 2789 2784 2762 2802 2804
+ 2778 1
+ 2777 2792
= 2806 2807
* 17 107
+ 2809 5
+ 2810 1
+ 2809 8
= 2811 2812
all 2813
spec 23 64 423
spec 2814 2733 2815
spec 2808 2775 2816
subst 2783 2785 2763 2805 2817
* 5 2247
* 309 2247
+ 2819 2820
* 17 2771
* 536 2771
+ 2822 2823
= 2824 1
+ 2774 2820
+ 2778 2823
= 2827 2806
= 2823 1
+ 1693 2721
+ 722 2727
= 2831 1
+ 1239 2721
+ 2779 2727
= 2834 2790
* 536 1
* 1 536
= 2836 2837
spec 66 309 423
spec 2838 107 2839
refl 2833
law 2841
subst 2835 2721 2760 2840 2842
+ 1 2727
= 2831 2844
spec 2838 1 2839
refl 2830
law 2847
subst 2845 1693 1239 2846 2848
subst 2832 2833 2775 2843 2849
* 536 8
+ 722 2836
= 2851 2852
* 707 8
* 707 1
+ 750 2855
= 2854 2856
all 2857
spec 74 309 423
spec 2858 1 2859
spec 2853 107 2860
subst 2829 2830 2775 2850 2861
refl 2826
law 2863
subst 2828 2820 2775 2862 2864
+ 1 2823
= 2824 2866
= 2822 1
+ 59 2733
+ 69 2738
+ 1 2738
= 2870 2871
* 1 17
= 70 2873
spec 66 5 423
spec 2874 1 2875
refl 2869
law 2877
subst 2872 59 64 2876 2878
* 107 8
+ 143 258
= 2880 2881
all 2882
spec 74 5 423
spec 2883 1 2884
spec 72 107 2885
subst 2868 2869 2774 2879 2886
refl 2821
law 2888
subst 2867 2819 2774 2887 2889
subst 2825 2826 2776 2865 2890
* 2770 1
+ 70 2836
= 2892 2893
* 130 1
+ 258 59
= 2895 2896
all 2897
spec 80 5 423
spec 2898 309 2899
spec 2894 2247 2900
subst 2773 2821 2776 2891 2901
subst 2773 2776 2763 2818 2902
* 2768 108
* 2770 2258
= 2905 2892
refl 2904
law 2907
subst 2906 108 2247 2263 2908
* 1 2258
= 2765 2910
+ 1 536
= 1029 2912
spec 15 309 423
spec 2913 5 2914
refl 2764
law 2916
subst 2911 2742 2768 2915 2917
subst 2767 2904 2769 2909 2918
subst 2767 2769 2763 2903 2919
subst 2766 2764 2763 2920 2917
+ 1239 2733
+ 64 2922
+ 2760 2923
+ 2779 2738
+ 2777 2925
+ 2780 2926
= 2927 1
+ 2760 2922
+ 64 2929
+ 2780 2925
+ 2777 2931
= 2932 2788
= 2931 1
+ 2760 2733
+ 1239 2935
+ 2780 2738
+ 2779 2937
= 2938 2790
+ 2780 1
+ 1 2780
= 2940 2941
spec 15 2760 423
spec 2942 2733 2943
refl 2936
law 2945
subst 2939 2935 2761 2944 2946
+ 2780 2790
+ 2779 2940
= 2948 2949
* 309 707
+ 2951 8
+ 2951 1
+ 5 2953
= 2952 2954
all 2955
spec 34 2760 423
spec 2956 1239 2957
spec 2950 2733 2958
subst 2934 2936 2762 2947 2959
refl 2930
law 2961
subst 2933 2929 2762 2960 2962
+ 2780 2788
+ 2777 2940
= 2964 2965
spec 2956 64 2957
spec 2966 2922 2967
subst 2928 2930 2763 2963 2968
* 2742 1
+ 2733 2970
+ 2760 2971
+ 2780 2750
= 2973 2940
= 2750 1
+ 64 1239
+ 2733 2976
+ 2777 2779
+ 2738 2978
= 2979 1
+ 2733 1239
+ 64 2981
+ 2738 2779
+ 2777 2983
= 2984 2788
= 2792 2871
spec 15 2733 423
spec 2986 1239 2987
refl 2982
law 2989
subst 2985 2981 2922 2988 2990
+ 2738 2788
= 2992 2807
spec 2799 64 2800
spec 2993 1239 2994
subst 2980 2982 2923 2991 2995
= 2750 2792
= 2749 1
* 2768 1
* 2770 5
= 3000 1
+ 59 1693
+ 69 722
= 3003 1
+ 64 1693
+ 2777 722
= 3006 2788
refl 3005
law 3008
subst 3007 1693 1239 2846 3009
+ 1 722
= 3003 3011
refl 3002
law 3013
subst 3012 59 64 2876 3014
subst 3004 3005 2976 3010 3015
spec 2894 1 2900
subst 3001 3002 2976 3016 3017
= 2749 64
refl 2970
law 3020
subst 3019 2742 2768 2915 3021
subst 2998 2999 2976 3018 3022
refl 2971
law 3024
subst 2997 2970 2976 3023 3025
subst 2975 2977 2923 2996 3026
refl 2972
law 3028
subst 2974 2971 2923 3027 3029
+ 1 2750
= 2751 3031
+ 2721 2971
refl 3033
law 3034
subst 3032 2721 2760 2840 3035
subst 2759 2972 2924 3030 3036
subst 2759 2924 2763 2969 3037
subst 2759 2763 2764 2921 3038
subst 2753 108 17 2758 3039
subst 2741 2742 122 2748 3040
mp 2736 2737 3041
intro 3042
mp 2732 423 3043
intro 3044
gen 3045
mp 111 423 3046
intro 3047
dne 3048
mp 2726 423 3049
intro 3050
gen 3051
mp 126 423 3052
intro 3053
dne 3054
intro 3055
intro 3056
gen 3057
gen 3058
gen 3059
gen 3060
mp 153 2720 3061
intro 3062
+ 309 107
+ 3064 1
= 3065 128
imp 3066 89
all 3067
imp 3068 89
+ 536 122
+ 3070 1
= 3071 3064
imp 3072 89
all 3073
imp 3074 89
+ 3064 8
= 3076 128
spec 3073 8 423
+ 3070 18
= 3079 2247
+ 2743 1
= 3079 3081
= 3079 1
+ 107 309
+ 5 3084
+ 1 3085
+ 2742 108
+ 2743 2258
= 1 3088
= 3088 1
+ 2768 2247
+ 2770 2771
= 3092 1
+ 1 3084
+ 5 3094
spec 2587 1 2588
spec 32 3084 3096
+ 309 2247
+ 5 3098
+ 536 2771
+ 17 3100
= 3101 25
= 3100 1
+ 1 3064
+ 5 3070
= 3105 8
spec 2913 107 2914
refl 3104
law 3108
subst 3106 3064 3084 3107 3109
+ 536 8
+ 5 1029
= 3111 3112
+ 707 8
+ 707 1
+ 5 3115
= 3114 3116
all 3117
spec 34 309 423
spec 3118 1 3119
spec 3113 107 3120
subst 3103 3104 3094 3110 3121
refl 3099
law 3123
subst 3102 3098 3094 3122 3124
+ 2770 1
+ 17 1029
= 3126 3127
+ 130 1
= 3129 2584
all 3130
spec 23 5 423
spec 3131 309 3132
spec 3128 2247 3133
subst 3093 3099 3095 3125 3134
subst 3093 3095 3086 3097 3135
+ 2768 108
+ 2770 2258
= 3138 3126
refl 3137
law 3140
subst 3139 108 2247 2263 3141
+ 1 2258
= 3088 3143
refl 3087
law 3145
subst 3144 2742 2768 2915 3146
subst 3090 3137 3091 3142 3147
subst 3090 3091 3086 3136 3148
subst 3089 3087 3086 3149 3146
+ 3084 13
+ 122 536
+ 5 17
+ 3152 3153
= 3154 1
+ 1 2768
+ 107 3156
+ 5 2770
+ 122 3158
= 3159 1
+ 107 2768
+ 1 3161
+ 122 2770
+ 5 3163
= 3164 8
+ 122 25
+ 17 123
= 3166 3167
spec 2273 5 2274
spec 3168 309 3169
refl 3162
law 3171
subst 3165 3161 3085 3170 3172
+ 122 8
+ 5 123
= 3174 3175
spec 2273 1 2274
spec 3176 2768 3177
subst 3160 3162 3086 3173 3178
+ 309 13
+ 107 3180
+ 536 3153
+ 122 3182
= 3183 123
= 3182 1
+ 1 2742
+ 5 2743
= 3187 8
refl 3186
law 3189
subst 3188 2742 2768 2915 3190
spec 3113 5 3120
subst 3185 3186 3156 3191 3192
refl 3181
law 3194
subst 3184 3180 3156 3193 3195
+ 3152 1
+ 122 1029
= 3197 3198
+ 2742 1
= 3200 2270
all 3201
spec 23 107 423
spec 3202 309 3203
spec 3199 13 3204
subst 3155 3181 3157 3196 3205
subst 3155 3157 3086 3179 3206
+ 3084 8
+ 3152 18
= 3209 3197
refl 3208
law 3211
subst 3210 8 13 2547 3212
+ 1 18
= 3079 3214
refl 3076
law 3216
subst 3215 3064 3084 3107 3217
subst 3083 3208 3151 3213 3218
subst 3083 3151 3086 3207 3219
subst 3083 3086 3087 3150 3220
subst 3082 108 17 2758 3221
subst 3080 2742 122 2748 3222
mp 3077 3078 3223
intro 3224
mp 3075 423 3225
intro 3226
gen 3227
mp 111 423 3228
intro 3229
dne 3230
mp 3069 423 3231
intro 3232
gen 3233
mp 126 423 3234
intro 3235
dne 3236
intro 3237
intro 3238
gen 3239
gen 3240
gen 3241
gen 3242
mp 140 3063 3243
intro 3244
= 123 17
imp 3246 89
all 3247
imp 3248 89
= 3174 17
spec 1026 8 423
+ 309 18
= 3252 1
= 3252 13
+ 309 17
= 1 3255
refl 2258
law 3257
subst 3256 2258 107 423 3258
refl 107
law 3260
subst 1662 107 2258 3259 3261
+ 1 2771
+ 2258 1
+ 3255 5
= 1 3265
= 3265 1
+ 2771 1
+ 17 309
+ 3269 5
= 3270 1
+ 5 1161
spec 32 122 3096
+ 17 2742
= 3274 25
= 1024 1164
spec 15 122 423
spec 3276 1 3277
refl 3175
law 3279
subst 3275 123 1161 3278 3280
+ 3269 1
+ 17 1024
= 3282 3283
spec 3131 122 3132
spec 3284 1 3285
subst 3271 3175 3272 3281 3286
subst 3271 3272 3263 3273 3287
= 3265 13
spec 3276 5 3277
refl 3264
law 3291
subst 3289 2258 2771 3290 3292
subst 3267 3268 3263 3288 3293
subst 3266 3264 3263 3294 3292
+ 122 13
+ 309 3153
= 3297 1
+ 5 3255
= 3299 8
refl 3143
law 3301
subst 3300 2258 2771 3290 3302
all 3113
spec 34 122 423
spec 3304 1 3305
spec 2272 5 3306
subst 3298 3143 3263 3303 3307
= 3252 1024
refl 3174
law 3310
subst 3309 8 13 2547 3311
subst 3253 3296 3263 3308 3312
subst 3253 3263 3264 3295 3313
subst 3254 2258 107 3262 3314
subst 3253 108 17 2758 3315
mp 3250 3251 3316
intro 3317
mp 1028 423 3318
intro 3319
gen 3320
mp 111 423 3321
intro 3322
dne 3323
mp 3249 423 3324
intro 3325
gen 3326
mp 111 423 3327
intro 3328
dne 3329
intro 3330
intro 3331
gen 3332
gen 3333
gen 3334
mp 121 3245 3335
intro 3336
= 2288 1
spec 101 0 423
= 2366 1
subst 3340 5 1 423 2533
mp 3338 3339 3341
intro 3342
intro 3343
gen 3344
gen 3345
mp 106 3337 3346
intro 3347
spec 95 1 423
spec 3 1 423
mp 3 3349 3350
intro 3351
gen 3352
mp 98 3348 3353
intro 3354
= 2286 1
spec 90 0 423
mp 3356 3357 2292
intro 3358
gen 3359
mp 93 3355 3360
intro 3361
* 69 179
* 5 179
* 17 3364
= 3363 3365
imp 84 3366
all 3367
* 59 0
* 1 0
* 5 3370
= 3369 3371
ind 84
* 69 0
= 3374 1
* 5 0
* 17 0
= 3377 70
= 1 3376
mul0 1
law 3380
refl 3370
law 3382
subst 3379 3370 0 3381 3383
refl 3376
law 3385
subst 3378 0 3370 3384 3386
= 1 3377
mul0 5
law 3389
subst 3388 3376 0 3390 3386
subst 868 3376 3371 3387 3391
mul0 59
law 3393
subst 3375 0 3371 3392 3394
mp 3372 3373 3395
* 1684 6
= 3397 1
+ 82 69
* 1684 5
+ 3400 1684
= 3401 1
+ 83 69
* 107 69
+ 3404 1684
= 3405 1
+ 59 5
* 17 3407
+ 69 17
* 107 3409
= 3410 258
* 17 6
= 1 3412
mulS 5 1
law 3414
refl 3364
law 3416
subst 3413 3364 3407 3415 3417
refl 3408
law 3419
subst 3411 3407 3364 3418 3420
= 1 3410
* 107 237
+ 3404 258
= 3423 3424
* 122 8
+ 345 655
= 3426 3427
all 3428
spec 74 17 423
spec 3429 59 3430
spec 3425 5 3431
subst 3422 3408 3403 3432 3420
subst 3406 3408 3365 3421 3433
+ 1 1684
= 3401 3435
refl 3399
law 3437
subst 3436 82 83 423 3438
subst 3402 3403 3365 3434 3439
mulS 69 1
law 3441
subst 3398 3399 3365 3440 3442
intro 3443
gen 3444
mp 3368 3396 3445
gen 3446
gen 3447
mp 87 3362 3448
intro 3449
+ 107 17
* 3451 5
= 3452 1
* 1 18
* 5 3451
= 3455 1
+ 2873 64
+ 2733 2777
= 3458 1
+ 70 64
+ 143 2777
= 3461 1842
spec 66 1 423
spec 65 5 3463
refl 3460
law 3465
subst 3462 64 59 3464 3466
+ 1 2777
= 3458 3468
spec 65 17 3463
refl 3457
law 3471
subst 3469 2873 70 3470 3472
subst 3459 3460 77 3467 3473
* 5 108
+ 2733 59
= 3475 3476
spec 74 1 423
spec 73 17 3478
spec 3477 5 3479
subst 3456 3457 77 3474 3480
* 3451 1
* 1 3451
= 3482 3483
spec 66 18 423
spec 3484 1 3485
subst 3453 3454 77 3481 3486
gen 3487
gen 3488
gen 3489
mp 81 3450 3490
intro 3491
* 17 2513
* 17 179
+ 69 3494
= 3493 3495
imp 72 3496
all 3497
* 5 2286
+ 59 3376
= 3499 3500
ind 72
* 17 2288
= 3503 1
= 69 1
+ 59 0
+ 69 0
= 3507 237
refl 3506
law 3509
subst 3508 0 3376 3391 3510
= 1 3507
add0 59
law 3513
subst 3512 3506 59 3514 3510
subst 3505 3506 3500 3511 3515
= 3503 70
refl 3499
law 3518
subst 3517 2286 1 2292 3519
subst 3504 59 3500 3516 3520
mp 3501 3502 3521
* 107 2527
= 3523 1
* 17 9
s 18
* 107 3526
= 3527 1
+ 68 17
* 107 18
+ 3530 107
= 3531 1
+ 71 17
+ 1684 143
+ 3534 107
= 3535 1
+ 70 17
+ 69 3537
+ 143 107
+ 1684 3539
= 3540 1685
* 107 6
= 1 3542
mulS 17 1
law 3544
refl 3494
law 3546
subst 3543 3494 3537 3545 3547
refl 3538
law 3549
subst 3541 3537 3494 3548 3550
+ 3534 1
+ 1684 1842
= 3552 3553
+ 335 5
+ 3555 1
+ 335 8
= 3556 3557
all 3558
spec 23 69 423
spec 3559 70 3560
spec 3554 17 3561
subst 3536 3538 3495 3551 3562
= 3531 2247
refl 3529
law 3565
subst 3564 68 71 423 3566
subst 3532 3533 3495 3563 3567
mulS 17 8
law 3569
subst 3528 3529 3495 3568 3570
= 3523 258
addS 5 1
law 3573
refl 3493
law 3575
subst 3572 2513 9 3574 3576
subst 3524 3525 3495 3571 3577
intro 3578
gen 3579
mp 3498 3522 3580
gen 3581
gen 3582
mp 75 3492 3583
intro 3584
* 179 5
= 3364 3586
imp 65 3587
all 3588
= 3370 48
ind 65
= 3376 1
* 0 5
= 1 3593
spec 49 1 423
refl 48
law 3596
subst 3594 48 0 3595 3597
subst 3592 0 48 3598 3381
mp 3590 3591 3599
= 3412 1
= 3409 1
+ 64 5
* 6 17
= 1 3604
spec 62 1 423
spec 61 5 3606
refl 3586
law 3608
subst 3605 3586 3603 3607 3609
= 3409 42
refl 3407
law 3612
subst 3611 59 64 423 3613
subst 3602 3603 3586 3610 3614
subst 3601 3407 3586 3615 3415
intro 3616
gen 3617
mp 3589 3600 3618
gen 3619
mp 67 3585 3620
intro 3621
* 6 179
+ 3364 179
= 3623 3624
imp 61 3625
all 3626
+ 3370 0
= 2001 3628
ind 61
= 2005 1
+ 3376 0
= 1 3632
add0 3370
law 3634
refl 3628
law 3636
subst 3633 3628 3370 3635 3637
subst 868 3370 3628 3638 3384
subst 3631 0 3628 3639 2009
mp 3629 3630 3640
* 154 6
= 3642 1
+ 1062 154
= 3644 1
+ 60 6
+ 69 5
+ 3647 154
= 3648 1
+ 60 5
s 3650
+ 3647 17
s 3652
= 3653 1
+ 3407 1
s 3655
+ 3409 5
s 3657
= 3658 1
+ 3407 179
+ 3409 6
= 3661 2515
refl 3660
law 3663
subst 3662 3407 3364 3418 3664
= 1 3661
addS 3407 1
law 3667
subst 3666 3660 3656 3668 3664
subst 3659 3660 3624 3665 3669
= 3653 179
+ 3647 1
+ 237 5
= 3672 3673
+ 1684 5
+ 3675 1
+ 1685 5
= 3676 3677
all 3678
spec 29 59 423
spec 3679 1 3680
spec 3674 5 3681
refl 3651
law 3683
subst 3671 3650 3655 3682 3684
subst 3654 3656 3624 3670 3685
addS 60 5
law 3687
subst 3649 3651 3624 3686 3688
= 3644 2519
subst 3690 58 60 423 2140
subst 3645 3646 3624 3689 3691
mulS 6 1
law 3693
subst 3643 2138 3624 3692 3694
intro 3695
gen 3696
mp 3627 3641 3697
gen 3698
mp 63 3622 3699
intro 3700
* 51 179
= 3702 179
imp 56 3703
all 3704
* 51 0
= 3706 0
ind 56
mul0 51
law 3709
mp 3707 3708 3710
* 51 6
= 3712 1
+ 55 51
* 51 5
+ 3715 51
= 3716 1
+ 55 0
s 3718
+ 3715 0
s 3720
= 3721 1
s 55
s 3715
= 3724 179
refl 3723
law 3726
subst 3725 55 1 423 3727
= 3721 179
add0 55
law 3730
refl 3719
law 3732
subst 3729 3718 55 3731 3733
subst 3722 3723 179 3728 3734
addS 55 0
law 3736
subst 3717 3719 179 3735 3737
mulS 51 1
law 3739
subst 3713 3714 179 3738 3740
intro 3741
gen 3742
mp 3705 3711 3743
mp 57 3701 3744
intro 3745
* 5 51
= 3747 1
+ 3370 1
+ 3376 5
= 3750 1
= 3750 13
refl 3749
law 3753
subst 3752 3370 0 3381 3754
subst 3751 2 1 3350 3755
mulS 1 0
law 3757
subst 3748 3749 1 3756 3758
gen 3759
mp 54 3746 3760
intro 3761
* 0 179
= 3763 0
imp 49 3764
all 3765
* 0 0
= 3767 0
ind 49
mul0 0
law 3770
mp 3768 3769 3771
* 0 6
= 3773 1
+ 48 0
+ 3593 0
= 3776 1
add0 48
law 3778
subst 3777 48 0 423 3779
mulS 0 1
law 3781
subst 3774 3775 0 3780 3782
intro 3783
gen 3784
mp 3766 3772 3785
mp 50 3762 3786
intro 3787
= 108 25
imp 3789 664
= 123 8
imp 3791 756
all 3792
spec 40 17 423
spec 3793 5 3794
spec 3790 1 3795
= 130 1
= 2626 1
spec 14 5 2281
subst 3798 13 8 3799 423
subst 3797 42 8 3800 2669
mp 36 3796 3801
intro 3802
gen 3803
gen 3804
gen 3805
mp 47 3788 3806
intro 3807
+ 17 179
= 3809 2513
imp 3810 37
imp 38 3811
all 3812
= 2288 2286
imp 3814 99
ind 38
subst 3340 2286 1 2292 423
subst 352 2288 1 3817 2536
intro 3818
mp 3815 3816 3819
= 2621 9
inj 25 8
law 3822
+ 107 6
= 3824 1
subst 3825 2513 9 3574 423
= 1 3824
addS 17 1
law 3828
refl 3809
law 3830
subst 3827 3809 2621 3829 3831
subst 2624 3809 9 3826 3832
mp 3821 3823 3833
mp 36 423 3834
intro 3835
intro 3836
gen 3837
mp 3813 3820 3838
gen 3839
gen 3840
mp 41 3808 3841
intro 3842
+ 107 18
= 3844 1
+ 3451 5
= 3846 1
+ 3153 1
+ 17 107
+ 3849 1
+ 17 108
= 3850 3851
spec 3131 17 3132
spec 3852 1 3853
= 3846 13
spec 2637 5 2638
refl 19
law 3857
subst 3855 18 3153 3856 3858
subst 3847 3848 31 3854 3859
= 1 3846
+ 3451 1
+ 107 25
= 3862 3863
= 3264 3174
all 3865
spec 23 17 423
spec 3866 5 3867
spec 3864 1 3868
subst 3861 19 20 3869 3858
subst 3845 19 31 3860 3870
gen 3871
gen 3872
gen 3873
mp 35 3843 3874
intro 3875
+ 17 13
+ 130 17
= 1 3878
spec 3866 1 3867
spec 3130 5 3880
refl 26
law 3882
subst 3879 26 3877 3881 3883
= 3844 108
refl 20
law 3886
subst 3885 8 13 2547 3887
subst 3845 3877 26 3884 3888
subst 3847 20 26 3889 3869
gen 3890
gen 3891
gen 3892
mp 30 3876 3893
intro 3894
+ 18 179
+ 17 2513
= 3896 3897
imp 21 3898
all 3899
+ 8 0
+ 5 2286
= 3901 3902
ind 21
+ 18 0
= 3905 1
= 18 25
= 1 2288
refl 2286
law 3909
subst 3908 2286 1 2292 3910
refl 8
law 3912
subst 3907 1 2286 3911 3913
add0 8
law 3915
subst 3906 8 3902 3914 3916
mp 3903 3904 3917
+ 3451 6
= 3919 1
s 19
s 3846
= 3922 1
s 20
s 3844
= 3925 1
+ 17 9
+ 107 3526
= 3928 108
= 1 2527
subst 3930 2513 9 3574 2594
refl 3927
law 3932
subst 3929 9 2513 3931 3933
= 1 3928
addS 17 8
law 3936
subst 3935 3927 3924 3937 3933
subst 3926 3927 3897 3934 3938
= 3922 179
refl 3921
law 3941
subst 3940 19 20 423 3942
subst 3923 3924 3897 3939 3943
addS 18 1
law 3945
subst 3920 3921 3897 3944 3946
intro 3947
gen 3948
mp 3900 3918 3949
gen 3950
gen 3951
mp 24 3895 3952
intro 3953
+ 179 5
= 2513 3955
imp 14 3956
all 3957
= 2286 2
ind 14
+ 0 5
= 1 3961
refl 2
law 3963
subst 3962 2 1 3350 3964
subst 3338 1 2 3965 2292
mp 3959 3960 3966
= 3526 1
s 13
+ 6 17
= 1 3970
spec 11 1 423
spec 10 5 3972
refl 3955
law 3974
subst 3971 3955 3969 3973 3975
= 3526 179
refl 9
law 3978
subst 3977 8 13 423 3979
subst 3968 3969 3955 3976 3980
subst 2528 9 3955 3981 3574
intro 3982
gen 3983
mp 3958 3967 3984
gen 3985
mp 16 3954 3986
intro 3987
+ 6 179
s 2513
= 3989 3990
imp 10 3991
all 3992
+ 179 0
= 3994 2287
ind 10
+ 6 0
= 3997 1
subst 2466 1 2286 3911 2489
add0 179
law 4000
subst 3998 179 2287 3999 4001
mp 3995 3996 4002
+ 154 6
= 4004 1
s 7
s 2529
= 4007 1
s 9
s 3526
= 4010 179
refl 4009
law 4012
subst 4011 9 2513 3931 4013
= 4007 179
refl 4006
law 4016
subst 4015 7 9 423 4017
subst 4008 4009 3990 4014 4018
addS 6 1
law 4020
subst 4005 4006 3990 4019 4021
intro 4022
gen 4023
mp 3993 4003 4024
gen 4025
mp 12 3988 4026
intro 4027
+ 0 179
= 4029 179
imp 3 4030
all 4031
+ 0 0
= 4033 0
ind 3
add0 0
law 4036
mp 4034 4035 4037
+ 0 6
= 4039 1
s 2
s 3961
= 4042 179
refl 4041
law 4044
subst 4043 2 1 423 4045
addS 0 1
law 4047
subst 4040 4041 179 4046 4048
intro 4049
gen 4050
mp 4032 4038 4051
mp 4 4028 4052"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n2 = (Nat.succ 0)))) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n2 = (Nat.succ 0))))))))) :=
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
