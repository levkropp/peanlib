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
v n12
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n9
s 72
+ 73 3
v n10
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n6
= 104 0
v n5
= 106 0
imp 105 107
+ 1 3
v n7
= 109 110
imp 111 9
all 112
imp 113 9
v n8
= 31 115
imp 116 9
all 117
imp 118 9
* 110 104
+ 120 3
v n15
= 121 122
imp 123 9
imp 119 124
imp 125 9
imp 126 9
all 127
imp 128 9
imp 114 129
imp 130 9
imp 108 131
imp 132 9
= 39 0
imp 105 134
* 110 106
+ 136 3
v n14
= 137 138
imp 139 9
imp 119 140
imp 141 9
imp 142 9
all 143
imp 144 9
imp 114 145
imp 146 9
imp 135 147
imp 148 9
= 32 0
imp 105 150
* 110 39
+ 152 3
= 153 25
imp 154 9
imp 119 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 114 160
imp 161 9
imp 151 162
imp 163 9
= 2 0
= 13 106
imp 165 166
= 109 2
imp 168 9
all 169
imp 170 9
s 32
+ 172 3
= 173 2
imp 174 9
all 175
imp 176 9
* 2 3
+ 178 32
= 179 104
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 171 186
imp 187 9
imp 167 188
imp 189 9
= 5 39
imp 165 191
= 24 2
imp 193 9
all 194
imp 195 9
+ 178 13
= 197 106
imp 198 9
all 199
imp 200 9
imp 201 9
imp 196 202
imp 203 9
imp 171 204
imp 205 9
imp 192 206
imp 207 9
= 3 32
imp 165 209
= 31 2
imp 211 9
all 212
imp 213 9
+ 178 5
= 215 39
imp 216 9
all 217
imp 218 9
imp 219 9
imp 214 220
imp 221 9
imp 171 222
imp 223 9
imp 210 224
imp 225 9
* 0 5
= 3 227
imp 107 228
* 0 13
= 3 230
imp 134 231
imp 107 9
imp 134 9
= 13 0
= 5 0
= 3 0
imp 236 237
imp 235 238
imp 234 239
imp 233 240
= 5 1
imp 242 237
imp 235 243
imp 234 244
imp 233 245
= 13 1
imp 247 238
imp 234 248
imp 233 249
= 3 1
imp 242 251
imp 247 252
imp 234 253
imp 233 254
imp 255 9
imp 250 256
imp 257 9
imp 258 9
imp 246 259
imp 260 9
imp 261 9
imp 241 262
imp 263 9
imp 264 9
imp 232 265
imp 266 9
imp 267 9
imp 229 268
imp 269 9
imp 226 270
imp 208 271
imp 190 272
imp 164 273
imp 149 274
imp 133 275
imp 103 276
all 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
= 121 138
imp 286 9
imp 119 287
imp 288 9
imp 289 9
all 290
imp 291 9
imp 114 292
imp 293 9
imp 108 294
imp 295 9
v n13
= 137 297
imp 298 9
imp 119 299
imp 300 9
imp 301 9
all 302
imp 303 9
imp 114 304
imp 305 9
imp 135 306
imp 307 9
v n11
= 153 309
imp 310 9
imp 119 311
imp 312 9
imp 313 9
all 314
imp 315 9
imp 114 316
imp 317 9
imp 151 318
imp 319 9
imp 320 273
imp 308 321
imp 296 322
imp 103 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
= 121 25
imp 333 9
imp 119 334
imp 335 9
imp 336 9
all 337
imp 338 9
imp 114 339
imp 340 9
imp 108 341
imp 342 9
= 153 75
imp 344 9
imp 119 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 114 350
imp 351 9
imp 151 352
imp 353 9
imp 354 273
imp 308 355
imp 343 356
imp 103 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
= 137 309
imp 367 9
imp 119 368
imp 369 9
imp 370 9
all 371
imp 372 9
imp 114 373
imp 374 9
imp 135 375
imp 376 9
= 153 72
imp 378 9
imp 119 379
imp 380 9
imp 381 9
all 382
imp 383 9
imp 114 384
imp 385 9
imp 151 386
imp 387 9
imp 388 273
imp 377 389
imp 133 390
imp 103 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
= 5 3
imp 400 401
imp 366 402
imp 332 403
imp 285 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411"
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
imp 173 108
all 216
all 217
+ 51 1
= 219 5
imp 220 89
all 221
imp 222 89
imp 223 197
all 224
= 219 6
imp 226 89
all 227
imp 228 89
all 229
s 112
= 7 231
imp 232 89
all 233
imp 234 89
* 231 1
+ 236 5
= 237 17
imp 238 89
all 239
imp 240 89
imp 241 89
imp 235 242
imp 243 89
imp 244 89
all 245
imp 246 89
all 247
all 248
= 7 112
imp 250 89
all 251
imp 252 89
+ 69 1
= 254 112
imp 255 89
imp 253 256
imp 257 89
imp 258 89
all 259
imp 260 89
imp 261 89
all 262
imp 263 89
imp 223 264
all 265
all 266
= 17 0
= 5 0
imp 268 269
= 219 112
imp 271 89
all 272
imp 273 89
= 7 127
imp 275 89
all 276
imp 277 89
* 112 17
+ 279 1
= 280 127
imp 281 89
imp 278 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 274 287
imp 288 89
imp 270 289
imp 290 89
imp 258 291
all 292
all 293
all 294
all 295
imp 269 191
= 219 17
imp 298 89
all 299
imp 300 89
imp 301 261
imp 302 89
imp 297 303
imp 304 89
imp 305 89
all 306
imp 307 89
all 308
all 309
= 1 112
imp 268 311
* 112 1
+ 313 5
= 314 127
imp 315 89
all 316
imp 317 89
imp 318 89
imp 253 319
imp 320 89
imp 274 321
imp 322 89
imp 312 323
imp 324 89
imp 258 325
all 326
all 327
all 328
all 329
= 1 17
imp 269 331
= 7 17
imp 333 89
all 334
imp 335 89
+ 70 5
= 337 112
imp 338 89
all 339
imp 340 89
imp 341 89
imp 336 342
imp 343 89
imp 301 344
imp 345 89
imp 332 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
imp 200 336
all 354
all 355
s 127
+ 357 1
v n5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 357 5
+ 365 112
= 366 359
* 357 1
+ 368 17
= 369 359
imp 370 204
imp 367 371
imp 364 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 231 1
= 380 359
imp 381 89
all 382
imp 383 89
* 127 112
+ 385 17
= 386 359
imp 387 89
imp 384 388
imp 389 89
= 7 359
imp 391 89
all 392
imp 393 89
* 127 5
+ 395 1
= 396 359
imp 397 89
imp 394 398
imp 399 89
= 112 5
= 17 1
imp 402 89
imp 401 403
imp 404 89
imp 400 405
imp 390 406
all 407
all 408
all 409
all 410
all 411
all 412
imp 325 258
imp 291 414
imp 274 415
all 416
all 417
all 418
all 419
imp 325 255
imp 291 421
all 422
all 423
all 424
all 425
= 358 112
imp 427 89
all 428
imp 429 89
s 146
+ 431 1
= 432 148
imp 433 89
all 434
imp 435 89
imp 108 436
imp 301 437
imp 430 438
all 439
all 440
all 441
all 442
all 256
imp 444 89
imp 305 445
all 446
all 447
all 448
s 51
+ 450 1
* 51 5
s 452
= 451 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 51
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
= 169 0
imp 467 89
all 468
imp 469 89
* 168 112
s 471
= 7 472
imp 473 89
all 474
imp 475 89
* 1 472
+ 477 5
= 127 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 476 483
imp 484 89
* 5 359
s 486
+ 487 1
s 168
* 489 112
s 490
= 488 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 486
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 485 504
imp 470 505
all 506
all 507
imp 466 89
imp 508 509
imp 510 89
imp 511 89
imp 466 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
= 219 69
imp 522 89
all 523
imp 524 89
imp 223 525
imp 301 526
all 527
all 528
= 313 17
imp 530 89
all 531
imp 532 89
= 313 69
imp 534 89
all 535
imp 536 89
imp 533 537
all 538
all 539
all 540
= 25 69
imp 542 89
all 543
imp 544 89
imp 223 545
all 546
all 547
= 8 112
imp 549 89
all 550
imp 551 89
= 59 17
imp 553 89
all 554
imp 555 89
imp 552 556
imp 223 557
all 558
imp 121 89
imp 559 560
imp 561 89
imp 562 89
imp 223 563
imp 564 89
imp 565 89
all 566
imp 567 89
all 568
all 569
* 472 1
+ 571 5
= 572 127
imp 573 89
all 574
imp 575 89
imp 576 89
imp 476 577
imp 578 89
imp 579 485
all 580
all 581
all 582
all 583
imp 485 89
all 585
imp 586 89
all 587
all 588
all 589
* 5 5
* 5 591
s 592
= 58 593
imp 594 89
all 595
imp 596 89
imp 223 597
all 598
* 279 59
* 148 70
= 600 601
all 602
all 603
all 604
all 605
= 219 127
imp 607 89
all 608
imp 609 89
= 8 127
imp 611 89
all 612
imp 613 89
= 59 359
imp 615 89
all 616
imp 617 89
imp 614 618
imp 223 619
all 620
= 25 112
imp 622 89
all 623
imp 624 89
* 168 359
s 626
* 627 5
* 231 359
s 629
* 630 1
s 631
= 628 632
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 336 639
imp 625 640
imp 621 641
imp 610 642
all 643
all 644
all 645
all 646
s 70
* 5 648
+ 649 1
* 17 650
s 651
s 69
* 653 648
= 652 654
all 655
all 656
all 657
= 59 112
imp 659 89
all 660
imp 661 89
imp 204 662
imp 223 663
all 664
* 6 127
s 666
* 667 1
* 231 127
s 669
* 670 17
s 671
= 668 672
imp 673 89
all 674
imp 675 89
imp 253 676
all 677
imp 678 89
all 679
imp 680 89
imp 665 681
imp 301 682
all 683
all 684
s 236
+ 279 5
* 686 687
+ 17 688
* 1 687
+ 690 17
* 691 231
+ 692 5
= 689 693
all 694
all 695
all 696
all 697
= 169 670
imp 699 89
all 700
imp 701 89
* 1 670
+ 703 17
= 359 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
* 670 1
= 712 5
imp 713 89
all 714
imp 715 89
+ 359 5
= 717 704
imp 718 89
all 719
imp 720 89
imp 721 89
imp 702 722
imp 723 89
imp 716 724
imp 711 725
all 726
all 727
all 728
all 729
all 730
= 59 127
imp 732 89
all 733
imp 734 89
imp 552 735
imp 223 736
all 737
= 5 704
imp 739 89
all 740
imp 741 89
imp 742 89
imp 702 743
imp 744 89
= 169 359
imp 746 89
all 747
imp 748 89
v n6
* 168 750
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n7
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
= 112 759
imp 767 89
all 768
imp 769 89
imp 770 89
imp 756 771
imp 772 89
imp 766 773
imp 749 774
all 775
all 776
imp 777 89
imp 745 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 552 783
imp 738 784
imp 274 785
all 786
all 787
all 788
all 789
imp 485 614
all 791
all 792
all 793
all 794
= 169 231
imp 796 89
all 797
imp 798 89
+ 236 17
= 800 127
imp 801 89
all 802
imp 803 89
imp 804 89
imp 799 805
imp 806 89
= 237 127
imp 808 89
all 809
imp 810 89
imp 811 89
imp 235 812
imp 813 89
imp 814 104
imp 807 815
all 816
all 817
all 818
all 819
imp 485 579
all 821
all 822
all 823
all 824
= 7 670
imp 826 89
all 827
imp 828 89
+ 703 5
= 359 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 837 104
imp 711 838
all 839
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 766 863
imp 749 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 559 871
imp 223 872
all 873
all 874
all 875
all 876
s 365
= 380 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 750
imp 892 89
all 893
imp 894 89
* 168 757
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 485
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 766
imp 749 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 359 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 766
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
* 5 757
s 970
+ 971 1
= 972 491
imp 973 89
all 974
imp 975 89
+ 496 970
= 127 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 976 982
imp 983 89
imp 485 984
imp 895 985
all 986
all 987
imp 891 89
imp 988 989
imp 990 89
imp 991 89
imp 466 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
s 750
= 169 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 985
all 1006
all 1007
* 112 359
s 1009
+ 1010 1
s 357
* 1012 5
s 1013
= 1011 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 1009
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 1027 89
imp 1008 1028
imp 1029 89
imp 1030 89
imp 466 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1000 1039
all 1040
all 1041
all 1042
imp 1000 89
all 1044
imp 1045 89
all 1046
all 1047
= 5 112
imp 268 1049
+ 313 17
= 1051 127
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 952 1056
imp 1057 89
imp 274 1058
imp 1059 89
imp 1050 1060
imp 1061 89
imp 325 104
imp 1062 1063
all 1064
all 1065
all 1066
all 1067
imp 268 191
+ 148 1
= 1070 127
imp 1071 89
imp 278 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 274 1077
imp 1078 89
imp 1069 1079
imp 1080 89
imp 1081 104
imp 291 1082
all 1083
all 1084
all 1085
all 1086
* 5 750
s 1088
+ 1089 1
= 1090 491
imp 1091 89
all 1092
imp 1093 89
+ 496 1088
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 485 1102
imp 470 1103
all 1104
all 1105
= 380 453
imp 1107 89
all 1108
imp 1109 89
+ 458 112
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1110 1116
imp 1117 89
imp 1118 89
imp 1106 1119
imp 1120 89
imp 1121 89
imp 466 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 1 51
imp 1130 1131
all 1132
all 1133
= 380 1014
imp 1135 89
all 1136
imp 1137 89
+ 1019 112
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1008 1147
imp 1148 89
imp 1149 89
imp 466 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 169 757
imp 1159 89
all 1160
imp 1161 89
* 5 902
s 1163
+ 1164 1
= 1165 491
imp 1166 89
all 1167
imp 1168 89
+ 496 1163
= 127 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 485 1177
imp 1162 1178
all 1179
all 1180
* 360 5
s 1182
= 380 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 112
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1196 89
imp 1181 1197
imp 1198 89
imp 1199 89
imp 466 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
* 1 112
= 5 1209
imp 1210 89
imp 1208 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1158 1216
all 1217
all 1218
all 1219
= 358 1183
imp 1221 89
all 1222
imp 1223 89
+ 1188 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1181 1233
imp 1234 89
imp 1235 89
imp 466 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1208 104
imp 1244 1245
all 1246
all 1247
all 1248
all 1249
* 5 935
s 1251
+ 1252 1
= 1253 491
imp 1254 89
all 1255
imp 1256 89
+ 496 1251
= 127 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 485 1265
imp 895 1266
all 1267
all 1268
imp 1269 989
imp 1270 89
imp 1271 89
imp 466 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
+ 902 750
= 169 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 1266
all 1286
all 1287
* 359 112
s 1289
+ 1290 1
+ 750 127
s 1292
* 1293 5
s 1294
= 1291 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 1289
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1288 1309
imp 1310 89
imp 1311 89
imp 466 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1280 1320
all 1321
all 1322
imp 1000 1323
all 1324
all 1325
all 1326
= 112 0
imp 1328 269
= 147 359
imp 1330 89
imp 394 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 610 1336
imp 1337 89
imp 1329 1338
imp 1339 89
= 1070 17
imp 1341 89
imp 278 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 274 1347
imp 1348 89
imp 1069 1349
imp 1350 89
= 279 0
imp 1352 191
= 219 385
imp 1354 89
all 1355
imp 1356 89
* 359 127
= 7 1358
imp 1359 89
all 1360
imp 1361 89
* 385 5
+ 1363 1
= 1364 359
imp 1365 89
imp 1362 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1357 1371
imp 1372 89
imp 1353 1373
imp 1374 89
imp 1351 1375
imp 1340 1376
imp 274 1377
imp 610 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 1000 223
all 1385
all 1386
imp 223 1387
all 1388
v n12
= 169 1390
imp 1391 89
all 1392
imp 1393 89
* 5 450
s 1395
+ 1396 1
= 1397 491
imp 1398 89
all 1399
imp 1400 89
+ 496 1395
= 127 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 485 1409
imp 1394 1410
all 1411
all 1412
s 902
+ 1414 1
v n10
s 1416
* 1417 5
s 1418
= 1415 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 902
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1413 1433
imp 1434 89
imp 1435 89
imp 466 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 359 0
= 127 0
imp 1445 1446
= 219 750
imp 1448 89
all 1449
imp 1450 89
= 7 757
imp 1452 89
all 1453
imp 1454 89
* 750 359
+ 1456 1
= 1457 935
imp 1458 89
imp 1455 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1451 1464
imp 1465 89
imp 1447 1466
imp 1467 89
v n11
= 169 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 1410
all 1474
all 1475
+ 1001 1
s 935
* 1478 5
s 1479
= 1477 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 750
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1476 1494
imp 1495 89
imp 1496 89
imp 466 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1328 268
+ 385 1
= 1507 359
imp 1508 89
imp 394 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 610 1514
imp 1515 89
imp 1506 1516
imp 1517 89
+ 1390 1469
= 169 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 1410
all 1524
all 1525
+ 1416 935
s 1527
* 1528 5
s 1529
= 358 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 127
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1526 1544
imp 1545 89
imp 1546 89
imp 466 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 254 935
imp 1556 89
imp 253 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 301 1562
imp 1563 89
imp 297 1564
imp 1565 89
imp 1566 402
imp 1555 1567
imp 1518 1568
imp 1505 1569
imp 1468 1570
imp 1444 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 169 902
imp 1582 89
all 1583
imp 1584 89
imp 1585 1410
all 1586
all 1587
+ 360 1
* 1001 5
s 1590
= 1589 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 359
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1588 1605
imp 1606 89
imp 1607 89
imp 466 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 280 750
imp 1617 89
imp 278 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 274 1623
imp 1624 89
imp 270 1625
imp 1626 89
= 1070 359
imp 1628 89
imp 278 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 274 1634
imp 1635 89
imp 1069 1636
imp 1637 89
v n15
+ 1639 1469
= 169 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 1410
all 1645
all 1646
v n13
+ 1648 935
s 1649
* 1650 5
s 1651
= 1415 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 902
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1647 1666
imp 1667 89
imp 1668 89
imp 466 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
= 1457 1648
imp 1678 89
imp 1455 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1451 1684
imp 1685 89
imp 1447 1686
imp 1687 89
= 450 0
= 112 127
imp 1689 1690
= 219 450
imp 1692 89
all 1693
imp 1694 89
= 358 450
imp 1696 89
all 1697
imp 1698 89
* 450 1
+ 1700 127
= 1701 359
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1695 1708
imp 1709 89
imp 1691 1710
imp 1711 89
= 1589 1652
imp 1713 89
all 1714
imp 1715 89
+ 1657 359
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1647 1725
imp 1726 89
imp 1727 89
imp 466 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 280 1390
imp 1737 89
imp 278 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 274 1743
imp 1744 89
imp 270 1745
imp 1746 89
= 1 5
imp 1689 1748
= 7 450
imp 1750 89
all 1751
imp 1752 89
+ 1700 5
= 1754 17
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1695 1761
imp 1762 89
imp 1749 1763
imp 1764 89
= 112 1
imp 1765 1766
imp 1747 1767
imp 1736 1768
imp 1712 1769
imp 1688 1770
imp 1677 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
= 1415 1480
imp 1780 89
all 1781
imp 1782 89
+ 1485 902
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1476 1792
imp 1793 89
imp 1794 89
imp 466 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 1589 1480
imp 1804 89
all 1805
imp 1806 89
+ 1485 359
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1476 1816
imp 1817 89
imp 1818 89
imp 466 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 280 902
imp 1828 89
imp 278 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 274 1834
imp 1835 89
imp 270 1836
imp 1837 89
imp 1838 1767
imp 1827 1839
imp 1712 1840
imp 1468 1841
imp 1803 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
imp 1779 1850
imp 1638 1851
imp 1627 1852
imp 1616 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
= 169 51
imp 1861 89
all 1862
imp 1863 89
imp 1864 505
all 1865
all 1866
* 450 5
s 1868
= 380 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 89
imp 1867 1883
imp 1884 89
imp 1885 89
imp 466 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
all 1894
= 25 51
imp 1896 89
all 1897
imp 1898 89
= 0 0
imp 1899 1900
imp 191 1900
= 451 17
imp 1903 89
all 1904
imp 1905 89
imp 470 985
all 1907
all 1908
imp 1909 1119
imp 1910 89
imp 1911 89
imp 466 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
* 5 112
= 169 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 204 1926
imp 1927 89
imp 1928 89
imp 1920 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 223 1934
imp 1906 1935
imp 1936 89
imp 1902 1937
imp 1938 89
imp 1939 89
imp 1901 1940
imp 1941 89
imp 336 1942
all 1943
all 1944
= 451 112
imp 1946 89
all 1947
imp 1948 89
= 113 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
imp 895 1178
all 1955
all 1956
imp 1957 989
imp 1958 89
imp 1959 89
imp 466 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
* 5 127
= 380 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 552 1974
imp 1975 89
imp 1976 89
imp 1968 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 301 1982
imp 1949 1983
imp 1984 89
imp 297 1985
imp 1986 89
imp 1987 89
imp 1954 1988
imp 1989 89
imp 1990 1982
imp 301 1991
imp 1949 1992
all 1993
all 1994
all 1995
imp 186 89
imp 1997 204
all 1998
all 1999
= 451 127
imp 2001 89
all 2002
imp 2003 89
= 128 51
imp 2005 89
all 2006
imp 2007 89
imp 2008 269
imp 1162 1266
all 2010
all 2011
imp 2012 1197
imp 2013 89
imp 2014 89
imp 466 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 358 486
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 614 2028
imp 2029 89
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 274 2036
imp 2004 2037
imp 2038 89
imp 270 2039
imp 2040 89
imp 2041 89
imp 2009 2042
imp 2043 89
imp 1973 2044
imp 552 2045
imp 1968 2046
imp 274 2047
imp 2004 2048
all 2049
all 2050
all 2051
all 2052
imp 1953 269
imp 191 269
= 169 1969
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 204 2060
imp 2061 89
imp 2062 89
imp 1208 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 223 2068
imp 1949 2069
imp 2070 89
imp 2055 2071
imp 2072 89
imp 2073 89
imp 2054 2074
imp 2075 89
imp 1000 2076
imp 1949 2077
all 2078
all 2079
all 2080
= 451 5
imp 2082 89
all 2083
imp 2084 89
= 6 0
imp 2086 191
= 219 168
imp 2088 89
all 2089
imp 2090 89
= 8 231
imp 2092 89
all 2093
imp 2094 89
s 231
+ 2096 1
= 2097 1969
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 1968 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2091 2110
imp 1949 2111
imp 2112 89
imp 2087 2113
imp 2114 89
imp 2115 89
imp 1954 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
all 2121
imp 2085 2122
all 2123
= 8 51
imp 2125 89
all 2126
imp 2127 89
imp 2128 1900
imp 1900 1900
= 219 0
imp 2131 89
all 2132
imp 2133 89
= 8 0
imp 2135 89
all 2136
imp 2137 89
* 5 17
= 219 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1130 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2134 2152
imp 2085 2153
imp 2154 89
imp 2130 2155
imp 2156 89
imp 2157 89
imp 2129 2158
imp 2159 89
all 2160
imp 1899 1942
all 2162
all 2163
imp 1990 89
all 2165
imp 2166 89
all 2167
all 2168
imp 1689 1131
= 1754 51
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 1753 2175
imp 2176 89
imp 1695 2177
imp 2178 89
imp 2170 2179
imp 2180 89
imp 2181 1131
all 2182
= 70 5
imp 2184 89
all 2185
imp 2186 89
imp 192 108
imp 2187 2188
all 2189
all 2190
imp 1585 1266
all 2192
all 2193
= 358 1591
imp 2195 89
all 2196
imp 2197 89
+ 1596 127
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 466 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2023 2187
imp 2218 2219
imp 132 2220
all 2221
all 2222
all 2223
all 2224
all 2225
= 219 359
imp 2227 89
all 2228
imp 2229 89
imp 2023 108
imp 2218 2231
imp 132 2232
imp 2230 2233
all 2234
all 2235
all 2236
all 2237
all 2238
= 451 359
imp 2240 89
all 2241
imp 2242 89
+ 359 1
= 2244 51
imp 2245 89
all 2246
imp 2247 89
imp 2248 268
* 5 1416
s 2250
+ 2251 1
= 2252 491
imp 2253 89
all 2254
imp 2255 89
+ 496 2250
= 127 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 485 2264
imp 1585 2265
all 2266
all 2267
= 380 1591
imp 2269 89
all 2270
imp 2271 89
+ 1596 112
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 2268 2281
imp 2282 89
imp 2283 89
imp 466 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
= 8 359
imp 2293 89
all 2294
imp 2295 89
= 1589 1088
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2296 2301
imp 2302 89
imp 2303 89
imp 2292 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 610 2309
imp 2243 2310
imp 2311 89
imp 1506 2312
imp 2313 89
imp 2314 89
imp 2249 2315
imp 2316 89
= 380 17
imp 2318 89
all 2319
imp 2320 89
= 358 5
imp 2322 89
all 2323
imp 2324 89
imp 1280 2325
imp 2321 2326
imp 2317 2327
imp 610 2328
imp 2243 2329
all 2330
all 2331
all 2332
all 2333
all 2334
imp 614 625
imp 1280 2336
imp 2317 2337
imp 2243 2338
all 2339
all 2340
all 2341
all 2342
all 2343
imp 2243 2328
all 2345
all 2346
all 2347
all 2348
all 2349
s 133
+ 2351 1
= 2352 135
imp 2353 89
all 2354
imp 2355 89
imp 108 2356
imp 430 2357
all 2358
all 2359
all 2360
all 2361
* 17 6
= 380 2363
imp 2364 89
all 2365
imp 2366 89
imp 305 2367
imp 301 2368
all 2369
all 2370
all 2371
all 1072
imp 2373 89
imp 204 2374
imp 2374 204
imp 2376 89
imp 2375 2377
imp 2378 89
imp 291 2379
imp 274 2380
all 2381
all 2382
all 2383
all 2384
imp 1280 614
imp 625 2386
imp 2317 2387
imp 610 2388
imp 2243 2389
all 2390
all 2391
all 2392
all 2393
all 2394
imp 2138 191
all 2396
imp 1990 191
imp 1953 2398
all 2399
all 2400
all 2401
all 2389
all 2403
all 2404
all 2405
all 2406
imp 269 89
= 451 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
= 451 450
imp 2414 89
all 2415
imp 2416 89
imp 895 1410
all 2418
all 2419
imp 2420 989
imp 2421 89
imp 2422 89
imp 466 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 380 1395
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 552 2436
imp 2437 89
imp 2438 89
imp 2431 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 301 2444
imp 2417 2445
imp 2446 89
imp 297 2447
imp 2448 89
imp 2449 89
imp 2413 2450
imp 2451 89
= 280 359
imp 2453 89
imp 278 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 274 2459
imp 2460 89
imp 270 2461
imp 2462 89
imp 1765 1131
imp 2463 2464
imp 1616 2465
all 2466
all 2467
all 2468
imp 2452 2469
imp 2408 2470
all 2471
all 2472
imp 1765 191
imp 2463 2474
imp 1616 2475
all 2476
all 2477
all 2478
all 2479
imp 2480 191
all 2481
= 337 0
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 336 2487
imp 2488 89
imp 301 2489
imp 2490 89
imp 297 2491
imp 2492 89
imp 2493 191
all 2494
all 2495
= 254 0
imp 2497 89
imp 253 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 301 2503
imp 2504 89
imp 297 2505
imp 2506 89
imp 2507 191
all 2508
all 2509
= 1457 0
imp 2511 89
imp 1455 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 1451 2517
imp 2518 89
imp 1447 2519
imp 2520 89
imp 2521 1841
imp 1803 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
= 0 1
imp 2530 2531
all 2532
imp 1850 104
all 2534
all 2535
+ 757 1
= 2537 51
imp 2538 89
all 2539
imp 2540 89
+ 750 1
= 2542 51
imp 2543 89
all 2544
imp 2545 89
= 750 0
imp 1445 1328
imp 2547 2548
= 359 51
imp 2550 1328
imp 2547 2551
= 750 51
imp 2553 2548
= 112 51
imp 2550 2555
imp 2553 2556
imp 2557 89
imp 2554 2558
imp 2559 89
imp 2560 89
imp 2552 2561
imp 2562 89
imp 2563 89
imp 2549 2564
imp 2565 89
imp 1446 268
imp 1445 2567
= 127 51
imp 2569 268
imp 1445 2570
imp 2550 2567
= 17 51
imp 2569 2573
imp 2550 2574
imp 2575 89
imp 2572 2576
imp 2577 89
imp 2578 89
imp 2571 2579
imp 2580 89
imp 2581 89
imp 2568 2582
imp 2583 89
imp 1446 269
imp 1328 2585
imp 2569 269
imp 1328 2587
imp 2555 2585
= 5 51
imp 2569 2590
imp 2555 2591
imp 2592 89
imp 2589 2593
imp 2594 89
imp 2595 89
imp 2588 2596
imp 2597 89
imp 2598 89
imp 2586 2599
imp 2600 89
imp 2547 1069
imp 2573 191
imp 2547 2603
imp 2553 1069
imp 2573 1131
imp 2553 2606
imp 2607 89
imp 2605 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 89
imp 2602 2614
imp 2615 89
imp 2616 104
imp 2601 2617
imp 2584 2618
imp 2566 2619
imp 2248 2620
imp 2546 2621
imp 2541 2622
all 2623
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
= 902 0
= 17 127
imp 1689 2632
= 380 450
imp 2634 89
all 2635
imp 2636 89
+ 1700 112
= 2638 359
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
imp 1695 2645
imp 2646 89
imp 2633 2647
imp 2648 89
imp 1689 1049
= 169 450
imp 2651 89
all 2652
imp 2653 89
+ 1700 17
= 2655 127
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 1695 2662
imp 2663 89
imp 2650 2664
imp 2665 89
* 757 5
= 1 2667
imp 1446 2668
* 750 17
= 1 2670
imp 1328 2671
imp 1446 89
imp 1328 89
= 1 902
imp 269 2675
imp 268 2676
imp 2674 2677
imp 2673 2678
= 1 757
imp 2590 2680
imp 268 2681
imp 2674 2682
imp 2673 2683
= 1 750
imp 269 2685
imp 2573 2686
imp 2674 2687
imp 2673 2688
= 1 359
imp 2590 2690
imp 2573 2691
imp 2674 2692
imp 2673 2693
imp 2694 89
imp 2689 2695
imp 2696 89
imp 2697 89
imp 2684 2698
imp 2699 89
imp 2700 89
imp 2679 2701
imp 2702 89
imp 2703 89
imp 2672 2704
imp 2705 89
imp 2706 89
imp 2669 2707
imp 2708 89
imp 2692 89
imp 2687 2710
imp 2711 89
imp 2712 89
imp 2682 2713
imp 2714 89
imp 2715 89
imp 2677 2716
imp 2717 89
imp 2709 2718
imp 2666 2719
imp 2649 2720
imp 2631 2721
all 2722
all 2723
all 2724
all 2725
all 2726
all 2727
all 2728
all 2729
all 2730
= 1457 1416
imp 2732 89
imp 1455 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 1451 2738
imp 2739 89
imp 1447 2740
imp 2741 89
imp 2742 1841
imp 1803 2743
all 2744
all 2745
all 2746
all 2747
all 2748
all 2749
all 2750
imp 2751 402
hyp
spec 2535 5 2753
spec 2752 1 2754
imp 2547 191
= 219 757
imp 2757 89
all 2758
imp 2759 89
= 7 902
imp 2761 89
all 2762
imp 2763 89
+ 2667 1
= 2765 1639
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2760 2772
imp 2773 89
imp 2756 2774
imp 2775 89
imp 2776 89
all 2777
v n16
= 254 2779
imp 2780 89
imp 253 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 301 2786
imp 2787 89
imp 297 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
spec 309 1648 2753
spec 2793 359 2794
= 127 5
= 757 0
imp 2797 191
= 219 902
imp 2799 89
all 2800
imp 2801 89
= 7 935
imp 2803 89
all 2804
imp 2805 89
* 902 5
+ 2807 1
= 2808 1639
imp 2809 89
imp 2806 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2802 2815
imp 2816 89
imp 2798 2817
imp 2818 89
imp 2819 89
all 2820
spec 2793 750 2794
= 359 17
imp 2631 191
= 219 935
imp 2825 89
all 2826
imp 2827 89
= 7 1416
imp 2829 89
all 2830
imp 2831 89
* 935 5
+ 2833 1
= 2834 1639
imp 2835 89
imp 2832 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2828 2841
imp 2842 89
imp 2824 2843
imp 2844 89
imp 2845 89
all 2846
spec 2793 757 2794
= 750 112
= 935 0
imp 2850 191
= 219 1416
imp 2852 89
all 2853
imp 2854 89
= 7 1469
imp 2856 89
all 2857
imp 2858 89
* 1416 5
+ 2860 1
= 2861 1639
imp 2862 89
imp 2859 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2855 2868
imp 2869 89
imp 2851 2870
imp 2871 89
imp 2872 89
all 2873
spec 2793 902 2794
= 757 127
= 1416 0
imp 2877 191
= 219 1469
imp 2879 89
all 2880
imp 2881 89
= 7 1390
imp 2883 89
all 2884
imp 2885 89
* 1469 5
+ 2887 1
= 2888 1639
imp 2889 89
imp 2886 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2882 2895
imp 2896 89
imp 2878 2897
imp 2898 89
imp 2899 89
all 2900
spec 2793 935 2794
= 902 359
imp 1689 2690
= 1754 750
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 1753 2909
imp 2910 89
imp 1695 2911
imp 2912 89
imp 2904 2913
imp 2914 89
imp 2915 89
all 2916
= 337 757
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 336 2922
imp 2923 89
imp 301 2924
imp 2925 89
imp 2686 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
spec 352 127 2753
spec 2931 450 2932
= 935 750
= 1416 757
= 1469 902
= 1390 935
= 1648 1416
imp 191 2877
imp 1446 2939
imp 1131 2877
imp 1446 2941
imp 2569 2939
= 1416 51
imp 1131 2944
imp 2569 2945
imp 2946 89
imp 2943 2947
imp 2948 89
imp 2949 89
imp 2942 2950
imp 2951 89
imp 2952 89
imp 2940 2953
imp 2954 89
= 1648 0
imp 268 2956
imp 269 2957
imp 2573 2956
imp 269 2959
imp 2590 2957
= 1648 51
imp 2573 2962
imp 2590 2963
imp 2964 89
imp 2961 2965
imp 2966 89
imp 2967 89
imp 2960 2968
imp 2969 89
imp 2970 89
imp 2958 2971
imp 2972 89
imp 1328 1069
imp 1328 2603
imp 2555 1069
imp 2555 2606
imp 2977 89
imp 2976 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
imp 2983 89
imp 2974 2984
imp 2985 89
imp 1446 1329
imp 2555 269
imp 1446 2988
imp 2569 1329
imp 2555 2590
imp 2569 2991
imp 2992 89
imp 2990 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
imp 2998 89
imp 2987 2999
imp 3000 89
v n14
= 3002 0
imp 1328 3003
imp 268 3004
imp 2555 3003
imp 268 3006
imp 2573 3004
= 3002 51
imp 2555 3009
imp 2573 3010
imp 3011 89
imp 3008 3012
imp 3013 89
imp 3014 89
imp 3007 3015
imp 3016 89
imp 3017 89
imp 3005 3018
imp 3019 89
imp 1445 297
imp 2590 191
imp 1445 3022
imp 2550 297
imp 2590 1131
imp 2550 3025
imp 3026 89
imp 3024 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3021 3033
imp 3034 89
= 3002 1
imp 3035 3036
imp 3020 3037
imp 3001 3038
imp 2584 3039
imp 2008 3040
imp 2248 3041
imp 2546 3042
+ 902 1
= 3044 51
imp 3045 89
all 3046
imp 3047 89
imp 2547 1446
imp 2797 3049
imp 2553 1446
imp 2797 3051
= 757 51
imp 3053 3049
imp 2553 2569
imp 3053 3055
imp 3056 89
imp 3054 3057
imp 3058 89
imp 3059 89
imp 3052 3060
imp 3061 89
imp 3062 89
imp 3050 3063
imp 3064 89
imp 1445 268
imp 2547 3066
imp 2550 268
imp 2547 3068
imp 2553 3066
imp 2550 2573
imp 2553 3071
imp 3072 89
imp 3070 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3067 3079
imp 3080 89
imp 1445 269
imp 1446 3082
imp 2550 269
imp 1446 3084
imp 2569 3082
imp 2550 2590
imp 2569 3087
imp 3088 89
imp 3086 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 89
imp 3083 3095
imp 3096 89
imp 2797 1069
imp 2797 2603
imp 3053 1069
imp 3053 2606
imp 3101 89
imp 3100 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
imp 3107 89
imp 3098 3108
imp 3109 89
imp 3110 104
imp 3097 3111
imp 3081 3112
imp 3065 3113
imp 2546 3114
imp 2541 3115
imp 3048 3116
all 3117
all 3118
+ 935 1
= 3120 51
imp 3121 89
all 3122
imp 3123 89
imp 2797 1328
imp 2631 3125
imp 3053 1328
imp 2631 3127
= 902 51
imp 3129 3125
imp 3053 2555
imp 3129 3131
imp 3132 89
imp 3130 3133
imp 3134 89
imp 3135 89
imp 3128 3136
imp 3137 89
imp 3138 89
imp 3126 3139
imp 3140 89
imp 2547 268
imp 2797 3142
imp 2553 268
imp 2797 3144
imp 3053 3142
imp 2553 2573
imp 3053 3147
imp 3148 89
imp 3146 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
imp 3154 89
imp 3143 3155
imp 3156 89
imp 2547 269
imp 1328 3158
imp 2553 269
imp 1328 3160
imp 2555 3158
imp 2553 2590
imp 2555 3163
imp 3164 89
imp 3162 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
imp 3170 89
imp 3159 3171
imp 3172 89
imp 2631 1069
imp 2631 2603
imp 3129 1069
imp 3129 2606
imp 3177 89
imp 3176 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
imp 3183 89
imp 3174 3184
imp 3185 89
imp 3186 104
imp 3173 3187
imp 3157 3188
imp 3141 3189
imp 2541 3190
imp 3048 3191
imp 3124 3192
all 3193
all 3194
all 3195
+ 1416 1
= 3197 51
imp 3198 89
all 3199
imp 3200 89
imp 2631 1328
imp 2850 3202
imp 3129 1328
imp 2850 3204
= 935 51
imp 3206 3202
imp 3129 2555
imp 3206 3208
imp 3209 89
imp 3207 3210
imp 3211 89
imp 3212 89
imp 3205 3213
imp 3214 89
imp 3215 89
imp 3203 3216
imp 3217 89
imp 2631 2567
imp 2631 2570
imp 3129 2567
imp 3129 2574
imp 3222 89
imp 3221 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 3228 89
imp 3219 3229
imp 3230 89
imp 2850 1069
imp 2850 2603
imp 3206 1069
imp 3206 2606
imp 3235 89
imp 3234 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 89
imp 3232 3242
imp 3243 89
imp 3244 104
imp 2601 3245
imp 3231 3246
imp 3218 3247
imp 2248 3248
imp 3124 3249
imp 3201 3250
all 3251
all 3252
all 3253
all 3254
+ 1469 1
= 3256 51
imp 3257 89
all 3258
imp 3259 89
imp 2877 2548
imp 2877 2551
imp 2944 2548
imp 2944 2556
imp 3264 89
imp 3263 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 3261 3271
imp 3272 89
imp 2877 1069
imp 2877 2603
imp 2944 1069
imp 2944 2606
imp 3277 89
imp 3276 3278
imp 3279 89
imp 3280 89
imp 3275 3281
imp 3282 89
imp 3283 89
imp 3274 3284
imp 3285 89
imp 3286 104
imp 2601 3287
imp 2584 3288
imp 3273 3289
imp 2248 3290
imp 2546 3291
imp 3260 3292
all 3293
all 3294
all 3295
all 3296
all 3297
spec 2629 127 2753
spec 3298 112 3299
spec 3255 17 3300
spec 3196 5 3301
spec 3119 1 3302
spec 2624 1648 3303
spec 3043 1416 3304
= 1589 450
imp 3306 89
all 3307
imp 3308 89
= 1477 6
imp 3310 89
all 3311
imp 3312 89
= 2542 5
imp 3314 89
all 3315
imp 3316 89
imp 3313 3317
spec 217 127 2753
spec 3318 51 3319
+ 1700 359
= 3321 1416
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3309 3326
= 127 935
imp 1689 3328
imp 3327 89
imp 1695 3330
imp 3331 89
imp 3329 3332
mp 3331 2753 2753
intro 3334
intro 3335
mp 3333 2753 3336
intro 3337
dne 3338
spec 229 51 2753
mp 1695 3339 3340
mp 3309 2753 2753
intro 3342
intro 3343
mp 3327 3341 3344
intro 3345
dne 3346
mp 3309 3320 3347
mp 2248 3305 3348
= 1589 6
imp 3350 89
all 3351
imp 3352 89
= 2244 5
imp 3354 89
all 3355
imp 3356 89
imp 3353 3357
spec 217 112 2753
spec 3358 51 3359
= 1701 935
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 1699 3365
= 112 902
imp 1689 3367
imp 3366 89
imp 1695 3369
imp 3370 89
imp 3368 3371
mp 3370 2753 2753
intro 3373
intro 3374
mp 3372 2753 3375
intro 3376
dne 3377
mp 1695 3378 3340
mp 1699 2753 2753
intro 3380
intro 3381
mp 3366 3379 3382
intro 3383
dne 3384
mp 1699 3360 3385
mp 2008 3349 3386
= 358 6
imp 3388 89
all 3389
imp 3390 89
imp 3391 848
spec 217 17 2753
spec 3392 51 3393
= 2638 902
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 2637 3399
= 17 757
imp 1689 3401
imp 3400 89
imp 1695 3403
imp 3404 89
imp 3402 3405
mp 3404 2753 2753
intro 3407
intro 3408
mp 3406 2753 3409
intro 3410
dne 3411
mp 1695 3412 3340
mp 2637 2753 2753
intro 3414
intro 3415
mp 3400 3413 3416
intro 3417
dne 3418
mp 2637 3394 3419
mp 1953 3387 3420
* 0 112
= 5 3422
imp 2850 3423
* 0 127
= 5 3425
imp 2631 3426
imp 2850 89
imp 2631 89
imp 3429 2987
imp 3428 3430
imp 3429 2989
imp 3428 3432
imp 3429 2990
imp 3428 3434
imp 3429 2992
imp 3428 3436
imp 3437 89
imp 3435 3438
imp 3439 89
imp 3440 89
imp 3433 3441
imp 3442 89
imp 3443 89
imp 3431 3444
imp 3445 89
imp 3446 89
imp 3427 3447
imp 3448 89
imp 3449 89
imp 3424 3450
imp 3451 89
imp 3372 89
imp 3333 89
= 359 1416
imp 1689 3455
= 1477 450
imp 3457 89
all 3458
imp 3459 89
+ 1700 750
= 3461 1469
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3460 3466
imp 3467 89
imp 1695 3468
imp 3469 89
imp 3456 3470
imp 3471 89
= 1 3425
imp 2877 3473
* 0 359
= 1 3475
imp 2850 3476
imp 2877 89
imp 1446 191
imp 1445 3479
imp 3428 3480
imp 3478 3481
imp 2569 191
imp 1445 3483
imp 3428 3484
imp 3478 3485
imp 2550 3479
imp 3428 3487
imp 3478 3488
imp 2569 1131
imp 2550 3490
imp 3428 3491
imp 3478 3492
imp 3493 89
imp 3489 3494
imp 3495 89
imp 3496 89
imp 3486 3497
imp 3498 89
imp 3499 89
imp 3482 3500
imp 3501 89
imp 3502 89
imp 3477 3503
imp 3504 89
imp 3505 89
imp 3474 3506
imp 3507 89
imp 3491 89
imp 3487 3509
imp 3510 89
imp 3511 89
imp 3484 3512
imp 3513 89
imp 3514 89
imp 3480 3515
imp 3516 89
imp 3508 3517
imp 3454 3518
imp 3472 3519
imp 1900 3520
= 750 1469
imp 1689 3522
s 757
+ 3524 1
= 3525 450
imp 3526 89
all 3527
imp 3528 89
+ 1700 757
= 3530 1390
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
imp 1695 3537
imp 3538 89
imp 3523 3539
imp 3540 89
= 5 1416
imp 1689 3542
= 2655 1469
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 2654 3548
imp 3549 89
imp 1695 3550
imp 3551 89
imp 3543 3552
imp 3553 89
= 1469 0
* 0 5
= 1 3556
imp 3555 3557
* 0 750
= 1 3559
imp 2877 3560
imp 3555 89
imp 2547 297
imp 3478 3563
imp 3562 3564
imp 2547 3022
imp 3478 3566
imp 3562 3567
imp 2553 297
imp 3478 3569
imp 3562 3570
imp 2553 3025
imp 3478 3572
imp 3562 3573
imp 3574 89
imp 3571 3575
imp 3576 89
imp 3577 89
imp 3568 3578
imp 3579 89
imp 3580 89
imp 3565 3581
imp 3582 89
imp 3583 89
imp 3561 3584
imp 3585 89
imp 3586 89
imp 3558 3587
imp 3588 89
imp 3572 89
imp 3569 3590
imp 3591 89
imp 3592 89
imp 3566 3593
imp 3594 89
imp 3595 89
imp 3563 3596
imp 3597 89
imp 3589 3598
imp 3554 3599
imp 3541 3600
imp 1900 3601
all 3602
= 17 1390
imp 1689 3604
= 2638 1648
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 2637 3610
imp 3611 89
imp 1695 3612
imp 3613 89
imp 3605 3614
imp 3615 89
= 5 1469
imp 1689 3617
= 2655 1390
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 2654 3623
imp 3624 89
imp 1695 3625
imp 3626 89
imp 3618 3627
imp 3628 89
= 1390 0
imp 3630 3557
* 0 17
= 1 3632
imp 3555 3633
imp 3630 89
imp 268 297
imp 3562 3636
imp 3635 3637
imp 268 3022
imp 3562 3639
imp 3635 3640
imp 2573 297
imp 3562 3642
imp 3635 3643
imp 2573 3025
imp 3562 3645
imp 3635 3646
imp 3647 89
imp 3644 3648
imp 3649 89
imp 3650 89
imp 3641 3651
imp 3652 89
imp 3653 89
imp 3638 3654
imp 3655 89
imp 3656 89
imp 3634 3657
imp 3658 89
imp 3659 89
imp 3631 3660
imp 3661 89
imp 3645 89
imp 3642 3663
imp 3664 89
imp 3665 89
imp 3639 3666
imp 3667 89
imp 3668 89
imp 3636 3669
imp 3670 89
imp 3662 3671
imp 3629 3672
imp 3616 3673
imp 1900 3674
all 3675
all 3676
= 17 1648
imp 1689 3678
= 2638 3002
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 2637 3684
imp 3685 89
imp 1695 3686
imp 3687 89
imp 3679 3688
imp 3689 89
imp 2956 3557
imp 1328 3633
imp 2956 89
imp 2674 3636
imp 3693 3694
imp 2674 3639
imp 3693 3696
imp 2674 3642
imp 3693 3698
imp 2674 3645
imp 3693 3700
imp 3701 89
imp 3699 3702
imp 3703 89
imp 3704 89
imp 3697 3705
imp 3706 89
imp 3707 89
imp 3695 3708
imp 3709 89
imp 3710 89
imp 3692 3711
imp 3712 89
imp 3713 89
imp 3691 3714
imp 3715 89
imp 3716 3671
imp 2666 3717
imp 3690 3718
imp 1900 3719
all 3720
all 3721
all 3722
imp 1446 3557
imp 2673 3694
imp 2673 3696
imp 2673 3698
imp 2673 3700
imp 3728 89
imp 3727 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
imp 3734 89
imp 3725 3735
imp 3736 89
imp 3737 89
imp 3692 3738
imp 3739 89
imp 3740 89
imp 3724 3741
imp 3742 89
imp 3743 3671
imp 2666 3744
imp 2649 3745
imp 1900 3746
all 3747
all 3748
all 3749
all 3750
imp 3727 2695
imp 3752 89
imp 3753 89
imp 3726 3754
imp 3755 89
imp 3756 89
imp 3725 3757
imp 3758 89
imp 3759 89
imp 3692 3760
imp 3761 89
imp 3762 89
imp 3724 3763
imp 3764 89
imp 3642 2710
imp 3766 89
imp 3767 89
imp 3639 3768
imp 3769 89
imp 3770 89
imp 3636 3771
imp 3772 89
imp 3765 3773
imp 2666 3774
imp 2649 3775
imp 1900 3776
all 3777
all 3778
all 3779
all 3780
all 3781
imp 3726 2698
imp 3783 89
imp 3784 89
imp 3725 3785
imp 3786 89
imp 3787 89
imp 2672 3788
imp 3789 89
imp 3790 89
imp 3724 3791
imp 3792 89
imp 3639 2713
imp 3794 89
imp 3795 89
imp 3636 3796
imp 3797 89
imp 3793 3798
imp 2666 3799
imp 2649 3800
imp 1900 3801
all 3802
all 3803
all 3804
all 3805
all 3806
all 3807
imp 3725 2701
imp 3809 89
imp 3810 89
imp 2672 3811
imp 3812 89
imp 3813 89
imp 2669 3814
imp 3815 89
imp 3636 2716
imp 3817 89
imp 3816 3818
imp 2666 3819
imp 2649 3820
imp 1900 3821
all 3822
all 3823
all 3824
all 3825
all 3826
all 3827
all 3828
spec 2730 0 2753
spec 3829 0 3830
spec 3808 0 3831
spec 3782 51 3832
spec 3751 935 3833
spec 3723 902 3834
spec 3677 127 3835
spec 3603 112 3836
spec 3521 5 3837
refl 0
law 3839
mp 1900 3838 3840
mp 3454 3841 2753
mp 3453 3842 2753
= 5 750
imp 1689 3844
= 2655 757
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 2654 3850
imp 3851 89
imp 1695 3852
imp 3853 89
imp 3845 3854
imp 3855 89
= 1639 0
imp 3857 2547
= 219 2779
imp 3859 89
all 3860
imp 3861 89
v n17
= 7 3863
imp 3864 89
all 3865
imp 3866 89
* 2779 757
+ 3868 1
v n21
= 3869 3870
imp 3871 89
imp 3867 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3862 3877
imp 3878 89
imp 3858 3879
imp 3880 89
imp 3857 2631
* 2779 935
+ 3883 1
v n23
= 3884 3885
imp 3886 89
imp 3867 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3862 3892
imp 3893 89
imp 3882 3894
imp 3895 89
imp 3857 2850
* 2779 1416
+ 3898 1
v n24
= 3899 3900
imp 3901 89
imp 3867 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3862 3907
imp 3908 89
imp 3897 3909
imp 3910 89
= 169 3870
imp 3912 89
all 3913
imp 3914 89
imp 3915 1410
all 3916
all 3917
v n18
s 3919
+ 3920 1
v n19
s 3922
* 3923 5
s 3924
= 3921 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 3919
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 89
imp 3918 3939
imp 3940 89
imp 3941 89
imp 466 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
v n22
= 169 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 1410
all 3956
all 3957
+ 3923 1
v n20
s 3960
* 3961 5
s 3962
= 3959 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 3922
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 3976 89
imp 3958 3977
imp 3978 89
imp 3979 89
imp 466 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 2779 0
imp 3989 2877
= 219 3863
imp 3991 89
all 3992
imp 3993 89
= 7 3919
imp 3995 89
all 3996
imp 3997 89
* 3863 1469
+ 3999 1
v n25
= 4000 4001
imp 4002 89
imp 3998 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3994 4008
imp 4009 89
imp 3990 4010
imp 4011 89
imp 3989 2850
* 3863 1416
+ 4014 1
= 4015 3900
imp 4016 89
imp 3998 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 3994 4022
imp 4023 89
imp 4013 4024
imp 4025 89
imp 3989 2797
* 3863 902
+ 4028 1
= 4029 3951
imp 4030 89
imp 3998 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 3994 4036
imp 4037 89
imp 4027 4038
imp 4039 89
imp 1689 2680
= 1754 902
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 1753 4046
imp 4047 89
imp 1695 4048
imp 4049 89
imp 4041 4050
imp 4051 89
imp 4052 3508
imp 3454 4053
imp 3472 4054
imp 4040 4055
imp 4026 4056
imp 4012 4057
imp 3988 4058
= 169 3885
imp 4060 89
all 4061
imp 4062 89
imp 4063 1410
all 4064
all 4065
+ 3961 1
s 3870
* 4068 5
s 4069
= 4067 4070
imp 4071 89
all 4072
imp 4073 89
* 1 4070
+ 4075 3960
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
imp 4083 89
imp 4066 4084
imp 4085 89
imp 4086 89
imp 466 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
= 3863 0
imp 4096 3555
= 219 3919
imp 4098 89
all 4099
imp 4100 89
= 7 3922
imp 4102 89
all 4103
imp 4104 89
* 3919 1390
+ 4106 1
v n26
= 4107 4108
imp 4109 89
imp 4105 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4101 4115
imp 4116 89
imp 4097 4117
imp 4118 89
imp 4096 2877
* 3919 1469
+ 4121 1
= 4122 4001
imp 4123 89
imp 4105 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4101 4129
imp 4130 89
imp 4120 4131
imp 4132 89
imp 4096 2631
* 3919 935
+ 4135 1
= 4136 3885
imp 4137 89
imp 4105 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4101 4143
imp 4144 89
imp 4134 4145
imp 4146 89
imp 1689 2675
= 1754 935
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 1753 4153
imp 4154 89
imp 1695 4155
imp 4156 89
imp 4148 4157
imp 4158 89
imp 4159 3589
imp 3554 4160
imp 3541 4161
imp 4147 4162
imp 4133 4163
imp 4119 4164
imp 4095 4165
all 4166
= 169 3900
imp 4168 89
all 4169
imp 4170 89
imp 4171 1410
all 4172
all 4173
+ 4068 1
s 3951
* 4176 5
s 4177
= 4175 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 3870
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
imp 4191 89
imp 4174 4192
imp 4193 89
imp 4194 89
imp 466 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
= 3919 0
imp 4204 3630
= 219 3922
imp 4206 89
all 4207
imp 4208 89
= 7 3960
imp 4210 89
all 4211
imp 4212 89
* 3922 1648
+ 4214 1
v n27
= 4215 4216
imp 4217 89
imp 4213 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4209 4223
imp 4224 89
imp 4205 4225
imp 4226 89
imp 4204 3555
* 3922 1390
+ 4229 1
= 4230 4108
imp 4231 89
imp 4213 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4209 4237
imp 4238 89
imp 4228 4239
imp 4240 89
imp 4204 2850
* 3922 1416
+ 4243 1
= 4244 3900
imp 4245 89
imp 4213 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4209 4251
imp 4252 89
imp 4242 4253
imp 4254 89
= 1 935
imp 1689 4256
= 1754 1416
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 1753 4262
imp 4263 89
imp 1695 4264
imp 4265 89
imp 4257 4266
imp 4267 89
imp 4268 3662
imp 3629 4269
imp 3616 4270
imp 4255 4271
imp 4241 4272
imp 4227 4273
imp 4203 4274
all 4275
all 4276
= 169 4001
imp 4278 89
all 4279
imp 4280 89
imp 4281 1410
all 4282
all 4283
+ 4176 1
s 3885
* 4286 5
s 4287
= 4285 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 3951
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4284 4302
imp 4303 89
imp 4304 89
imp 466 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 3922 0
imp 4314 2956
= 219 3960
imp 4316 89
all 4317
imp 4318 89
= 7 3870
imp 4320 89
all 4321
imp 4322 89
* 3960 3002
+ 4324 1
v n28
= 4325 4326
imp 4327 89
imp 4323 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4319 4333
imp 4334 89
imp 4315 4335
imp 4336 89
imp 4314 3630
* 3960 1648
+ 4339 1
= 4340 4216
imp 4341 89
imp 4323 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4319 4347
imp 4348 89
imp 4338 4349
imp 4350 89
imp 4314 1328
* 3960 127
+ 4353 1
= 4354 4001
imp 4355 89
imp 4323 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4319 4361
imp 4362 89
imp 4352 4363
imp 4364 89
= 5 1390
imp 1689 4366
= 2655 1648
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 2654 4372
imp 4373 89
imp 1695 4374
imp 4375 89
imp 4367 4376
imp 4377 89
imp 1689 311
= 1754 127
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 1753 4384
imp 4385 89
imp 1695 4386
imp 4387 89
imp 4379 4388
imp 4389 89
imp 3630 3633
imp 3635 3636
imp 3693 4392
imp 3635 3639
imp 3693 4394
imp 3635 3642
imp 3693 4396
imp 3635 3645
imp 3693 4398
imp 4399 89
imp 4397 4400
imp 4401 89
imp 4402 89
imp 4395 4403
imp 4404 89
imp 4405 89
imp 4393 4406
imp 4407 89
imp 4408 89
imp 4391 4409
imp 4410 89
imp 4411 89
imp 3691 4412
imp 4413 89
imp 4390 4414
imp 4378 4415
imp 3690 4416
imp 4365 4417
imp 4351 4418
imp 4337 4419
imp 4313 4420
all 4421
all 4422
all 4423
= 169 4108
imp 4425 89
all 4426
imp 4427 89
imp 4428 1410
all 4429
all 4430
+ 4286 1
s 3900
* 4433 5
s 4434
= 4432 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 3885
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
imp 4448 89
imp 4431 4449
imp 4450 89
imp 4451 89
imp 466 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
= 3960 0
imp 4461 3003
= 219 3870
imp 4463 89
all 4464
imp 4465 89
= 7 3951
imp 4467 89
all 4468
imp 4469 89
* 3870 1639
+ 4471 1
v n29
= 4472 4473
imp 4474 89
imp 4470 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4466 4480
imp 4481 89
imp 4462 4482
imp 4483 89
imp 4461 1446
* 3870 359
+ 4486 1
= 4487 4326
imp 4488 89
imp 4470 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4466 4494
imp 4495 89
imp 4485 4496
imp 4497 89
imp 4461 1328
* 3870 127
+ 4500 1
= 4501 4108
imp 4502 89
imp 4470 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4466 4508
imp 4509 89
imp 4499 4510
imp 4511 89
= 17 3002
imp 1689 4513
= 2638 1639
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 2637 4519
imp 4520 89
imp 1695 4521
imp 4522 89
imp 4514 4523
imp 4524 89
= 5 127
imp 1689 4526
= 2655 359
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 2654 4532
imp 4533 89
imp 1695 4534
imp 4535 89
imp 4527 4536
imp 4537 89
imp 3003 3557
imp 1446 3633
imp 3003 89
imp 2673 3636
imp 4541 4542
imp 2673 3639
imp 4541 4544
imp 2673 3642
imp 4541 4546
imp 2673 3645
imp 4541 4548
imp 4549 89
imp 4547 4550
imp 4551 89
imp 4552 89
imp 4545 4553
imp 4554 89
imp 4555 89
imp 4543 4556
imp 4557 89
imp 4558 89
imp 4540 4559
imp 4560 89
imp 4561 89
imp 4539 4562
imp 4563 89
imp 4390 4564
imp 4538 4565
imp 4525 4566
imp 4512 4567
imp 4498 4568
imp 4484 4569
imp 4460 4570
all 4571
all 4572
all 4573
all 4574
= 169 4216
imp 4576 89
all 4577
imp 4578 89
imp 4579 1410
all 4580
all 4581
+ 4433 1
s 4001
* 4584 5
s 4585
= 4583 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 3900
= 17 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 89
imp 4582 4600
imp 4601 89
imp 4602 89
imp 466 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
= 3870 0
imp 4612 1445
= 219 3951
imp 4614 89
all 4615
imp 4616 89
= 7 3885
imp 4618 89
all 4619
imp 4620 89
* 3951 750
+ 4622 1
v n30
= 4623 4624
imp 4625 89
imp 4621 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4617 4631
imp 4632 89
imp 4613 4633
imp 4634 89
imp 4612 1446
* 3951 359
+ 4637 1
= 4638 4473
imp 4639 89
imp 4621 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4617 4645
imp 4646 89
imp 4636 4647
imp 4648 89
imp 4612 1328
* 3951 127
+ 4651 1
= 4652 4216
imp 4653 89
imp 4621 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4617 4659
imp 4660 89
imp 4650 4661
imp 4662 89
= 17 359
imp 1689 4664
= 2638 750
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 2637 4670
imp 4671 89
imp 1695 4672
imp 4673 89
imp 4665 4674
imp 4675 89
imp 1445 3557
imp 1445 89
imp 4678 4542
imp 4678 4544
imp 4678 4546
imp 4678 4548
imp 4682 89
imp 4681 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 89
imp 4679 4689
imp 4690 89
imp 4691 89
imp 4540 4692
imp 4693 89
imp 4694 89
imp 4677 4695
imp 4696 89
imp 4390 4697
imp 4538 4698
imp 4676 4699
imp 4663 4700
imp 4649 4701
imp 4635 4702
imp 4611 4703
all 4704
all 4705
all 4706
all 4707
all 4708
= 169 4326
imp 4710 89
all 4711
imp 4712 89
imp 4713 1410
all 4714
all 4715
+ 1478 1
s 4108
* 4718 5
s 4719
= 4717 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 935
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
imp 4716 4734
imp 4735 89
imp 4736 89
imp 466 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 2547 1445
* 757 750
+ 4747 1
v n31
= 4748 4749
imp 4750 89
imp 2764 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 2760 4756
imp 4757 89
imp 4746 4758
imp 4759 89
* 757 359
+ 4761 1
= 4762 4624
imp 4763 89
imp 2764 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 2760 4769
imp 4770 89
imp 3049 4771
imp 4772 89
imp 2547 1328
* 757 127
+ 4775 1
= 4776 4326
imp 4777 89
imp 2764 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 2760 4783
imp 4784 89
imp 4774 4785
imp 4786 89
imp 4787 4700
imp 4773 4788
imp 4760 4789
imp 4745 4790
all 4791
all 4792
all 4793
all 4794
all 4795
all 4796
= 4717 1419
imp 4798 89
all 4799
imp 4800 89
+ 1424 935
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
imp 4809 89
imp 1413 4810
imp 4811 89
imp 4812 89
imp 466 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
v n32
= 4748 4822
imp 4823 89
imp 2764 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 2760 4829
imp 4830 89
imp 4746 4831
imp 4832 89
= 4762 4749
imp 4834 89
imp 2764 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 2760 4840
imp 4841 89
imp 3049 4842
imp 4843 89
= 4776 4473
imp 4845 89
imp 2764 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 2760 4851
imp 4852 89
imp 4774 4853
imp 4854 89
imp 4855 4700
imp 4844 4856
imp 4833 4857
imp 4821 4858
all 4859
all 4860
all 4861
all 4862
all 4863
all 4864
all 4865
spec 4866 2779 2753
spec 4797 1639 4867
spec 4709 935 4868
spec 4575 902 4869
spec 4424 750 4870
spec 4277 127 4871
spec 4167 112 4872
spec 4059 5 4873
mp 3950 4874 2753
mp 3911 4875 2753
mp 3896 4876 2753
mp 3881 4877 2753
mp 3454 4878 2753
mp 3453 4879 2753
mp 3856 4880 2753
mp 3452 3843 4881
mp 3001 3421 4882
imp 2631 3633
= 1 3422
imp 2797 4885
imp 2797 89
imp 4887 2974
imp 3429 4888
imp 4887 2975
imp 3429 4890
imp 4887 2976
imp 3429 4892
imp 4887 2977
imp 3429 4894
imp 4895 89
imp 4893 4896
imp 4897 89
imp 4898 89
imp 4891 4899
imp 4900 89
imp 4901 89
imp 4889 4902
imp 4903 89
imp 4904 89
imp 4886 4905
imp 4906 89
imp 4907 89
imp 4884 4908
imp 4909 89
imp 3406 89
imp 2850 4885
imp 2631 3473
imp 1328 191
imp 1446 4914
imp 3429 4915
imp 3428 4916
imp 2555 191
imp 1446 4918
imp 3429 4919
imp 3428 4920
imp 2569 4914
imp 3429 4922
imp 3428 4923
imp 2555 1131
imp 2569 4925
imp 3429 4926
imp 3428 4927
imp 4928 89
imp 4924 4929
imp 4930 89
imp 4931 89
imp 4921 4932
imp 4933 89
imp 4934 89
imp 4917 4935
imp 4936 89
imp 4937 89
imp 4913 4938
imp 4939 89
imp 4940 89
imp 4912 4941
imp 4942 89
imp 4926 89
imp 4922 4944
imp 4945 89
imp 4946 89
imp 4919 4947
imp 4948 89
imp 4949 89
imp 4915 4950
imp 4951 89
imp 4943 4952
imp 3453 4953
imp 3454 4954
imp 1900 4955
= 5 935
imp 1689 4957
= 2655 1416
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 2654 4963
imp 4964 89
imp 1695 4965
imp 4966 89
imp 4958 4967
imp 4968 89
imp 2877 3557
imp 3428 3021
imp 3478 4971
imp 3428 3023
imp 3478 4973
imp 3428 3024
imp 3478 4975
imp 3428 3026
imp 3478 4977
imp 4978 89
imp 4976 4979
imp 4980 89
imp 4981 89
imp 4974 4982
imp 4983 89
imp 4984 89
imp 4972 4985
imp 4986 89
imp 4987 89
imp 3477 4988
imp 4989 89
imp 4990 89
imp 4970 4991
imp 4992 89
imp 4993 3035
imp 4969 4994
imp 3472 4995
imp 1900 4996
all 4997
= 17 1469
imp 1689 4999
= 2638 1390
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 2637 5005
imp 5006 89
imp 1695 5007
imp 5008 89
imp 5000 5009
imp 5010 89
imp 2877 3633
imp 3478 3636
imp 3562 5013
imp 3478 3639
imp 3562 5015
imp 3478 3642
imp 3562 5017
imp 3478 3645
imp 3562 5019
imp 5020 89
imp 5018 5021
imp 5022 89
imp 5023 89
imp 5016 5024
imp 5025 89
imp 5026 89
imp 5014 5027
imp 5028 89
imp 5029 89
imp 5012 5030
imp 5031 89
imp 5032 89
imp 3558 5033
imp 5034 89
imp 5035 3671
imp 3554 5036
imp 5011 5037
imp 1900 5038
all 5039
all 5040
imp 3635 3694
imp 3635 3696
imp 3635 3698
imp 3635 3700
imp 5045 89
imp 5044 5046
imp 5047 89
imp 5048 89
imp 5043 5049
imp 5050 89
imp 5051 89
imp 5042 5052
imp 5053 89
imp 5054 89
imp 3692 5055
imp 5056 89
imp 5057 89
imp 3631 5058
imp 5059 89
imp 5060 3671
imp 2666 5061
imp 3616 5062
imp 1900 5063
all 5064
all 5065
all 5066
spec 3751 902 3833
spec 5067 757 5068
spec 5041 112 5069
spec 4998 17 5070
spec 4956 1 5071
mp 1900 5072 3840
mp 3453 5073 2753
mp 4911 5074 2753
imp 3857 1445
* 2779 750
+ 5077 1
= 5078 3960
imp 5079 89
imp 3867 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 3862 5085
imp 5086 89
imp 5076 5087
imp 5088 89
imp 3857 2797
* 2779 902
+ 5091 1
= 5092 3951
imp 5093 89
imp 3867 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 3862 5099
imp 5100 89
imp 5090 5101
imp 5102 89
imp 3989 2631
* 3863 935
+ 5105 1
= 5106 3885
imp 5107 89
imp 3998 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 3994 5113
imp 5114 89
imp 5104 5115
imp 5116 89
imp 3989 2547
* 3863 757
+ 5119 1
= 5120 3870
imp 5121 89
imp 3998 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 3994 5127
imp 5128 89
imp 5118 5129
imp 5130 89
imp 1689 2685
= 1754 757
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 1753 5137
imp 5138 89
imp 1695 5139
imp 5140 89
imp 5132 5141
imp 5142 89
imp 5143 4943
imp 3453 5144
imp 3454 5145
imp 5131 5146
imp 5117 5147
imp 4026 5148
imp 3988 5149
imp 4096 2850
* 3919 1416
+ 5152 1
= 5153 3900
imp 5154 89
imp 4105 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 4101 5160
imp 5161 89
imp 5151 5162
imp 5163 89
imp 4096 2797
* 3919 902
+ 5166 1
= 5167 3951
imp 5168 89
imp 4105 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 4101 5174
imp 5175 89
imp 5165 5176
imp 5177 89
imp 4052 4993
imp 4969 5179
imp 3472 5180
imp 5178 5181
imp 5164 5182
imp 4133 5183
imp 4095 5184
all 5185
imp 4204 2877
* 3922 1469
+ 5188 1
= 5189 4001
imp 5190 89
imp 4213 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 4209 5196
imp 5197 89
imp 5187 5198
imp 5199 89
imp 4204 2631
* 3922 935
+ 5202 1
= 5203 3885
imp 5204 89
imp 4213 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 4209 5210
imp 5211 89
imp 5201 5212
imp 5213 89
imp 4159 5035
imp 3554 5215
imp 5011 5216
imp 5214 5217
imp 5200 5218
imp 4241 5219
imp 4203 5220
all 5221
all 5222
imp 4314 3555
* 3960 1390
+ 5225 1
= 5226 4108
imp 5227 89
imp 4323 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 4319 5233
imp 5234 89
imp 5224 5235
imp 5236 89
= 4354 3900
imp 5238 89
imp 4323 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 4319 5244
imp 5245 89
imp 4352 5246
imp 5247 89
imp 4390 3662
imp 3629 5249
imp 3616 5250
imp 5248 5251
imp 5237 5252
imp 4351 5253
imp 4313 5254
all 5255
all 5256
all 5257
imp 4461 2956
* 3870 3002
+ 5260 1
= 5261 4326
imp 5262 89
imp 4470 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 4466 5268
imp 5269 89
imp 5259 5270
imp 5271 89
= 4487 4216
imp 5273 89
imp 4470 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 4466 5279
imp 5280 89
imp 4485 5281
imp 5282 89
= 4501 4001
imp 5284 89
imp 4470 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 4466 5290
imp 5291 89
imp 4499 5292
imp 5293 89
imp 3693 4542
imp 3693 4544
imp 3693 4546
imp 3693 4548
imp 5298 89
imp 5297 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
imp 5304 89
imp 5295 5305
imp 5306 89
imp 5307 89
imp 4540 5308
imp 5309 89
imp 5310 89
imp 3691 5311
imp 5312 89
imp 4390 5313
imp 4538 5314
imp 3690 5315
imp 5294 5316
imp 5283 5317
imp 5272 5318
imp 4460 5319
all 5320
all 5321
all 5322
all 5323
= 4623 4473
imp 5325 89
imp 4621 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 4617 5331
imp 5332 89
imp 4613 5333
imp 5334 89
= 4638 4326
imp 5336 89
imp 4621 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 4617 5342
imp 5343 89
imp 4636 5344
imp 5345 89
= 4652 4108
imp 5347 89
imp 4621 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 4617 5353
imp 5354 89
imp 4650 5355
imp 5356 89
imp 5357 4700
imp 5346 5358
imp 5335 5359
imp 4611 5360
all 5361
all 5362
all 5363
all 5364
all 5365
= 4748 4624
imp 5367 89
imp 2764 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 2760 5373
imp 5374 89
imp 4746 5375
imp 5376 89
= 4762 4473
imp 5378 89
imp 2764 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 2760 5384
imp 5385 89
imp 3049 5386
imp 5387 89
= 4776 4216
imp 5389 89
imp 2764 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 2760 5395
imp 5396 89
imp 4774 5397
imp 5398 89
imp 5399 4700
imp 5388 5400
imp 5377 5401
imp 4745 5402
all 5403
all 5404
all 5405
all 5406
all 5407
all 5408
imp 4821 4790
all 5410
all 5411
all 5412
all 5413
all 5414
all 5415
all 5416
spec 5417 2779 2753
spec 5409 1639 5418
spec 5366 902 5419
spec 5324 757 5420
spec 5258 359 5421
spec 5223 112 5422
spec 5186 17 5423
spec 5150 1 5424
mp 3950 5425 2753
mp 3896 5426 2753
mp 5103 5427 2753
mp 5089 5428 2753
mp 3453 5429 2753
mp 4911 5430 2753
mp 2915 5431 2753
mp 4910 5075 5432
mp 2986 4883 5433
= 1648 3632
imp 2547 5435
= 1648 3556
imp 2797 5437
imp 2547 89
imp 4887 2958
imp 5439 5440
imp 4887 2960
imp 5439 5442
imp 4887 2961
imp 5439 5444
imp 4887 2964
imp 5439 5446
imp 5447 89
imp 5445 5448
imp 5449 89
imp 5450 89
imp 5443 5451
imp 5452 89
imp 5453 89
imp 5441 5454
imp 5455 89
imp 5456 89
imp 5438 5457
imp 5458 89
imp 5459 89
imp 5436 5460
imp 5461 89
imp 268 4914
imp 3429 5463
imp 4887 5464
imp 268 4918
imp 3429 5466
imp 4887 5467
imp 2573 4914
imp 3429 5469
imp 4887 5470
imp 2573 4925
imp 3429 5472
imp 4887 5473
imp 5474 89
imp 5471 5475
imp 5476 89
imp 5477 89
imp 5468 5478
imp 5479 89
imp 5480 89
imp 5465 5481
imp 5482 89
imp 5483 89
imp 4884 5484
imp 5485 89
imp 5486 89
imp 4886 5487
imp 5488 89
imp 5472 89
imp 5469 5490
imp 5491 89
imp 5492 89
imp 5466 5493
imp 5494 89
imp 5495 89
imp 5463 5496
imp 5497 89
imp 5489 5498
imp 3453 5499
imp 4911 5500
imp 1900 5501
imp 2631 3557
imp 1328 297
imp 3428 5504
imp 3429 5505
imp 1328 3022
imp 3428 5507
imp 3429 5508
imp 2555 297
imp 3428 5510
imp 3429 5511
imp 2555 3025
imp 3428 5513
imp 3429 5514
imp 5515 89
imp 5512 5516
imp 5517 89
imp 5518 89
imp 5509 5519
imp 5520 89
imp 5521 89
imp 5506 5522
imp 5523 89
imp 5524 89
imp 4912 5525
imp 5526 89
imp 5527 89
imp 5503 5528
imp 5529 89
imp 5513 89
imp 5510 5531
imp 5532 89
imp 5533 89
imp 5507 5534
imp 5535 89
imp 5536 89
imp 5504 5537
imp 5538 89
imp 5530 5539
imp 4969 5540
imp 3453 5541
imp 1900 5542
all 5543
= 17 935
imp 1689 5545
= 2638 1416
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 2637 5551
imp 5552 89
imp 1695 5553
imp 5554 89
imp 5546 5555
imp 5556 89
imp 2850 3557
imp 3428 5013
imp 3428 5015
imp 3428 5017
imp 3428 5019
imp 5562 89
imp 5561 5563
imp 5564 89
imp 5565 89
imp 5560 5566
imp 5567 89
imp 5568 89
imp 5559 5569
imp 5570 89
imp 5571 89
imp 5012 5572
imp 5573 89
imp 5574 89
imp 5558 5575
imp 5576 89
imp 5577 3671
imp 3554 5578
imp 5557 5579
imp 1900 5580
all 5581
all 5582
= 17 1416
imp 1689 5584
= 2638 1469
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 2637 5590
imp 5591 89
imp 1695 5592
imp 5593 89
imp 5585 5594
imp 5595 89
imp 3478 3694
imp 3478 3696
imp 3478 3698
imp 3478 3700
imp 5600 89
imp 5599 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 5597 5607
imp 5608 89
imp 5609 89
imp 3692 5610
imp 5611 89
imp 5612 89
imp 4970 5613
imp 5614 89
imp 5615 3671
imp 2666 5616
imp 5596 5617
imp 1900 5618
all 5619
all 5620
all 5621
spec 3751 750 3833
spec 5622 757 5623
spec 5583 5 5624
spec 5544 17 5625
spec 5502 1648 5626
mp 1900 5627 3840
mp 3856 5628 2753
mp 4911 5629 2753
= 1648 3002
imp 1689 5631
s 3002
+ 5633 1
= 5634 450
imp 5635 89
all 5636
imp 5637 89
+ 1700 3002
= 5639 1639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5638 5644
imp 5645 89
imp 1695 5646
imp 5647 89
imp 5632 5648
imp 5649 89
imp 3857 3003
* 2779 1639
+ 5652 1
= 5653 3922
imp 5654 89
imp 3867 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 3862 5660
imp 5661 89
imp 5651 5662
imp 5663 89
imp 3989 3857
* 3863 2779
+ 5666 1
= 5667 3960
imp 5668 89
imp 3998 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 3994 5674
imp 5675 89
imp 5665 5676
imp 5677 89
= 1 1639
imp 1689 5679
= 1754 2779
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 1753 5685
imp 5686 89
imp 1695 5687
imp 5688 89
imp 5680 5689
imp 5690 89
imp 5691 5489
imp 3453 5692
imp 4911 5693
imp 5678 5694
imp 5117 5695
imp 4040 5696
imp 3988 5697
imp 4096 3989
* 3919 3863
+ 5700 1
= 5701 3870
imp 5702 89
imp 4105 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 4101 5708
imp 5709 89
imp 5699 5710
imp 5711 89
= 1 2779
imp 1689 5713
= 1754 3863
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 1753 5719
imp 5720 89
imp 1695 5721
imp 5722 89
imp 5714 5723
imp 5724 89
imp 5725 5530
imp 4969 5726
imp 3453 5727
imp 5712 5728
imp 5164 5729
imp 4147 5730
imp 4095 5731
all 5732
imp 4204 4096
* 3922 3919
+ 5735 1
= 5736 3951
imp 5737 89
imp 4213 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 4209 5743
imp 5744 89
imp 5734 5745
imp 5746 89
= 1 3863
imp 1689 5748
= 1754 3919
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 1753 5754
imp 5755 89
imp 1695 5756
imp 5757 89
imp 5749 5758
imp 5759 89
imp 5760 5577
imp 3554 5761
imp 5557 5762
imp 5747 5763
imp 5200 5764
imp 4255 5765
imp 4203 5766
all 5767
all 5768
imp 4314 2877
* 3960 1469
+ 5771 1
= 5772 4001
imp 5773 89
imp 4323 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 4319 5779
imp 5780 89
imp 5770 5781
imp 5782 89
= 4354 3885
imp 5784 89
imp 4323 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 4319 5790
imp 5791 89
imp 4352 5792
imp 5793 89
imp 3478 3637
imp 3478 3640
imp 3478 3643
imp 3478 3646
imp 5798 89
imp 5797 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
imp 5795 5805
imp 5806 89
imp 5807 89
imp 3634 5808
imp 5809 89
imp 5810 89
imp 4970 5811
imp 5812 89
imp 4390 5813
imp 3629 5814
imp 5596 5815
imp 5794 5816
imp 5237 5817
imp 5783 5818
imp 4313 5819
all 5820
all 5821
all 5822
imp 4461 3555
* 3870 1390
+ 5825 1
= 5826 4108
imp 5827 89
imp 4470 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 4466 5833
imp 5834 89
imp 5824 5835
imp 5836 89
= 4501 3900
imp 5838 89
imp 4470 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 4466 5844
imp 5845 89
imp 4499 5846
imp 5847 89
imp 3562 4542
imp 3562 4544
imp 3562 4546
imp 3562 4548
imp 5852 89
imp 5851 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 89
imp 5849 5859
imp 5860 89
imp 5861 89
imp 4540 5862
imp 5863 89
imp 5864 89
imp 3558 5865
imp 5866 89
imp 4390 5867
imp 4538 5868
imp 5011 5869
imp 5848 5870
imp 5283 5871
imp 5837 5872
imp 4460 5873
all 5874
all 5875
all 5876
all 5877
= 4623 4216
imp 5879 89
imp 4621 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 4617 5885
imp 5886 89
imp 4613 5887
imp 5888 89
= 4652 4001
imp 5890 89
imp 4621 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 4617 5896
imp 5897 89
imp 4650 5898
imp 5899 89
imp 5900 4700
imp 5346 5901
imp 5889 5902
imp 4611 5903
all 5904
all 5905
all 5906
all 5907
all 5908
= 4748 4326
imp 5910 89
imp 2764 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 2760 5916
imp 5917 89
imp 4746 5918
imp 5919 89
= 4776 4108
imp 5921 89
imp 2764 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 2760 5927
imp 5928 89
imp 4774 5929
imp 5930 89
imp 5931 4700
imp 5388 5932
imp 5920 5933
imp 4745 5934
all 5935
all 5936
all 5937
all 5938
all 5939
all 5940
= 4748 4473
imp 5942 89
imp 2764 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 2760 5948
imp 5949 89
imp 4746 5950
imp 5951 89
imp 4773 5400
imp 5952 5953
imp 4821 5954
all 5955
all 5956
all 5957
all 5958
all 5959
all 5960
all 5961
spec 5962 2779 2753
spec 5941 1639 5963
spec 5909 750 5964
spec 5878 757 5965
spec 5823 3002 5966
spec 5769 5 5967
spec 5733 17 5968
spec 5698 1648 5969
mp 3950 5970 2753
mp 3881 5971 2753
mp 5103 5972 2753
mp 5664 5973 2753
mp 3856 5974 2753
mp 4911 5975 2753
mp 5650 5976 2753
mp 5462 5630 5977
mp 2973 5434 5978
= 1416 48
imp 2850 5980
= 1416 3425
imp 1445 5982
imp 4678 2940
imp 3428 5984
imp 4678 2942
imp 3428 5986
imp 4678 2943
imp 3428 5988
imp 4678 2946
imp 3428 5990
imp 5991 89
imp 5989 5992
imp 5993 89
imp 5994 89
imp 5987 5995
imp 5996 89
imp 5997 89
imp 5985 5998
imp 5999 89
imp 6000 89
imp 5983 6001
imp 6002 89
imp 6003 89
imp 5981 6004
imp 6005 89
imp 2547 3476
imp 5439 3021
imp 3478 6008
imp 5439 3023
imp 3478 6010
imp 5439 3024
imp 3478 6012
imp 5439 3026
imp 3478 6014
imp 6015 89
imp 6013 6016
imp 6017 89
imp 6018 89
imp 6011 6019
imp 6020 89
imp 6021 89
imp 6009 6022
imp 6023 89
imp 6024 89
imp 6007 6025
imp 6026 89
imp 6027 89
imp 4970 6028
imp 6029 89
imp 6030 3035
imp 3856 6031
imp 3472 6032
imp 1900 6033
= 5 757
imp 1689 6035
= 2655 902
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 2654 6041
imp 6042 89
imp 1695 6043
imp 6044 89
imp 6036 6045
imp 6046 89
imp 2797 3560
imp 4887 3563
imp 3562 6049
imp 4887 3566
imp 3562 6051
imp 4887 3569
imp 3562 6053
imp 4887 3572
imp 3562 6055
imp 6056 89
imp 6054 6057
imp 6058 89
imp 6059 89
imp 6052 6060
imp 6061 89
imp 6062 89
imp 6050 6063
imp 6064 89
imp 6065 89
imp 6048 6066
imp 6067 89
imp 6068 89
imp 3558 6069
imp 6070 89
imp 6071 3598
imp 6047 6072
imp 3541 6073
imp 1900 6074
all 6075
= 5 902
imp 1689 6077
= 2655 935
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 2654 6083
imp 6084 89
imp 1695 6085
imp 6086 89
imp 6078 6087
imp 6088 89
imp 3429 3636
imp 3635 6090
imp 3429 3639
imp 3635 6092
imp 3429 3642
imp 3635 6094
imp 3429 3645
imp 3635 6096
imp 6097 89
imp 6095 6098
imp 6099 89
imp 6100 89
imp 6093 6101
imp 6102 89
imp 6103 89
imp 6091 6104
imp 6105 89
imp 6106 89
imp 4884 6107
imp 6108 89
imp 6109 89
imp 3631 6110
imp 6111 89
imp 6112 3671
imp 6089 6113
imp 3616 6114
imp 1900 6115
all 6116
all 6117
spec 3723 359 3834
spec 6118 127 6119
spec 6076 1 6120
spec 6034 1416 6121
mp 1900 6122 3840
mp 3454 6123 2753
mp 2915 6124 2753
= 1416 1469
imp 1689 6126
s 1469
+ 6128 1
= 6129 450
imp 6130 89
all 6131
imp 6132 89
+ 1700 1469
= 6134 1390
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6133 6139
imp 6140 89
imp 1695 6141
imp 6142 89
imp 6127 6143
imp 6144 89
imp 3857 3555
* 2779 1390
+ 6147 1
= 6148 3919
imp 6149 89
imp 3867 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 3862 6155
imp 6156 89
imp 6146 6157
imp 6158 89
imp 3989 3630
* 3863 1648
+ 6161 1
= 6162 3922
imp 6163 89
imp 3998 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 3994 6169
imp 6170 89
imp 6160 6171
imp 6172 89
= 1 1390
imp 1689 6174
= 1754 1648
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 1753 6180
imp 6181 89
imp 1695 6182
imp 6183 89
imp 6175 6184
imp 6185 89
imp 6186 6030
imp 3856 6187
imp 3472 6188
imp 6173 6189
imp 5131 6190
imp 4012 6191
imp 3988 6192
imp 4096 2956
* 3919 3002
+ 6195 1
= 6196 3960
imp 6197 89
imp 4105 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 4101 6203
imp 6204 89
imp 6194 6205
imp 6206 89
= 1 1648
imp 1689 6208
= 1754 3002
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 1753 6214
imp 6215 89
imp 1695 6216
imp 6217 89
imp 6209 6218
imp 6219 89
imp 6220 6071
imp 6047 6221
imp 3541 6222
imp 6207 6223
imp 5178 6224
imp 4119 6225
imp 4095 6226
all 6227
imp 4204 3003
* 3922 1639
+ 6230 1
= 6231 3870
imp 6232 89
imp 4213 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 4209 6238
imp 6239 89
imp 6229 6240
imp 6241 89
= 1 3002
imp 1689 6243
= 1754 1639
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 1753 6249
imp 6250 89
imp 1695 6251
imp 6252 89
imp 6244 6253
imp 6254 89
imp 6255 6112
imp 6089 6256
imp 3616 6257
imp 6242 6258
imp 5214 6259
imp 4227 6260
imp 4203 6261
all 6262
all 6263
imp 4314 2850
* 3960 1416
+ 6266 1
= 6267 3900
imp 6268 89
imp 4323 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 4319 6274
imp 6275 89
imp 6265 6276
imp 6277 89
= 4354 3951
imp 6279 89
imp 4323 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 4319 6285
imp 6286 89
imp 4352 6287
imp 6288 89
imp 2850 3633
imp 3428 3636
imp 3693 6291
imp 3428 3639
imp 3693 6293
imp 3428 3642
imp 3693 6295
imp 3428 3645
imp 3693 6297
imp 6298 89
imp 6296 6299
imp 6300 89
imp 6301 89
imp 6294 6302
imp 6303 89
imp 6304 89
imp 6292 6305
imp 6306 89
imp 6307 89
imp 6290 6308
imp 6309 89
imp 6310 89
imp 3691 6311
imp 6312 89
imp 4390 6313
imp 4969 6314
imp 3690 6315
imp 6289 6316
imp 6278 6317
imp 4337 6318
imp 4313 6319
all 6320
all 6321
all 6322
= 4487 4001
imp 6324 89
imp 4470 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 4466 6330
imp 6331 89
imp 4485 6332
imp 6333 89
= 4501 3885
imp 6335 89
imp 4470 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 4466 6341
imp 6342 89
imp 4499 6343
imp 6344 89
imp 6345 4567
imp 6334 6346
imp 4484 6347
imp 4460 6348
all 6349
all 6350
all 6351
all 6352
= 4638 4108
imp 6354 89
imp 4621 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 4617 6360
imp 6361 89
imp 4636 6362
imp 6363 89
= 4652 3900
imp 6365 89
imp 4621 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 4617 6371
imp 6372 89
imp 4650 6373
imp 6374 89
imp 6375 4700
imp 6364 6376
imp 4635 6377
imp 4611 6378
all 6379
all 6380
all 6381
all 6382
all 6383
= 4762 4216
imp 6385 89
imp 2764 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 2760 6391
imp 6392 89
imp 3049 6393
imp 6394 89
= 4776 4001
imp 6396 89
imp 2764 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 2760 6402
imp 6403 89
imp 4774 6404
imp 6405 89
imp 6406 4700
imp 6395 6407
imp 4760 6408
imp 4745 6409
all 6410
all 6411
all 6412
all 6413
all 6414
all 6415
= 4762 4326
imp 6417 89
imp 2764 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 2760 6423
imp 6424 89
imp 3049 6425
imp 6426 89
imp 6427 5932
imp 4833 6428
imp 4821 6429
all 6430
all 6431
all 6432
all 6433
all 6434
all 6435
all 6436
spec 6437 2779 2753
spec 6416 1639 6438
spec 6384 935 6439
spec 6353 359 6440
spec 6323 1469 6441
spec 6264 127 6442
spec 6228 1 6443
spec 6193 1416 6444
mp 3950 6445 2753
mp 3911 6446 2753
mp 5089 6447 2753
imp 191 3630
* 5 1648
+ 6450 1
= 6451 3922
imp 6452 89
imp 336 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 223 6458
imp 6459 89
imp 6449 6460
imp 6461 89
s 1639
+ 6463 1
= 6464 3925
imp 6465 89
all 6466
imp 6467 89
+ 3930 1639
= 17 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 89
imp 3918 6477
imp 6478 89
imp 6479 89
imp 466 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
s 2779
+ 6489 1
= 6490 3963
imp 6491 89
all 6492
imp 6493 89
+ 3968 2779
= 17 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6494 6500
imp 6501 89
imp 6502 89
imp 3958 6503
imp 6504 89
imp 6505 89
imp 466 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
= 380 3963
imp 6515 89
all 6516
imp 6517 89
+ 3968 112
= 17 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
imp 6526 89
imp 3958 6527
imp 6528 89
imp 6529 89
imp 466 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
= 1648 1
imp 6538 6539
imp 6514 6540
= 358 4070
imp 6542 89
all 6543
imp 6544 89
+ 4075 127
= 17 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6545 6551
imp 6552 89
imp 6553 89
imp 4066 6554
imp 6555 89
imp 6556 89
imp 466 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
= 380 4070
imp 6566 89
all 6567
imp 6568 89
+ 4075 112
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6577 89
imp 4066 6578
imp 6579 89
imp 6580 89
imp 466 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 104
imp 6565 6590
all 6591
imp 1162 1410
all 6593
all 6594
imp 6595 1233
imp 6596 89
imp 6597 89
imp 466 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6595 1197
imp 6607 89
imp 6608 89
imp 466 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 104
imp 6606 6618
all 6619
all 6620
spec 1249 450 2753
spec 6621 2779 6622
spec 6592 1390 6623
spec 6541 1639 6624
mp 6488 6625 2753
mp 3950 6626 2753
subst 6462 1390 1639 6627 2753
mp 6159 6448 6628
mp 3454 6629 2753
mp 2915 6630 2753
mp 6145 6631 2753
mp 6006 6125 6632
mp 2955 5979 6633
mp 2938 2753 6634
intro 6635
gen 6636
mp 2917 2933 6637
intro 6638
dne 6639
mp 2937 2753 6640
intro 6641
gen 6642
mp 2917 2933 6643
intro 6644
dne 6645
mp 2936 2753 6646
intro 6647
gen 6648
mp 2917 2933 6649
intro 6650
dne 6651
mp 2935 2753 6652
intro 6653
gen 6654
mp 2917 2933 6655
intro 6656
dne 6657
mp 2934 2753 6658
intro 6659
gen 6660
mp 2917 2933 6661
intro 6662
dne 6663
mp 2903 2753 6664
intro 6665
gen 6666
mp 2901 2902 6667
intro 6668
dne 6669
mp 2876 2753 6670
intro 6671
gen 6672
mp 2874 2875 6673
intro 6674
dne 6675
mp 2849 2753 6676
intro 6677
gen 6678
mp 2847 2848 6679
intro 6680
dne 6681
mp 2823 2753 6682
intro 6683
gen 6684
mp 2821 2822 6685
intro 6686
dne 6687
mp 2796 2753 6688
intro 6689
gen 6690
mp 2778 2795 6691
intro 6692
dne 6693
intro 6694
intro 6695
intro 6696
intro 6697
intro 6698
intro 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
gen 6705
gen 6706
mp 1850 2755 6707
intro 6708
intro 6709
intro 6710
intro 6711
gen 6712
gen 6713
gen 6714
gen 6715
gen 6716
gen 6717
gen 6718
intro 6719
mp 2706 2753 2753
intro 6721
intro 6722
mp 2708 2753 6723
intro 6724
dne 6725
mp 2703 2753 2753
intro 6727
intro 6728
mp 2705 6726 6729
intro 6730
dne 6731
mp 2679 2753 2753
intro 6733
intro 6734
mp 2702 6732 6735
intro 6736
dne 6737
mp 2673 6738 2753
mp 2674 6739 2753
mp 268 6740 2753
mp 269 6741 2753
mp 2675 2753 6742
intro 6743
* 757 1
= 6745 935
refl 17
law 6747
subst 311 17 0 2753 6748
* 757 0
= 6750 1
refl 902
law 6752
subst 4256 902 0 2753 6753
mul0 750
law 6755
subst 6751 0 902 6754 6756
subst 6746 0 17 6749 6757
mp 2672 2753 2753
intro 6759
intro 6760
mp 2705 6726 6761
intro 6762
dne 6763
mp 1328 6764 2753
subst 104 2670 902 6758 6765
mp 2675 2753 6766
intro 6767
mp 2674 6744 6768
intro 6769
dne 6770
mp 2675 2753 6771
intro 6772
* 902 1
= 6774 935
refl 5
law 6776
subst 331 5 0 2753 6777
* 902 0
= 6779 1
mul0 757
law 6781
subst 6780 0 902 6754 6782
subst 6775 0 5 6778 6783
mp 2669 2753 2753
intro 6785
intro 6786
mp 2708 2753 6787
intro 6788
dne 6789
mp 1446 6790 2753
subst 104 2667 902 6784 6791
mp 2675 2753 6792
intro 6793
mp 2673 6773 6794
intro 6795
dne 6796
intro 6797
intro 6798
mp 2677 2753 6799
mp 2700 2753 2753
intro 6801
intro 6802
mp 2702 6732 6803
intro 6804
dne 6805
mp 2684 2753 2753
intro 6807
intro 6808
mp 2699 6806 6809
intro 6810
dne 6811
mp 2673 6812 2753
mp 2674 6813 2753
mp 268 6814 2753
mp 2590 6815 2753
mp 2680 2753 6816
intro 6817
= 0 51
= 219 51
imp 6820 89
all 6821
imp 6822 89
imp 2531 89
imp 223 6824
spec 189 0 2753
spec 6825 51 6826
spec 229 0 2753
mp 6823 6827 6828
imp 1689 269
= 2655 0
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 2654 6835
imp 6836 89
imp 1695 6837
imp 6838 89
imp 6830 6839
imp 6840 89
imp 1689 191
= 1754 0
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 1753 6847
imp 6848 89
imp 1695 6849
imp 6850 89
imp 6842 6851
imp 6852 89
imp 6853 191
spec 2495 450 2753
spec 6854 5 6855
imp 1689 402
= 2638 5
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 2637 6862
imp 6863 89
imp 1695 6864
imp 6865 89
imp 6857 6866
imp 6867 89
subst 6868 112 0 2753 2753
mp 6841 6856 6869
subst 331 5 0 6870 6777
subst 2531 5 51 2753 6871
mp 6819 6829 6872
intro 6873
dne 6874
mp 2680 2753 6875
intro 6876
mp 2674 6818 6877
intro 6878
dne 6879
mp 2680 2753 6880
intro 6881
= 6774 902
subst 331 5 51 2753 6777
spec 53 757 2753
subst 6883 51 5 6884 6885
subst 104 2667 757 6886 6791
mp 2680 2753 6887
intro 6888
mp 2673 6882 6889
intro 6890
dne 6891
intro 6892
intro 6893
mp 2682 2753 6894
mp 2697 2753 2753
intro 6896
intro 6897
mp 2699 6806 6898
intro 6899
dne 6900
mp 2689 2753 2753
intro 6902
intro 6903
mp 2696 6901 6904
intro 6905
dne 6906
mp 2673 6907 2753
mp 2674 6908 2753
mp 2573 6909 2753
mp 269 6910 2753
mp 2685 2753 6911
intro 6912
= 6745 757
subst 311 17 51 2753 6748
spec 53 750 2753
subst 6914 51 17 6915 6916
subst 104 2670 750 6917 6765
mp 2685 2753 6918
intro 6919
mp 2674 6913 6920
intro 6921
dne 6922
mp 2685 2753 6923
intro 6924
imp 1689 268
= 2638 0
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 2637 6931
imp 6932 89
imp 1695 6933
imp 6934 89
imp 6926 6935
imp 6936 89
spec 6854 17 6855
imp 1689 1766
= 1701 5
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 1699 6944
imp 6945 89
imp 1695 6946
imp 6947 89
imp 6939 6948
imp 6949 89
subst 6950 127 0 2753 2753
mp 6937 6938 6951
subst 311 17 0 6952 6748
subst 2531 17 51 2753 6953
mp 6819 6829 6954
intro 6955
dne 6956
mp 2685 2753 6957
intro 6958
mp 2673 6925 6959
intro 6960
dne 6961
intro 6962
intro 6963
mp 2687 2753 6964
mp 2694 2753 2753
intro 6966
intro 6967
mp 2696 6901 6968
intro 6969
dne 6970
mp 2673 6971 2753
mp 2674 6972 2753
mp 2573 6973 2753
mp 2590 6974 2753
mp 2690 2753 6975
intro 6976
mp 2690 2753 6875
intro 6978
mp 2674 6977 6979
intro 6980
dne 6981
mp 2690 2753 6982
intro 6983
mp 2690 2753 6957
intro 6985
mp 2673 6984 6986
intro 6987
dne 6988
intro 6989
intro 6990
mp 2692 6965 6991
intro 6992
mp 2712 6895 6993
intro 6994
mp 2715 6800 6995
intro 6996
intro 6997
intro 6998
intro 6999
intro 7000
gen 7001
gen 7002
gen 7003
gen 7004
gen 7005
gen 7006
gen 7007
gen 7008
gen 7009
mp 2731 6720 7010
intro 7011
mp 2613 2753 2753
intro 7013
intro 7014
mp 2615 2753 7015
intro 7016
dne 7017
mp 2610 2753 2753
intro 7019
intro 7020
mp 2612 7018 7021
intro 7022
dne 7023
mp 2607 2753 2753
intro 7025
intro 7026
mp 2609 7024 7027
intro 7028
dne 7029
mp 2553 7030 2753
mp 2573 7031 2753
refl 1
law 7033
subst 1748 1 51 7032 7034
mp 2598 2753 2753
intro 7036
intro 7037
mp 2600 2753 7038
intro 7039
dne 7040
mp 2595 2753 2753
intro 7042
intro 7043
mp 2597 7041 7044
intro 7045
dne 7046
mp 2592 2753 2753
intro 7048
intro 7049
mp 2594 7047 7050
intro 7051
dne 7052
mp 2555 7053 2753
mp 2569 7054 2753
subst 402 51 1 7035 7055
intro 7056
mp 2581 2753 2753
intro 7058
intro 7059
mp 2583 2753 7060
intro 7061
dne 7062
mp 2578 2753 2753
intro 7064
intro 7065
mp 2580 7063 7066
intro 7067
dne 7068
mp 2575 2753 2753
intro 7070
intro 7071
mp 2577 7069 7072
intro 7073
dne 7074
mp 2550 7075 2753
mp 2569 7076 2753
mp 2573 7057 7077
intro 7078
mp 2563 2753 2753
intro 7080
intro 7081
mp 2565 2753 7082
intro 7083
dne 7084
mp 2560 2753 2753
intro 7086
intro 7087
mp 2562 7085 7088
intro 7089
dne 7090
mp 2557 2753 2753
intro 7092
intro 7093
mp 2559 7091 7094
intro 7095
dne 7096
mp 2553 7097 2753
mp 2550 7098 2753
mp 2555 7079 7099
intro 7100
= 8 750
imp 7102 89
all 7103
imp 7104 89
= 359 1
imp 7105 7106
imp 3317 7107
spec 214 127 2753
spec 7108 51 7109
mp 2248 7110 2753
= 0 127
imp 7112 89
= 2 359
imp 7114 89
all 7115
imp 7116 89
imp 6824 223
imp 97 7118
spec 210 0 2753
spec 7119 127 7120
spec 97 127 2753
mp 7117 7121 7122
subst 191 0 127 2753 3840
mp 1446 2753 7124
intro 7125
mp 7113 7123 7126
mp 2230 7111 7127
mp 2569 7101 7128
mp 104 2753 7129
intro 7130
mp 2605 2753 2753
intro 7132
intro 7133
mp 2609 7024 7134
intro 7135
dne 7136
mp 2553 7137 2753
mp 268 7138 2753
subst 1748 1 0 7139 7034
mp 2589 2753 2753
intro 7141
intro 7142
mp 2594 7047 7143
intro 7144
dne 7145
mp 2555 7146 2753
mp 1446 7147 2753
subst 402 0 1 7140 7148
intro 7149
mp 2572 2753 2753
intro 7151
intro 7152
mp 2577 7069 7153
intro 7154
dne 7155
mp 2550 7156 2753
mp 1446 7157 2753
mp 268 7150 7158
intro 7159
mp 2555 7160 7099
mp 104 2753 7161
intro 7162
mp 2673 7131 7163
intro 7164
dne 7165
intro 7166
= 2537 5
imp 7168 89
all 7169
imp 7170 89
= 8 757
imp 7172 89
all 7173
imp 7174 89
= 750 1
imp 7175 7176
imp 7171 7177
spec 214 359 2753
spec 7178 51 7179
mp 2546 7180 2753
= 0 359
imp 7182 89
= 2 750
imp 7184 89
all 7185
imp 7186 89
spec 7119 359 7120
spec 97 359 2753
mp 7187 7188 7189
subst 191 0 359 2753 3840
mp 1445 2753 7191
intro 7192
mp 7183 7190 7193
mp 1451 7181 7194
mp 2550 7167 7195
mp 104 2753 7196
intro 7197
mp 2588 2753 2753
intro 7199
intro 7200
mp 2597 7041 7201
intro 7202
dne 7203
mp 1328 7204 2753
mp 2569 7205 2753
subst 402 0 1 7140 7206
intro 7207
mp 2571 2753 2753
intro 7209
intro 7210
mp 2580 7063 7211
intro 7212
dne 7213
mp 1445 7214 2753
mp 2569 7215 2753
mp 268 7208 7216
intro 7217
mp 2554 2753 2753
intro 7219
intro 7220
mp 2559 7091 7221
intro 7222
dne 7223
mp 2553 7224 2753
mp 1445 7225 2753
mp 1328 7218 7226
intro 7227
mp 2569 7228 7128
mp 104 2753 7229
intro 7230
mp 2586 2753 2753
intro 7232
intro 7233
mp 2600 2753 7234
intro 7235
dne 7236
mp 1328 7237 2753
mp 1446 7238 2753
subst 402 0 1 7140 7239
intro 7240
mp 2568 2753 2753
intro 7242
intro 7243
mp 2583 2753 7244
intro 7245
dne 7246
mp 1445 7247 2753
mp 1446 7248 2753
mp 268 7241 7249
intro 7250
mp 1328 7251 7226
mp 104 2753 7252
intro 7253
mp 2673 7231 7254
intro 7255
dne 7256
mp 104 2753 7257
intro 7258
mp 4678 7198 7259
intro 7260
dne 7261
intro 7262
= 3044 5
imp 7264 89
all 7265
imp 7266 89
= 8 902
imp 7268 89
all 7269
imp 7270 89
= 757 1
imp 7271 7272
imp 7267 7273
spec 214 750 2753
spec 7274 51 7275
mp 2541 7276 2753
= 0 750
imp 7278 89
= 2 757
imp 7280 89
all 7281
imp 7282 89
spec 7119 750 7120
spec 97 750 2753
mp 7283 7284 7285
subst 191 0 750 2753 3840
mp 2547 2753 7287
intro 7288
mp 7279 7286 7289
mp 2760 7277 7290
mp 2553 7263 7291
mp 104 2753 7292
intro 7293
mp 2604 2753 2753
intro 7295
intro 7296
mp 2612 7018 7297
intro 7298
dne 7299
mp 2547 7300 2753
mp 2573 7301 2753
subst 1748 1 0 7302 7034
subst 402 0 1 7303 7206
intro 7304
mp 2573 7305 7077
intro 7306
mp 2552 2753 2753
intro 7308
intro 7309
mp 2562 7085 7310
intro 7311
dne 7312
mp 2547 7313 2753
mp 2550 7314 2753
mp 1328 7307 7315
intro 7316
mp 2569 7317 7128
mp 104 2753 7318
intro 7319
mp 2602 2753 2753
intro 7321
intro 7322
mp 2615 2753 7323
intro 7324
dne 7325
mp 2547 7326 2753
mp 268 7327 2753
subst 1748 1 0 7328 7034
subst 402 0 1 7329 7239
intro 7330
mp 268 7331 7158
intro 7332
mp 1328 7333 7315
mp 104 2753 7334
intro 7335
mp 2673 7320 7336
intro 7337
dne 7338
intro 7339
mp 2550 7340 7195
mp 104 2753 7341
intro 7342
subst 402 0 1 7329 7206
intro 7344
mp 268 7345 7216
intro 7346
mp 2549 2753 2753
intro 7348
intro 7349
mp 2565 2753 7350
intro 7351
dne 7352
mp 2547 7353 2753
mp 1445 7354 2753
mp 1328 7347 7355
intro 7356
mp 2569 7357 7128
mp 104 2753 7358
intro 7359
mp 268 7331 7249
intro 7361
mp 1328 7362 7355
mp 104 2753 7363
intro 7364
mp 2673 7360 7365
intro 7366
dne 7367
mp 104 2753 7368
intro 7369
mp 4678 7343 7370
intro 7371
dne 7372
mp 104 2753 7373
intro 7374
mp 5439 7294 7375
intro 7376
dne 7377
intro 7378
intro 7379
intro 7380
intro 7381
intro 7382
intro 7383
intro 7384
gen 7385
gen 7386
gen 7387
gen 7388
gen 7389
gen 7390
gen 7391
mp 2630 7012 7392
intro 7393
imp 336 2535
all 7395
all 7396
= 7 6
imp 7398 89
all 7399
imp 7400 89
= 7 168
imp 7402 89
all 7403
imp 7404 89
imp 7405 2535
spec 7396 193 2753
spec 7406 1 7407
spec 92 193 2753
mp 7401 7408 7409
gen 7410
intro 7411
all 7406
imp 7396 7413
all 7414
= 7 0
imp 7416 89
all 7417
imp 7418 89
imp 7419 2535
all 7420
ind 7396
spec 181 1 2753
imp 97 186
imp 470 7424
= 380 5
imp 7426 89
all 7427
imp 7428 89
imp 108 7429
imp 2321 7430
all 7431
spec 125 193 2753
spec 7432 0 7433
spec 7425 1 7434
mp 7419 7435 2753
spec 97 1 2753
mp 97 7436 7437
mp 180 7423 7438
intro 7439
dne 7440
intro 7441
gen 7442
mp 7421 7422 7443
+ 1868 1
= 7445 112
imp 7446 89
imp 1753 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 1695 7452
imp 7453 89
imp 6842 7454
imp 7455 89
imp 7456 89
all 7457
= 254 127
imp 7459 89
imp 253 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 301 7465
imp 7466 89
imp 297 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
spec 309 5 2753
spec 7472 450 7473
= 112 17
= 1 127
imp 1689 7476
= 1754 359
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 1753 7482
imp 7483 89
imp 1695 7484
imp 7485 89
imp 7477 7486
imp 7487 89
imp 7488 89
all 7489
imp 269 2690
= 337 750
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 336 7496
imp 7497 89
imp 301 7498
imp 7499 89
imp 7491 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
spec 352 112 2753
spec 7505 450 7506
= 127 112
= 359 127
* 450 112
+ 7510 5
* 450 127
+ 7512 17
= 7513 1
* 450 17
+ 7515 1
+ 7510 1
= 7517 359
imp 7518 89
imp 1753 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 1695 7524
imp 7525 89
imp 6926 7526
imp 7527 89
imp 1689 1328
+ 7512 1
= 7530 750
imp 7531 89
imp 1753 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 1695 7537
imp 7538 89
imp 7529 7539
imp 7540 89
imp 2915 7518
imp 7541 7542
= 7516 757
imp 7544 89
imp 1753 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 1695 7550
imp 7551 89
imp 6830 7552
imp 7553 89
= 7445 750
imp 5143 7555
imp 7554 7556
all 7557
imp 268 2680
= 314 902
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 253 7564
imp 7565 89
imp 274 7566
imp 7567 89
imp 7559 7568
imp 7569 89
= 254 757
imp 7570 7571
imp 1838 7572
all 7573
all 7574
spec 425 127 2753
spec 7575 450 7576
spec 7558 17 7577
spec 7543 1 7578
mp 7528 7579 2753
mp 7488 7580 2753
= 2655 7511
= 1457 1469
imp 7583 89
imp 1455 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 1451 7589
imp 7590 89
imp 1447 7591
imp 7592 89
= 280 1416
imp 7594 89
imp 278 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 274 7600
imp 7601 89
imp 270 7602
imp 7603 89
imp 7604 1767
imp 1827 7605
imp 1712 7606
imp 7593 7607
imp 1803 7608
all 7609
all 7610
all 7611
all 7612
all 7613
all 7614
all 7615
= 1457 1390
imp 7617 89
imp 1455 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 1451 7623
imp 7624 89
imp 1447 7625
imp 7626 89
imp 7627 1841
imp 1803 7628
all 7629
all 7630
all 7631
all 7632
all 7633
all 7634
all 7635
= 127 1
imp 7636 7637
= 358 750
imp 7639 89
all 7640
imp 7641 89
imp 1455 2535
spec 7643 112 2753
all 7532
imp 7645 89
= 358 7512
imp 7647 89
all 7648
imp 7649 89
* 450 359
= 1589 7651
imp 7652 89
all 7653
imp 7654 89
+ 7651 1
= 7656 5
imp 7657 89
all 7658
imp 7659 89
= 1589 5
imp 7661 89
all 7662
imp 7663 89
imp 7660 7664
imp 7655 7665
= 1477 17
imp 7667 89
all 7668
imp 7669 89
= 1477 5
imp 7671 89
all 7672
imp 7673 89
imp 108 7674
imp 7670 7675
all 7676
spec 125 231 2753
spec 7677 7510 7678
spec 7666 359 7679
* 51 127
s 7681
+ 7682 1
= 7683 7512
imp 7684 89
all 7685
imp 7686 89
= 358 7682
imp 7688 89
all 7689
imp 7690 89
* 51 359
s 7692
= 1589 7693
imp 7694 89
all 7695
imp 7696 89
+ 7693 1
= 7698 5
imp 7699 89
all 7700
imp 7701 89
imp 7702 7664
imp 7697 7703
* 51 112
s 7705
spec 7677 7706 7678
spec 7704 7510 7707
= 231 7706
= 357 1
imp 7710 7664
spec 110 231 2753
spec 7711 7706 7712
+ 51 112
= 1 7682
= 7682 1
+ 112 51
+ 1 127
= 128 7718
spec 15 112 2753
spec 7719 51 7720
+ 127 51
= 1 7722
= 7722 1
+ 112 0
s 7725
+ 127 0
s 7727
= 7728 193
add0 112
law 7730
refl 7726
law 7732
subst 7729 7725 112 7731 7733
addS 112 0
law 7735
subst 7724 7726 231 7734 7736
refl 7717
law 7738
subst 7723 7717 231 7737 7739
= 7682 193
spec 56 112 2753
refl 7706
law 7743
subst 7741 7705 112 7742 7744
subst 7716 231 7717 7740 7745
subst 7716 7717 7714 7721 7746
subst 7715 7706 7714 7747 7744
subst 7710 7717 7714 7721 7740
subst 7710 7714 7706 7748 7749
mp 7709 7713 7750
mp 7691 7708 7751
= 7530 7512
imp 7753 89
all 7754
imp 7755 89
= 7698 7651
imp 7757 89
all 7758
imp 7759 89
imp 7660 7702
imp 7760 7761
* 51 750
s 7763
+ 7764 1
= 7765 17
imp 7766 89
all 7767
imp 7768 89
= 7765 5
imp 7770 89
all 7771
imp 7772 89
imp 108 7773
imp 7769 7774
all 7775
spec 125 7706 2753
spec 7776 7510 7777
spec 7762 7510 7778
= 128 127
imp 7780 89
all 7781
imp 7782 89
= 7698 1868
imp 7784 89
all 7785
imp 7786 89
imp 3357 7787
imp 2230 7788
imp 2417 7789
* 51 17
s 7791
+ 7792 1
= 7793 1868
imp 7794 89
all 7795
imp 7796 89
imp 108 7797
imp 301 7798
imp 2417 7799
all 7800
= 7793 148
imp 7802 89
all 7803
imp 7804 89
imp 108 7805
imp 301 7806
imp 1949 7807
all 7808
all 7809
spec 442 51 2753
spec 7810 450 7811
spec 7801 112 7812
spec 7790 112 7813
spec 92 450 2753
mp 2417 7814 7815
= 0 112
imp 7817 89
= 2 127
imp 7819 89
all 7820
imp 7821 89
spec 7119 112 7120
spec 97 112 2753
mp 7822 7823 7824
subst 191 0 112 2753 3840
mp 1328 2753 7826
intro 7827
mp 7818 7825 7828
mp 610 7816 7829
spec 92 112 2753
mp 7783 7830 7831
mp 7687 7779 7832
= 7510 7510
= 7512 1
imp 7835 7660
spec 110 7510 2753
spec 7836 7510 7837
refl 7510
law 7839
mp 7834 7838 7840
mp 7756 7833 7841
mp 7687 7752 7842
mp 7650 7680 7843
= 7445 757
imp 7845 89
imp 1753 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 1695 7851
imp 7852 89
imp 6842 7853
imp 7854 89
all 7846
imp 7856 89
imp 7855 7857
= 254 902
imp 7859 89
imp 253 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 301 7865
imp 7866 89
imp 297 7867
imp 7868 89
all 7860
imp 7870 89
imp 7869 7871
all 7872
spec 448 359 2753
spec 7873 450 7874
spec 7858 112 7875
mp 7541 7876 2753
mp 7646 7844 7877
mp 7642 2753 7878
intro 7879
refl 112
law 7881
subst 7476 112 0 2753 7882
subst 1455 0 112 7883 7194
mp 7642 2753 7884
intro 7885
mp 2674 7880 7886
intro 7887
dne 7888
mp 7642 7644 7889
spec 7638 17 7890
+ 51 1469
= 169 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 1410
all 7897
all 7898
+ 51 935
s 7900
* 7901 5
s 7902
= 1415 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 902
= 17 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
imp 7916 89
imp 7899 7917
imp 7918 89
imp 7919 89
imp 466 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
= 1589 7903
imp 7929 89
all 7930
imp 7931 89
+ 7908 359
= 17 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7932 7938
imp 7939 89
imp 7940 89
imp 7899 7941
imp 7942 89
imp 7943 89
imp 466 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 1768
imp 1712 7953
imp 1688 7954
imp 7928 7955
all 7956
all 7957
all 7958
all 7959
all 7960
all 7961
all 7962
imp 1864 1410
all 7964
all 7965
s 450
+ 7967 1
= 7968 1869
imp 7969 89
all 7970
imp 7971 89
+ 1874 450
= 17 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7980 89
imp 7966 7981
imp 7982 89
imp 7983 89
imp 466 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 1689 1446
= 7656 757
imp 7994 89
imp 1753 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 1695 8000
imp 8001 89
imp 7993 8002
imp 8003 89
imp 7555 89
imp 1753 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 1695 8010
imp 8011 89
imp 6842 8012
imp 8013 89
= 1457 3002
imp 8015 89
imp 1455 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 1451 8021
imp 8022 89
imp 1447 8023
imp 8024 89
= 280 1648
imp 8026 89
imp 278 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 274 8032
imp 8033 89
imp 270 8034
imp 8035 89
imp 8036 1767
imp 7952 8037
imp 1712 8038
imp 8025 8039
imp 7928 8040
all 8041
all 8042
all 8043
all 8044
all 8045
all 8046
all 8047
imp 8048 7636
imp 8014 8049
imp 8004 8050
imp 7992 8051
= 7516 902
imp 8053 89
imp 1753 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 1695 8059
imp 8060 89
imp 6830 8061
imp 8062 89
= 1457 1639
imp 8064 89
imp 1455 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 1451 8070
imp 8071 89
imp 1447 8072
imp 8073 89
= 280 3002
imp 8075 89
imp 278 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 274 8081
imp 8082 89
imp 270 8083
imp 8084 89
imp 8085 1767
imp 7952 8086
imp 1712 8087
imp 8074 8088
imp 7928 8089
all 8090
all 8091
all 8092
all 8093
all 8094
all 8095
all 8096
imp 8097 1850
imp 7855 8098
imp 8063 8099
imp 7992 8100
all 8101
= 1589 1869
imp 8103 89
all 8104
imp 8105 89
+ 1874 359
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 8114 89
imp 7966 8115
imp 8116 89
imp 8117 89
imp 466 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
= 280 935
imp 8127 89
imp 278 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 274 8133
imp 8134 89
imp 270 8135
imp 8136 89
= 1070 902
imp 8138 89
imp 278 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 274 8144
imp 8145 89
imp 1069 8146
imp 8147 89
= 1457 2779
imp 8149 89
imp 1455 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 1451 8155
imp 8156 89
imp 1447 8157
imp 8158 89
= 280 1639
imp 8160 89
imp 278 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 274 8166
imp 8167 89
imp 270 8168
imp 8169 89
imp 8170 1767
imp 7952 8171
imp 1712 8172
imp 8159 8173
imp 7928 8174
all 8175
all 8176
all 8177
all 8178
all 8179
all 8180
all 8181
imp 8182 1850
imp 8148 8183
imp 8137 8184
imp 8126 8185
all 8186
all 8187
= 1070 935
imp 8189 89
imp 278 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 274 8195
imp 8196 89
imp 1069 8197
imp 8198 89
= 1457 3863
imp 8200 89
imp 1455 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 1451 8206
imp 8207 89
imp 1447 8208
imp 8209 89
= 280 2779
imp 8211 89
imp 278 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 274 8217
imp 8218 89
imp 270 8219
imp 8220 89
imp 8221 1767
imp 1736 8222
imp 1712 8223
imp 8210 8224
imp 1677 8225
all 8226
all 8227
all 8228
all 8229
all 8230
all 8231
all 8232
imp 8233 1850
imp 8199 8234
imp 7604 8235
imp 1616 8236
all 8237
all 8238
all 8239
= 280 1469
imp 8241 89
imp 278 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 274 8247
imp 8248 89
imp 270 8249
imp 8250 89
= 1457 3919
imp 8252 89
imp 1455 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 1451 8258
imp 8259 89
imp 1447 8260
imp 8261 89
imp 8262 1770
imp 1677 8263
all 8264
all 8265
all 8266
all 8267
all 8268
all 8269
all 8270
imp 8271 1850
imp 1638 8272
imp 8251 8273
imp 1616 8274
all 8275
all 8276
all 8277
all 8278
spec 1859 359 2753
spec 8279 127 8280
spec 8240 51 8281
spec 8188 450 8282
spec 8102 112 8283
spec 8052 17 8284
spec 1894 450 2753
mp 7992 8285 8286
mp 7541 8287 2753
mp 7528 8288 2753
imp 1827 8037
imp 1712 8290
imp 8025 8291
imp 1803 8292
all 8293
all 8294
all 8295
all 8296
all 8297
all 8298
spec 8299 219 2753
gen 8300
mp 7963 8289 8301
mp 7616 7891 8302
subst 7476 112 17 8303 7882
= 7517 7511
= 51 0
imp 8306 1446
= 7 51
imp 8308 89
all 8309
imp 8310 89
+ 7692 1
= 8312 359
imp 8313 89
imp 8311 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 6823 8319
imp 8320 89
imp 8307 8321
imp 8322 89
imp 470 1410
all 8324
all 8325
imp 8326 509
imp 8327 89
imp 8328 89
imp 466 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
= 5 359
imp 1689 8338
= 2655 750
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 2654 8344
imp 8345 89
imp 1695 8346
imp 8347 89
imp 8339 8348
imp 8349 89
imp 8306 1445
+ 7763 1
= 8352 750
imp 8353 89
imp 8311 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 6823 8359
imp 8360 89
imp 8351 8361
imp 8362 89
imp 8306 2547
* 51 757
+ 8365 1
= 8366 757
imp 8367 89
imp 8311 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 6823 8373
imp 8374 89
imp 8364 8375
imp 8376 89
= 17 750
imp 1689 8378
= 2638 757
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 2637 8384
imp 8385 89
imp 1695 8386
imp 8387 89
imp 8379 8388
imp 8389 89
imp 2915 402
imp 8363 8391
imp 8337 8392
imp 8390 8393
imp 8377 8394
imp 8337 8395
imp 8306 2797
* 51 902
+ 8398 1
= 8399 902
imp 8400 89
imp 8311 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 6823 8406
imp 8407 89
imp 8397 8408
imp 8409 89
= 112 757
imp 1689 8411
= 1701 902
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 1699 8417
imp 8418 89
imp 1695 8419
imp 8420 89
imp 8412 8421
imp 8422 89
imp 8306 269
+ 7791 1
= 8425 757
imp 8426 89
imp 8311 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 6823 8432
imp 8433 89
imp 8424 8434
imp 8435 89
imp 8436 1767
imp 8337 8437
imp 8423 8438
imp 8410 8439
imp 8337 8440
all 8441
imp 8306 2631
* 51 935
+ 8444 1
= 8445 935
imp 8446 89
imp 8311 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 6823 8452
imp 8453 89
imp 8443 8454
imp 8455 89
= 127 902
imp 1689 8457
= 3321 935
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 3309 8463
imp 8464 89
imp 1695 8465
imp 8466 89
imp 8458 8467
imp 8468 89
= 1589 453
imp 8470 89
all 8471
imp 8472 89
+ 458 359
= 17 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8473 8479
imp 8480 89
imp 8481 89
imp 8326 8482
imp 8483 89
imp 8484 89
imp 466 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 1765 7637
imp 1838 8494
imp 8493 8495
imp 8469 8496
imp 8456 8497
imp 8337 8498
all 8499
all 8500
imp 8306 2850
* 51 1416
+ 8503 1
= 8504 1416
imp 8505 89
imp 8311 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 6823 8511
imp 8512 89
imp 8502 8513
imp 8514 89
= 112 935
imp 1689 8516
= 1701 1416
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 1699 8522
imp 8523 89
imp 1695 8524
imp 8525 89
imp 8517 8526
imp 8527 89
imp 8137 1767
imp 8493 8529
imp 8528 8530
imp 8515 8531
imp 8337 8532
all 8533
all 8534
all 8535
= 8312 1469
imp 8537 89
imp 8311 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 6823 8543
imp 8544 89
imp 8307 8545
imp 8546 89
imp 8493 7605
imp 1712 8548
imp 8547 8549
imp 8337 8550
all 8551
all 8552
all 8553
all 8554
= 1415 453
imp 8556 89
all 8557
imp 8558 89
+ 458 902
= 17 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8559 8565
imp 8566 89
imp 8567 89
imp 8326 8568
imp 8569 89
imp 8570 89
imp 466 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8251 1767
imp 8493 8580
imp 1712 8581
imp 7627 8582
imp 8579 8583
all 8584
all 8585
all 8586
all 8587
all 8588
imp 1827 1768
imp 1712 8590
imp 1688 8591
imp 1803 8592
all 8593
all 8594
all 8595
all 8596
all 8597
all 8598
spec 8599 0 2753
spec 8589 51 8600
spec 8555 359 8601
spec 8536 5 8602
spec 8501 51 8603
spec 8442 127 8604
spec 8396 1 8605
spec 520 450 2753
mp 8337 8606 8607
+ 7692 0
= 8609 359
imp 8610 89
imp 6823 8611
imp 8612 89
imp 8356 8377
+ 452 1
= 8615 757
imp 8616 89
imp 8311 8617
imp 8618 89
= 8425 902
imp 8620 89
imp 8311 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 6823 8626
imp 8627 89
imp 8424 8628
imp 8629 89
imp 8619 8630
all 8631
imp 7862 8137
all 8633
all 8634
spec 295 359 2753
spec 8635 51 8636
spec 8632 359 8637
spec 8614 0 8638
mp 6823 2753 6828
+ 7763 0
= 8641 1
+ 359 0
add0 359
law 8644
+ 1 0
= 8641 8646
spec 56 359 2753
refl 8609
law 8649
subst 8647 7692 359 8648 8650
subst 8642 8643 359 8645 8651
mp 8610 8640 8652
intro 8653
mp 8613 8639 8654
mp 8363 8608 8655
mp 8350 8656 2753
mp 8337 8657 8607
+ 7681 0
= 8659 127
imp 8660 89
imp 6823 8661
imp 8662 89
imp 8316 8363
= 8615 750
imp 8665 89
imp 8311 8666
imp 8667 89
imp 8668 8436
all 8669
imp 7571 89
imp 253 8671
imp 8672 89
imp 8673 1838
all 8674
all 8675
spec 295 127 2753
spec 8676 51 8677
spec 8670 127 8678
spec 8664 0 8679
= 8609 1
add0 127
law 8682
= 8609 8646
spec 56 127 2753
refl 8659
law 8686
subst 8684 7681 127 8685 8687
subst 8681 7727 127 8683 8688
mp 8660 8640 8689
intro 8690
mp 8663 8680 8691
mp 8323 8658 8692
mp 7488 8693 2753
subst 331 5 1 8694 6777
refl 7516
law 8696
subst 8305 1 5 8695 8697
subst 7582 17 112 8304 8698
subst 7514 7516 127 7581 8699
= 1 7513
imp 5143 7531
imp 8004 8702
imp 4052 7845
imp 8063 8704
all 8705
imp 268 2675
= 314 935
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 253 8712
imp 8713 89
imp 274 8714
imp 8715 89
imp 8707 8716
imp 8717 89
imp 8718 7859
imp 8137 8719
all 8720
all 8721
spec 425 359 2753
spec 8722 450 8723
spec 8706 112 8724
spec 8703 5 8725
mp 7541 8726 2753
mp 8350 8727 2753
refl 7511
law 8729
subst 8701 7511 359 8728 8730
subst 7176 7511 127 8700 8731
mp 7509 2753 8732
intro 8733
gen 8734
mp 7490 7507 8735
intro 8736
dne 8737
mp 7508 2753 8738
intro 8739
gen 8740
mp 7490 7507 8741
intro 8742
dne 8743
mp 7475 2753 8744
intro 8745
gen 8746
mp 7458 7474 8747
intro 8748
dne 8749
mp 37 2753 8750
intro 8751
gen 8752
mp 7458 7474 8753
intro 8754
dne 8755
mp 104 2753 8756
intro 8757
spec 2532 1 2753
= 1457 902
imp 8760 89
imp 1455 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 1451 8766
imp 8767 89
imp 1447 8768
imp 8769 89
imp 1827 8529
imp 1712 8771
imp 8770 8772
imp 1803 8773
all 8774
all 8775
all 8776
all 8777
all 8778
all 8779
all 8780
subst 8781 5 0 2753 2753
mp 2530 8759 8782
subst 402 0 1 8783 2753
mp 104 2753 8784
intro 8785
mp 2408 8758 8786
intro 8787
dne 8788
intro 8789
gen 8790
intro 8791
imp 278 2535
spec 8793 1 2753
imp 121 186
imp 952 8795
spec 7432 5 7433
spec 8796 17 8797
mp 336 8798 2753
= 380 6
imp 8800 89
all 8801
imp 8802 89
imp 8803 121
spec 217 5 2753
spec 8804 17 8805
mp 799 8806 2753
mp 625 8799 8807
mp 253 8794 8808
intro 8809
gen 8810
mp 7396 8792 8811
intro 8812
gen 8813
intro 8814
gen 8815
mp 7415 7444 8816
mp 7397 7412 8817
mp 2536 7394 8818
intro 8819
spec 2481 1 2753
= 169 935
imp 8822 89
all 8823
imp 8824 89
imp 8825 1410
all 8826
all 8827
* 3524 5
s 8829
= 380 8830
imp 8831 89
all 8832
imp 8833 89
* 1 8830
+ 8835 112
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 89
imp 8828 8844
imp 8845 89
imp 8846 89
imp 466 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 2431 89
all 8858
imp 8859 89
spec 1047 450 2753
spec 8860 112 8861
imp 2507 89
all 8863
imp 8864 89
spec 309 0 2753
spec 8865 1 8866
imp 1765 89
all 8868
spec 352 1 2753
spec 351 450 8870
spec 6854 1 6855
imp 1689 104
= 2655 5
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 2654 8878
imp 8879 89
imp 1695 8880
imp 8881 89
imp 8873 8882
imp 8883 89
= 280 0
imp 8885 89
imp 278 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 274 8891
imp 8892 89
imp 270 8893
imp 8894 89
= 396 0
imp 8896 89
imp 394 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 610 8902
imp 8903 89
imp 4914 8904
imp 8905 89
imp 8906 191
spec 2509 17 2753
spec 8907 5 8908
mp 8895 8909 2753
subst 8884 5 0 8910 2753
mp 6853 8872 8911
= 1477 1419
imp 8913 89
all 8914
imp 8915 89
+ 1424 750
= 17 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8916 8922
imp 8923 89
imp 8924 89
imp 1413 8925
imp 8926 89
imp 8927 89
imp 466 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
= 1507 0
imp 8937 89
imp 394 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 610 8943
imp 8944 89
imp 1506 8945
imp 8946 89
= 5 17
imp 1689 8948
= 2655 112
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 2654 8954
imp 8955 89
imp 1695 8956
imp 8957 89
imp 8949 8958
imp 8959 89
= 4748 935
imp 8961 89
imp 2764 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 2760 8967
imp 8968 89
imp 4746 8969
imp 8970 89
imp 2915 104
imp 8971 8972
imp 4821 8973
imp 8960 8974
imp 8947 8975
imp 8936 8976
= 169 1648
imp 8978 89
all 8979
imp 8980 89
imp 8981 1410
all 8982
all 8983
* 6128 5
s 8985
= 3525 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 757
= 17 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
imp 8999 89
imp 8984 9000
imp 9001 89
imp 9002 89
imp 466 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 1446 1328
= 7 750
imp 9013 89
all 9014
imp 9015 89
+ 1358 1
= 9017 0
imp 9018 89
imp 9016 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 2230 9024
imp 9025 89
imp 9012 9026
imp 9027 89
= 17 112
imp 1689 9029
= 2638 127
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 2637 9035
imp 9036 89
imp 1695 9037
imp 9038 89
imp 9030 9039
imp 9040 89
+ 1417 1
= 9042 8986
imp 9043 89
all 9044
imp 9045 89
+ 8991 1416
= 17 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9046 9052
imp 9053 89
imp 9054 89
imp 8984 9055
imp 9056 89
imp 9057 89
imp 466 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 2797 269
* 902 17
+ 9068 1
= 9069 1416
imp 9070 89
imp 2806 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 2802 9076
imp 9077 89
imp 9067 9078
imp 9079 89
imp 1765 402
imp 9080 9081
imp 9066 9082
imp 9041 9083
imp 9028 9084
imp 9011 9085
all 9086
= 169 3002
imp 9088 89
all 9089
imp 9090 89
imp 9091 1410
all 9092
all 9093
s 1390
* 9095 5
s 9096
= 1415 9097
imp 9098 89
all 9099
imp 9100 89
* 1 9097
+ 9102 902
= 17 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
imp 9110 89
imp 9094 9111
imp 9112 89
imp 9113 89
imp 466 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
= 1589 9097
imp 9123 89
all 9124
imp 9125 89
+ 9102 359
= 17 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 9134 89
imp 9094 9135
imp 9136 89
imp 9137 89
imp 466 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 8580
imp 1712 9147
imp 2521 9148
imp 9122 9149
all 9150
all 9151
= 169 1639
imp 9153 89
all 9154
imp 9155 89
imp 9156 1410
all 9157
all 9158
s 1648
* 9160 5
s 9161
= 4717 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 935
= 17 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
imp 9175 89
imp 9159 9176
imp 9177 89
imp 9178 89
imp 466 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
= 4748 0
imp 9188 89
imp 2764 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 2760 9194
imp 9195 89
imp 4746 9196
imp 9197 89
= 112 359
imp 1689 9199
= 1701 750
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 1699 9205
imp 9206 89
imp 1695 9207
imp 9208 89
imp 9200 9209
imp 9210 89
= 1589 9162
imp 9212 89
all 9213
imp 9214 89
+ 9167 359
= 17 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
imp 9223 89
imp 9159 9224
imp 9225 89
imp 9226 89
imp 466 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 1768
imp 9211 9236
imp 9198 9237
imp 9187 9238
all 9239
all 9240
all 9241
= 169 2779
imp 9243 89
all 9244
imp 9245 89
imp 9246 1410
all 9247
all 9248
* 5633 5
s 9250
= 9042 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 1416
= 17 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
imp 9264 89
imp 9249 9265
imp 9266 89
imp 9267 89
imp 466 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 2797 1446
* 902 359
+ 9278 1
= 9279 0
imp 9280 89
imp 2806 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 2802 9286
imp 9287 89
imp 9277 9288
imp 9289 89
= 1589 9251
imp 9291 89
all 9292
imp 9293 89
+ 9256 359
= 17 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 9302 89
imp 9249 9303
imp 9304 89
imp 9305 89
imp 466 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 8037
imp 1712 9315
imp 9290 9316
imp 9276 9317
all 9318
all 9319
all 9320
all 9321
= 169 3863
imp 9323 89
all 9324
imp 9325 89
imp 9326 1410
all 9327
all 9328
* 6463 5
s 9330
= 1415 9331
imp 9332 89
all 9333
imp 9334 89
* 1 9331
+ 9336 902
= 17 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9335 9342
imp 9343 89
imp 9344 89
imp 9329 9345
imp 9346 89
imp 9347 89
imp 466 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
= 1589 9331
imp 9357 89
all 9358
imp 9359 89
+ 9336 359
= 17 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9360 9366
imp 9367 89
imp 9368 89
imp 9329 9369
imp 9370 89
imp 9371 89
imp 466 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 8086
imp 1712 9381
imp 2521 9382
imp 9356 9383
all 9384
all 9385
all 9386
all 9387
all 9388
imp 1827 8171
imp 1712 9390
imp 2521 9391
imp 1803 9392
all 9393
all 9394
all 9395
all 9396
all 9397
all 9398
spec 9399 750 2753
spec 9389 17 9400
spec 9322 5 9401
spec 9242 1 9402
spec 9152 359 9403
spec 9087 127 9404
spec 8977 112 9405
mp 1827 9406 2753
mp 8895 9407 2753
mp 1765 9408 2753
mp 1803 9409 2753
mp 8770 9410 2753
mp 1712 9411 2753
subst 1748 1 112 9412 7034
subst 7637 1 0 8912 9413
mp 1328 2753 9414
intro 9415
gen 9416
mp 8869 8871 9417
intro 9418
dne 9419
mp 268 2753 9420
intro 9421
gen 9422
mp 8864 8867 9423
intro 9424
dne 9425
mp 269 2753 9426
intro 9427
gen 9428
mp 8857 8862 9429
intro 9430
dne 9431
intro 9432
intro 9433
intro 9434
gen 9435
gen 9436
gen 9437
gen 9438
mp 2480 8821 9439
subst 1748 1 0 9440 7034
intro 9441
gen 9442
mp 2533 8820 9443
intro 9444
imp 269 1900
* 17 0
+ 9447 1
= 9448 0
imp 9449 89
imp 253 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 301 9455
imp 9456 89
imp 9446 9457
imp 9458 89
= 1070 0
imp 9460 89
imp 278 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 274 9466
imp 9467 89
imp 1069 9468
imp 9469 89
imp 9470 104
imp 8895 9471
= 147 0
imp 9473 89
imp 394 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 610 9479
imp 9480 89
imp 1329 9481
imp 9482 89
imp 8906 104
imp 9483 9484
all 9485
all 9472
all 9487
spec 1086 0 2753
spec 9488 5 9489
spec 9486 1 9490
spec 9472 0 9491
mp 2507 9492 2753
intro 3840
mp 9446 2753 9494
* 5 0
+ 9496 0
= 9497 0
imp 9498 89
imp 301 9499
imp 9500 89
spec 9453 0 2753
mp 301 2753 2753
+ 9447 0
= 9504 1
+ 0 0
add0 0
law 9507
= 9504 8646
mul0 5
law 9510
refl 9497
law 9512
subst 9509 9496 0 9511 9513
subst 9505 9506 0 9508 9514
mp 9498 9503 9515
intro 9516
mp 9501 9502 9517
intro 9518
intro 9519
mp 9456 9495 9520
intro 9521
mp 9459 9493 9522
intro 9523
gen 9524
gen 9525
mp 2510 9445 9526
intro 9527
+ 70 0
= 9529 0
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 301 9534
imp 9535 89
imp 301 9536
imp 9537 89
imp 9446 9538
imp 9539 89
= 1051 0
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 952 9545
imp 9546 89
imp 274 9547
imp 9548 89
imp 270 9549
imp 9550 89
= 314 0
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 253 9556
imp 9557 89
imp 274 9558
imp 9559 89
imp 1069 9560
imp 9561 89
imp 9562 104
imp 9551 9563
= 169 127
imp 9565 89
all 9566
imp 9567 89
* 127 1
+ 9569 17
= 9570 0
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9568 9575
imp 9576 89
imp 610 9577
imp 9578 89
imp 1329 9579
imp 9580 89
+ 9569 5
= 9582 0
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 278 9587
imp 9588 89
imp 610 9589
imp 9590 89
imp 4914 9591
imp 9592 89
imp 9593 104
imp 9581 9594
all 9595
all 9564
all 9597
spec 1067 0 2753
spec 9598 5 9599
spec 9596 1 9600
spec 9564 0 9601
mp 2493 9602 2753
spec 9531 0 2753
mp 9498 9604 9515
intro 9605
mp 9533 9503 9606
intro 9607
intro 9608
mp 9537 9495 9609
intro 9610
mp 9540 9603 9611
intro 9612
gen 9613
gen 9614
mp 2496 9528 9615
intro 9616
imp 2452 89
all 9618
imp 9619 89
spec 2168 450 2753
spec 9620 1 9621
spec 8860 1 8861
= 254 359
imp 9624 89
imp 253 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 301 9630
imp 9631 89
imp 297 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
spec 309 17 2753
spec 9637 1 9638
= 1477 8830
imp 9640 89
all 9641
imp 9642 89
+ 8835 750
= 17 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9643 9649
imp 9650 89
imp 9651 89
imp 8828 9652
imp 9653 89
imp 9654 89
imp 466 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
= 1507 750
imp 9664 89
imp 394 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 610 9670
imp 9671 89
imp 1506 9672
imp 9673 89
imp 1689 331
= 1754 112
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 1753 9680
imp 9681 89
imp 1695 9682
imp 9683 89
imp 9675 9684
imp 9685 89
imp 9686 1131
imp 9674 9687
imp 9663 9688
= 169 1416
imp 9690 89
all 9691
imp 9692 89
imp 9693 1410
all 9694
all 9695
* 1414 5
s 9697
= 3525 9698
imp 9699 89
all 9700
imp 9701 89
* 1 9698
+ 9703 757
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9702 9709
imp 9710 89
imp 9711 89
imp 9696 9712
imp 9713 89
imp 9714 89
imp 466 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
* 359 17
+ 9724 1
= 9725 757
imp 9726 89
imp 9016 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 2230 9732
imp 9733 89
imp 2585 9734
imp 9735 89
imp 9736 2464
imp 9723 9737
all 9738
imp 1838 2464
imp 1827 9740
all 9741
all 9742
imp 2412 1328
= 1477 1395
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 7105 9749
imp 9750 89
imp 9751 89
imp 8855 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 2230 9757
imp 2417 9758
imp 9759 89
imp 9012 9760
imp 9761 89
imp 9762 89
imp 9744 9763
imp 9764 89
imp 1445 191
= 3525 1395
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 7175 9771
imp 9772 89
imp 9773 89
imp 2431 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 1451 9779
imp 2417 9780
imp 9781 89
imp 9766 9782
imp 9783 89
imp 9784 89
imp 2413 9785
imp 9786 89
imp 8137 2464
imp 1616 9788
all 9789
all 9790
all 9791
imp 9787 9792
imp 4678 9793
spec 2472 127 2753
spec 9794 112 9795
mp 2673 9796 2753
mp 9765 9797 2753
spec 9743 17 9798
spec 9739 5 9799
spec 9689 1 9800
mp 1616 9801 2753
mp 2463 9802 2753
mp 1765 9803 2753
imp 9686 191
imp 9674 9805
imp 9663 9806
imp 9736 2474
imp 9723 9808
all 9809
imp 1838 2474
imp 1827 9811
all 9812
all 9813
imp 8137 2474
imp 1616 9815
all 9816
all 9817
all 9818
spec 9819 112 2753
spec 9814 17 9820
spec 9810 5 9821
spec 9807 1 9822
mp 1616 9823 2753
mp 2463 9824 2753
mp 1765 9825 2753
subst 1748 1 0 9826 7034
subst 2531 1 51 9804 9827
mp 6819 6829 9828
mp 89 2753 9829
intro 9830
gen 9831
mp 8869 8871 9832
intro 9833
dne 9834
mp 89 2753 9835
intro 9836
gen 9837
mp 7471 9639 9838
intro 9839
dne 9840
mp 89 2753 9841
intro 9842
gen 9843
mp 8859 9623 9844
intro 9845
dne 9846
mp 89 2753 9847
intro 9848
gen 9849
mp 9619 9622 9850
intro 9851
dne 9852
intro 9853
dne 9854
intro 9855
gen 9856
mp 2482 9617 9857
intro 9858
spec 2182 1 2753
imp 552 402
imp 121 9861
spec 214 5 2753
spec 9862 51 9863
imp 1906 89
imp 2085 89
imp 9866 2128
spec 1999 51 2753
spec 9867 5 9868
= 1589 359
imp 9870 89
all 9871
imp 9872 89
spec 181 127 2753
* 112 450
+ 9875 1
= 9876 359
imp 9877 89
all 9878
imp 9879 89
= 1589 9875
imp 9881 89
all 9882
imp 9883 89
* 127 450
= 1477 9885
imp 9886 89
all 9887
imp 9888 89
+ 9885 1
= 9890 5
imp 9891 89
all 9892
imp 9893 89
imp 9894 7674
imp 9889 9895
= 3525 17
imp 9897 89
all 9898
imp 9899 89
= 3525 5
imp 9901 89
all 9902
imp 9903 89
imp 108 9904
imp 9900 9905
all 9906
* 17 450
spec 125 357 2753
spec 9907 9908 9909
spec 9896 127 9910
= 7510 1
+ 17 17
= 1 9875
= 9875 1
+ 51 51
* 17 9916
* 112 9916
= 9918 1
* 17 51
+ 9920 9920
* 112 51
+ 9922 9922
= 9923 1
+ 17 9920
+ 112 9922
= 9926 113
spec 53 17 2753
refl 9925
law 9929
subst 9927 9920 17 9928 9930
+ 1 9922
= 9923 9932
refl 9921
law 9934
subst 9933 9920 17 9928 9935
subst 9924 9925 9913 9931 9936
* 112 219
+ 9922 313
= 9938 9939
* 127 8
+ 395 9569
= 9941 9942
all 9943
spec 74 17 2753
spec 9944 51 9945
spec 9940 51 9946
subst 9919 9921 9913 9937 9947
= 9875 313
= 1 9916
= 9916 1
+ 51 0
s 9952
= 9953 193
add0 51
law 9955
refl 9953
law 9957
subst 9954 9952 51 9956 9958
addS 51 0
law 9960
subst 9951 9953 450 9959 9961
refl 9916
law 9963
subst 9950 9916 450 9962 9964
refl 9908
law 9966
subst 9949 450 9916 9965 9967
subst 9915 9917 9913 9948 9968
subst 9914 9908 9913 9969 9967
* 9916 17
* 9916 112
= 9972 1
+ 7791 7791
+ 7705 7705
= 9975 1
+ 17 7791
+ 112 7705
= 9978 113
spec 56 17 2753
refl 9977
law 9981
subst 9979 7791 17 9980 9982
+ 1 7705
= 9975 9984
refl 9974
law 9986
subst 9985 7791 17 9980 9987
subst 9976 9977 9913 9983 9988
* 9916 1
+ 55 55
= 9990 9991
+ 51 5
* 9993 1
+ 55 59
= 9994 9995
all 9996
spec 80 51 2753
spec 9997 51 9998
spec 9992 17 9999
subst 9973 9974 9913 9989 10000
= 7510 1209
refl 7515
law 10003
subst 10002 450 9916 9965 10004
subst 9912 9971 9913 10001 10005
subst 9912 9913 9908 9970 10006
= 1 7510
subst 10008 7515 9913 10006 10004
subst 9915 9913 7515 10009 9969
= 169 1414
imp 10011 89
all 10012
imp 10013 89
imp 10014 1410
all 10015
all 10016
* 359 450
s 10018
+ 10019 1
s 1001
* 10021 5
s 10022
= 10020 10023
imp 10024 89
all 10025
imp 10026 89
* 1 10023
+ 10028 10018
= 17 10029
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 10027 10034
imp 10035 89
imp 10036 89
imp 10017 10037
imp 10038 89
imp 10039 89
imp 466 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
= 358 357
imp 10049 89
all 10050
imp 10051 89
imp 2412 1446
= 380 9698
imp 10054 89
all 10055
imp 10056 89
+ 9703 112
= 17 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
imp 10065 89
imp 9696 10066
imp 10067 89
imp 10068 89
imp 466 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 9774
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 1451 10082
imp 2417 10083
imp 10084 89
imp 1447 10085
imp 10086 89
imp 10087 89
imp 10053 10088
imp 10089 89
= 1589 360
imp 10091 89
all 10092
imp 10093 89
= 169 1478
imp 10095 89
all 10096
imp 10097 89
imp 10098 1410
all 10099
all 10100
s 3524
* 10102 5
s 10103
= 380 10104
imp 10105 89
all 10106
imp 10107 89
* 1 10104
+ 10109 112
= 17 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10108 10115
imp 10116 89
imp 10117 89
imp 10101 10118
imp 10119 89
imp 10120 89
imp 466 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 7674
imp 10094 10130
imp 10090 10131
imp 2417 10132
imp 2412 1445
= 380 1480
imp 10135 89
all 10136
imp 10137 89
+ 1485 112
= 17 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
imp 1476 10147
imp 10148 89
imp 10149 89
imp 466 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
= 1415 1395
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 7271 10163
imp 10164 89
imp 10165 89
imp 10158 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 2760 10171
imp 2417 10172
imp 10173 89
imp 4746 10174
imp 10175 89
imp 10176 89
imp 10134 10177
imp 10178 89
imp 2431 9904
imp 7670 10180
imp 10179 10181
imp 2417 10182
all 10183
imp 2412 268
imp 2797 268
imp 1588 2281
imp 10187 89
imp 10188 89
imp 466 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
= 8 935
imp 10198 89
all 10199
imp 10200 89
= 4717 1395
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 10201 10206
imp 10207 89
imp 10208 89
imp 10197 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 2802 10214
imp 2417 10215
imp 10216 89
imp 10186 10217
imp 10218 89
imp 10219 89
imp 10185 10220
imp 10221 89
= 1415 5
imp 10223 89
all 10224
imp 10225 89
imp 2431 10226
imp 2321 10227
imp 10222 10228
imp 2417 10229
all 10230
all 10231
= 1589 1395
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 2296 10237
imp 10238 89
imp 10239 89
imp 10197 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 610 10245
imp 2417 10246
imp 10247 89
imp 1506 10248
imp 10249 89
imp 10250 89
imp 10185 10251
imp 10252 89
imp 2431 2325
imp 2321 10254
imp 10253 10255
imp 2417 10256
all 10257
all 10258
all 10259
spec 2349 450 2753
spec 10260 127 10261
spec 10232 112 10262
spec 10184 231 10263
spec 10133 9908 10264
mp 2417 10265 7815
mp 9765 10266 2753
spec 92 231 2753
mp 10052 10267 10268
s 9875
+ 10270 1
= 10271 10104
imp 10272 89
all 10273
imp 10274 89
+ 10109 9875
= 17 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10275 10281
imp 10282 89
imp 10283 89
imp 10101 10284
imp 10285 89
imp 10286 89
imp 466 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 8855 10295
imp 1005 1410
all 10297
all 10298
= 10271 1014
imp 10300 89
all 10301
imp 10302 89
+ 1019 9875
= 17 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10303 10309
imp 10310 89
imp 10311 89
imp 10299 10312
imp 10313 89
imp 10314 89
imp 466 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 2431 10323
all 10324
spec 1042 450 2753
spec 10325 112 10326
spec 10296 17 10327
mp 1616 10328 2753
mp 10048 10269 10329
subst 7674 9908 7515 10010 10330
subst 7674 7515 9908 10007 10331
mp 9884 9911 10332
imp 1906 9880
imp 9880 1906
imp 10335 89
imp 10334 10336
= 396 750
imp 10338 89
all 10339
imp 10340 89
imp 552 10341
imp 10341 552
imp 10343 89
imp 10342 10344
imp 10345 89
imp 9674 10346
imp 610 10347
* 359 5
+ 10349 1
= 10350 757
imp 10351 89
all 10352
imp 10353 89
imp 204 10354
imp 10354 204
imp 10356 89
imp 10355 10357
imp 10358 89
imp 9736 10359
imp 2230 10360
all 10361
all 8139
imp 10363 89
imp 204 10364
imp 10364 204
imp 10366 89
imp 10365 10367
imp 10368 89
imp 1838 10369
imp 274 10370
all 10371
all 10372
spec 2384 127 2753
spec 10373 17 10374
spec 10362 5 10375
spec 10348 450 10376
imp 8855 223
imp 2431 223
all 10379
spec 1388 450 2753
mp 1695 10381 3340
spec 10380 112 10382
spec 10378 17 10383
mp 1616 10384 2753
mp 274 10377 10385
mp 2463 10386 2753
mp 10334 2753 2753
intro 10388
intro 10389
mp 10337 10387 10390
intro 10391
dne 10392
mp 1906 10393 2753
mp 9880 10333 10394
mp 9873 9874 10395
intro 10396
mp 9865 9869 10397
mp 1899 9864 10398
+ 9922 1
= 10400 359
imp 10401 89
all 10402
imp 10403 89
imp 301 10404
imp 10404 301
imp 10406 89
imp 10405 10407
spec 10348 51 10376
mp 274 10409 10385
mp 2463 10410 2753
mp 10406 2753 2753
intro 10412
intro 10413
mp 10408 10411 10414
intro 10415
dne 10416
= 113 359
imp 10418 89
all 10419
imp 10420 89
= 10400 112
imp 10422 89
all 10423
imp 10424 89
* 127 51
+ 10426 1
= 10427 127
imp 10428 89
all 10429
imp 10430 89
= 10427 5
imp 10432 89
all 10433
imp 10434 89
imp 848 10435
imp 10431 10436
* 359 51
+ 10438 1
= 10439 17
imp 10440 89
all 10441
imp 10442 89
= 10439 5
imp 10444 89
all 10445
imp 10446 89
imp 108 10447
imp 10443 10448
all 10449
spec 125 9920 2753
spec 10450 17 10451
spec 10437 127 10452
= 9920 17
= 9922 1
imp 10455 10435
spec 110 9920 2753
spec 10456 17 10457
mp 10454 10458 9928
mp 10425 10453 10459
= 2244 359
imp 10461 89
all 10462
imp 10463 89
= 128 750
imp 10465 89
all 10466
imp 10467 89
imp 3317 848
imp 10468 10469
= 2244 17
imp 10471 89
all 10472
imp 10473 89
imp 108 3357
imp 10474 10475
all 10476
spec 125 17 2753
spec 10477 127 10478
spec 10470 127 10479
imp 8855 7105
imp 10464 10481
imp 10090 10482
imp 1451 10483
= 25 750
imp 10485 89
all 10486
imp 10487 89
imp 2431 7175
imp 10488 10489
imp 10179 10490
imp 2760 10491
all 10492
imp 2431 7271
imp 625 10494
imp 10222 10495
imp 2802 10496
all 10497
all 10498
imp 2431 614
imp 625 10500
imp 10253 10501
imp 610 10502
all 10503
all 10504
all 10505
spec 2406 450 2753
spec 10506 127 10507
spec 10499 112 10508
spec 10493 112 10509
spec 10484 17 10510
mp 2230 10511 7127
mp 9765 10512 2753
mp 7783 10513 7831
mp 1616 10514 2753
mp 10421 10480 10515
= 127 127
imp 7106 3317
spec 110 127 2753
spec 10518 127 10519
refl 127
law 10521
mp 10517 10520 10522
mp 10464 10516 10523
mp 10421 10460 10524
mp 10404 10417 10525
mp 301 10399 10526
subst 8884 5 51 10527 2753
mp 2181 9860 10528
intro 10529
intro 10530
intro 10531
gen 10532
gen 10533
gen 10534
intro 10535
intro 10536
gen 10537
gen 10538
mp 2473 9859 10539
intro 10540
imp 2248 89
= 451 750
imp 10543 89
all 10544
imp 10545 89
imp 2546 1328
* 5 1469
s 10548
+ 10549 1
= 10550 491
imp 10551 89
all 10552
imp 10553 89
+ 496 10548
= 127 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
imp 485 10562
imp 8825 10563
all 10564
all 10565
imp 10566 8844
imp 10567 89
imp 10568 89
imp 466 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
= 1477 970
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 7105 10582
imp 10583 89
imp 10584 89
imp 10577 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 2230 10590
imp 10546 10591
imp 10592 89
imp 9012 10593
imp 10594 89
imp 10595 89
imp 10547 10596
imp 10597 89
= 113 127
imp 10599 89
all 10600
imp 10601 89
imp 1162 2265
all 10603
all 10604
imp 10605 1197
imp 10606 89
imp 10607 89
imp 466 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 2296
imp 10602 10617
imp 10598 10618
imp 2230 10619
imp 10546 10620
= 451 757
imp 10622 89
all 10623
imp 10624 89
imp 2541 1446
* 5 1390
s 10627
+ 10628 1
= 10629 491
imp 10630 89
all 10631
imp 10632 89
+ 496 10627
= 127 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10633 10639
imp 10640 89
imp 485 10641
imp 9693 10642
all 10643
all 10644
imp 10645 10066
imp 10646 89
imp 10647 89
imp 466 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
= 3525 1163
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 7175 10661
imp 10662 89
imp 10663 89
imp 10656 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 1451 10669
imp 10625 10670
imp 10671 89
imp 1447 10672
imp 10673 89
imp 10674 89
imp 10626 10675
imp 10676 89
= 25 359
imp 10678 89
all 10679
imp 10680 89
imp 895 10563
all 10682
all 10683
imp 10684 989
imp 10685 89
imp 10686 89
imp 466 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 7105
imp 10681 10696
imp 10677 10697
imp 1451 10698
imp 10625 10699
all 10700
= 451 902
imp 10702 89
all 10703
imp 10704 89
imp 3048 268
s 6450
+ 10707 1
= 10708 491
imp 10709 89
all 10710
imp 10711 89
+ 496 6450
= 127 10713
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10712 10718
imp 10719 89
imp 485 10720
imp 1585 10721
all 10722
all 10723
imp 10724 2281
imp 10725 89
imp 10726 89
imp 466 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
= 1415 1251
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 7271 10740
imp 10741 89
imp 10742 89
imp 10735 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 2760 10748
imp 10705 10749
imp 10750 89
imp 3142 10751
imp 10752 89
imp 10753 89
imp 10706 10754
imp 10755 89
imp 895 10642
all 10757
all 10758
imp 10759 989
imp 10760 89
imp 10761 89
imp 466 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 7175
imp 625 10771
imp 10756 10772
imp 2760 10773
imp 10705 10774
all 10775
all 10776
= 451 935
imp 10778 89
all 10779
imp 10780 89
imp 3124 268
* 5 3002
s 10783
+ 10784 1
= 10785 491
imp 10786 89
all 10787
imp 10788 89
+ 496 10783
= 127 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10789 10795
imp 10796 89
imp 485 10797
imp 1585 10798
all 10799
all 10800
imp 10801 2281
imp 10802 89
imp 10803 89
imp 466 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
= 1589 2250
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 2296 10817
imp 10818 89
imp 10819 89
imp 10812 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 610 10825
imp 10781 10826
imp 10827 89
imp 1506 10828
imp 10829 89
imp 10830 89
imp 10782 10831
imp 10832 89
imp 895 10721
all 10834
all 10835
imp 10836 989
imp 10837 89
imp 10838 89
imp 466 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 614
imp 625 10848
imp 10833 10849
imp 610 10850
imp 10781 10851
all 10852
all 10853
all 10854
spec 2394 127 2753
spec 10855 112 10856
spec 10777 17 10857
spec 10701 5 10858
spec 10621 1 10859
imp 3317 89
imp 10861 9016
spec 355 127 2753
spec 10862 51 10863
mp 10542 10864 2753
mp 2243 10860 10865
mp 610 10866 2753
mp 2317 10867 2753
mp 625 10868 2753
mp 1280 10869 2753
mp 614 2753 10870
intro 10871
imp 470 1266
all 10873
all 10874
imp 10875 1119
imp 10876 89
imp 10877 89
imp 466 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 470 2265
all 10887
all 10888
imp 10889 1119
imp 10890 89
imp 10891 89
imp 466 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 1131
spec 1133 127 2753
spec 10901 1 10902
imp 749 2265
all 10904
all 10905
* 231 5
s 10907
= 358 10908
imp 10909 89
all 10910
imp 10911 89
* 1 10908
+ 10913 127
= 17 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10912 10919
imp 10920 89
imp 10921 89
imp 10906 10922
imp 10923 89
imp 10924 89
imp 466 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
= 25 0
imp 10934 89
all 10935
imp 10936 89
spec 2396 5 2753
imp 2546 191
imp 10695 10585
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 2230 10944
imp 10546 10945
imp 10946 89
imp 3479 10947
imp 10948 89
imp 10949 89
imp 10939 10950
imp 10951 89
imp 10952 191
imp 2546 10953
imp 2541 191
= 380 1163
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 552 10960
imp 10961 89
imp 10962 89
imp 10770 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 301 10968
imp 10625 10969
imp 10970 89
imp 297 10971
imp 10972 89
imp 10973 89
imp 10955 10974
imp 10975 89
imp 10976 191
imp 2541 10977
all 10978
spec 2401 127 2753
spec 10979 112 10980
spec 10954 17 10981
mp 2248 10982 2753
mp 2317 10983 2753
subst 121 17 0 10984 2753
mp 10937 10938 10985
subst 10933 5 0 10986 2753
mp 10886 10903 10987
subst 1748 1 51 10988 7034
subst 2296 51 1 10989 2753
mp 614 2753 10990
intro 10991
mp 10542 10872 10992
intro 10993
dne 10994
intro 10995
intro 10996
intro 10997
intro 10998
gen 10999
gen 11000
gen 11001
gen 11002
gen 11003
mp 2407 10541 11004
intro 11005
mp 1954 2753 2753
intro 11007
intro 11008
mp 1989 2753 11009
intro 11010
dne 11011
mp 1953 11012 2753
intro 11013
intro 11014
gen 11015
gen 11016
gen 11017
mp 2402 11006 11018
intro 11019
spec 214 1 2753
spec 213 0 11021
mp 2138 11022 2753
mp 97 11023 7437
intro 11024
gen 11025
mp 2397 11020 11026
intro 11027
imp 10952 10944
imp 2230 11029
imp 10546 11030
imp 10976 10968
imp 301 11032
imp 10625 11033
all 11034
spec 1995 127 2753
spec 11035 112 11036
spec 11031 17 11037
mp 2243 11038 2753
mp 610 11039 2753
mp 2317 11040 2753
= 128 17
imp 11042 89
all 11043
imp 11044 89
imp 108 848
imp 11045 11046
all 11047
spec 125 5 2753
spec 11048 1 11049
spec 123 127 11050
imp 10605 1233
imp 11052 89
imp 11053 89
imp 466 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
= 128 359
imp 11063 89
all 11064
imp 11065 89
imp 1585 10563
all 11067
all 11068
imp 11069 1605
imp 11070 89
imp 11071 89
imp 466 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 10577 121
imp 11080 11081
imp 11066 11082
imp 2760 11083
= 2244 750
imp 11085 89
all 11086
imp 11087 89
imp 8825 10642
all 11089
all 11090
= 358 8830
imp 11092 89
all 11093
imp 11094 89
+ 8835 127
= 17 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 11095 11101
imp 11102 89
imp 11103 89
imp 11091 11104
imp 11105 89
imp 11106 89
imp 466 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 10656 108
imp 11115 11116
imp 11088 11117
imp 2802 11118
all 11119
= 2542 112
imp 11121 89
all 11122
imp 11123 89
imp 9693 10721
all 11125
all 11126
= 358 9698
imp 11128 89
all 11129
imp 11130 89
+ 9703 127
= 17 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11131 11137
imp 11138 89
imp 11139 89
imp 11127 11140
imp 11141 89
imp 11142 89
imp 466 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 1162 10721
all 11152
all 11153
imp 11154 1197
imp 11155 89
imp 11156 89
imp 466 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 108
imp 11151 11166
imp 11124 11167
imp 2828 11168
all 11169
all 11170
imp 10801 2207
imp 11172 89
imp 11173 89
imp 466 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 1162 10798
all 11183
all 11184
imp 11185 1197
imp 11186 89
imp 11187 89
imp 466 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 108
imp 11182 11197
imp 132 11198
imp 2855 11199
all 11200
all 11201
all 11202
spec 2238 359 2753
spec 11203 17 11204
spec 11171 112 11205
spec 11120 5 11206
spec 11084 1 11207
imp 2085 223
imp 1695 11209
imp 108 223
imp 301 11211
all 11212
spec 125 51 2753
spec 11213 450 11214
spec 11210 359 11215
spec 102 51 2753
mp 1695 11216 11217
mp 10546 11218 2753
mp 1451 11208 11219
mp 10602 11220 2753
mp 11062 11221 2753
mp 2292 11222 2753
mp 108 11051 11223
mp 2296 11224 2753
intro 11225
mp 2300 2753 2753
intro 11227
intro 11228
mp 2302 2753 11229
intro 11230
dne 11231
mp 2300 11226 11232
intro 11233
mp 2296 2753 2753
intro 11235
intro 11236
mp 2302 2753 11237
intro 11238
dne 11239
mp 2296 11234 11240
intro 11241
mp 2303 2753 2753
intro 11243
intro 11244
mp 2305 2753 11245
intro 11246
dne 11247
mp 2303 11242 11248
intro 11249
mp 2292 2753 2753
intro 11251
intro 11252
mp 2305 2753 11253
intro 11254
dne 11255
mp 2292 11250 11256
intro 11257
mp 2306 11258 2753
mp 10681 2753 11259
intro 11260
gen 11261
mp 2308 11041 11262
intro 11263
dne 11264
intro 11265
intro 11266
intro 11267
intro 11268
intro 11269
gen 11270
gen 11271
gen 11272
gen 11273
gen 11274
mp 2395 11028 11275
intro 11276
all 282
imp 11278 89
= 1070 279
imp 11280 89
all 11281
imp 11282 89
= 147 385
imp 11284 89
all 11285
imp 11286 89
= 1507 5
imp 11288 89
all 11289
imp 11290 89
= 147 5
imp 11292 89
all 11293
imp 11294 89
imp 11291 11295
imp 11287 11296
+ 1289 1
= 11298 17
imp 11299 89
all 11300
imp 11301 89
= 11298 5
imp 11303 89
all 11304
imp 11305 89
imp 108 11306
imp 11302 11307
all 11308
spec 125 70 2753
spec 11309 69 11310
spec 11297 112 11311
= 113 112
imp 11313 89
all 11314
imp 11315 89
= 147 395
imp 11317 89
all 11318
imp 11319 89
imp 108 11320
imp 7783 11321
= 9725 10349
imp 11323 89
all 11324
imp 11325 89
imp 108 11326
imp 10464 11327
all 11328
+ 2670 1
= 11330 148
imp 11331 89
all 11332
imp 11333 89
imp 108 11334
imp 11124 11335
all 11336
all 11337
spec 157 17 2753
spec 11338 17 11339
spec 11329 1 11340
spec 11322 5 11341
spec 92 17 2753
mp 11316 11342 11343
mp 204 11344 2753
mp 11283 11312 11345
imp 400 89
all 11347
imp 11348 89
imp 610 11349
imp 11350 89
imp 4914 11351
imp 11352 89
all 398
imp 11354 89
imp 11353 11355
= 254 750
imp 11357 89
imp 253 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 301 11363
imp 11364 89
imp 297 11365
imp 11366 89
all 11358
imp 11368 89
imp 11367 11369
all 11370
spec 448 112 2753
spec 11371 17 11372
spec 11356 5 11373
mp 291 11374 2753
mp 11279 11346 11375
intro 11376
mp 2375 2753 11377
= 358 127
imp 11379 89
all 11380
imp 11381 89
spec 181 112 2753
= 358 148
imp 11384 89
all 11385
imp 11386 89
= 1589 146
imp 11388 89
all 11389
imp 11390 89
imp 11295 7664
imp 11391 11392
spec 7677 70 7678
spec 11393 112 11394
* 112 168
+ 11396 1
= 11397 148
imp 11398 89
all 11399
imp 11400 89
= 358 11396
imp 11402 89
all 11403
imp 11404 89
* 127 231
= 1589 11406
imp 11407 89
all 11408
imp 11409 89
+ 11406 1
= 11411 5
imp 11412 89
all 11413
imp 11414 89
imp 11415 7664
imp 11410 11416
spec 7677 2363 7678
spec 11417 70 11418
* 127 6
= 1589 11420
imp 11421 89
all 11422
imp 11423 89
imp 11353 11424
imp 610 11425
= 1477 2363
imp 11427 89
all 11428
imp 11429 89
imp 11367 11430
imp 301 11431
all 11432
spec 2371 112 2753
spec 11433 17 11434
spec 11426 5 11435
mp 274 11436 2753
mp 291 11437 2753
mp 11405 11419 11438
= 11411 395
imp 11440 89
all 11441
imp 11442 89
imp 7429 11443
imp 7783 11444
spec 11329 6 11340
spec 11445 1 11446
mp 11316 11447 11343
imp 204 89
spec 355 1 2753
spec 354 5 11450
mp 11449 11451 2753
mp 186 11448 11452
mp 11401 11439 11453
mp 11387 11395 11454
mp 2374 11455 2753
mp 11382 11383 11456
intro 11457
dne 11458
intro 11459
mp 2376 11378 11460
intro 11461
intro 11462
intro 11463
gen 11464
gen 11465
gen 11466
gen 11467
mp 2385 11277 11468
intro 11469
mp 302 2753 2753
intro 11471
intro 11472
mp 304 2753 11473
intro 11474
dne 11475
mp 301 11476 2753
+ 5 279
s 11478
+ 11479 1
= 11480 11396
imp 11481 89
all 11482
imp 11483 89
= 358 11479
imp 11485 89
all 11486
imp 11487 89
+ 17 385
s 11489
= 1589 11490
imp 11491 89
all 11492
imp 11493 89
+ 11490 1
= 11495 5
imp 11496 89
all 11497
imp 11498 89
imp 11499 7664
imp 11494 11500
+ 1 69
s 11502
spec 7677 11503 7678
spec 11501 2363 11504
= 231 11503
spec 7711 11503 7712
= 357 193
= 687 1
+ 1 2139
= 1 11478
= 11478 8
= 313 1209
spec 66 17 2753
spec 11513 5 11514
refl 11502
law 11516
subst 11512 69 2139 11515 11517
subst 11511 11502 11510 11518 11517
+ 2139 1
* 17 112
+ 11521 1
+ 1 11521
= 11522 11523
spec 15 2139 2753
spec 11524 1 11525
= 687 13
refl 254
law 11528
subst 11527 69 2139 11515 11529
subst 11509 11520 11510 11526 11530
subst 11509 11510 11502 11519 11531
= 1 687
subst 11533 254 112 2753 11529
subst 7637 254 11502 11532 11534
refl 231
law 11536
subst 11508 112 11502 11535 11537
mp 11506 11507 11538
mp 11488 11505 11539
+ 112 279
+ 11541 1
= 11542 11396
imp 11543 89
all 11544
imp 11545 89
= 11480 11541
imp 11547 89
all 11548
imp 11549 89
+ 127 385
= 11495 11551
imp 11552 89
all 11553
imp 11554 89
+ 11551 1
= 11556 5
imp 11557 89
all 11558
imp 11559 89
imp 11560 11499
imp 11555 11561
+ 112 1358
s 11563
+ 11564 1
= 11565 17
imp 11566 89
all 11567
imp 11568 89
= 11565 5
imp 11570 89
all 11571
imp 11572 89
imp 108 11573
imp 11569 11574
all 11575
+ 17 69
spec 125 11503 2753
spec 11576 11577 11578
spec 11562 2363 11579
= 280 279
imp 11581 89
all 11582
imp 11583 89
+ 127 5
= 11495 11585
imp 11586 89
all 11587
imp 11588 89
imp 11291 11589
imp 9568 11590
+ 112 17
s 11592
+ 11593 1
= 11594 717
imp 11595 89
all 11596
imp 11597 89
imp 108 11598
imp 384 11599
all 11600
spec 2361 1 2753
spec 2360 17 11602
spec 11601 69 11603
spec 11591 69 11604
mp 253 11605 2753
spec 92 69 2753
mp 11584 11606 11607
mp 11550 11580 11608
= 11577 2363
= 11541 1
imp 11611 11560
spec 110 11577 2753
spec 11612 2363 11613
+ 2139 17
= 1 11396
= 11396 1
* 17 9993
+ 51 17
* 112 11619
= 11620 1
+ 17 2139
+ 1 112
= 113 11623
spec 15 17 2753
spec 11624 2139 11625
+ 9920 69
+ 9922 279
= 11628 1
= 11541 113
refl 11577
law 11631
subst 11630 69 2139 11515 11632
+ 1 279
= 11628 11634
refl 11627
law 11636
subst 11635 9920 17 9928 11637
subst 11629 11577 11622 11633 11638
spec 9940 5 9946
subst 11621 11627 11622 11639 11640
subst 11621 11622 11615 11626 11641
= 11396 313
= 168 1
+ 5 51
= 25 42
spec 15 5 2753
spec 11646 51 11647
+ 17 51
= 1 11649
= 11649 1
+ 5 0
s 11652
+ 17 0
s 11654
= 11655 193
add0 5
law 11657
refl 11653
law 11659
subst 11656 11652 5 11658 11660
addS 5 0
law 11662
subst 11651 11653 6 11661 11663
refl 11645
law 11665
subst 11650 11645 6 11664 11666
subst 11644 11645 9993 11648 11667
refl 2363
law 11669
subst 11643 6 9993 11668 11670
subst 11617 11618 11615 11642 11671
subst 11616 2363 11615 11672 11670
subst 11611 11622 11615 11626 11633
subst 11611 11615 2363 11673 11674
mp 11610 11614 11675
mp 11546 11609 11676
mp 11484 11540 11677
intro 11678
mp 255 2753 2753
intro 11680
intro 11681
mp 257 2753 11682
intro 11683
dne 11684
mp 255 11679 11685
intro 11686
mp 253 2753 2753
intro 11688
intro 11689
mp 257 2753 11690
intro 11691
dne 11692
mp 253 11687 11693
intro 11694
mp 258 11695 2753
mp 11405 2753 11696
intro 11697
gen 11698
mp 260 11477 11699
intro 11700
dne 11701
intro 11702
intro 11703
gen 11704
gen 11705
gen 11706
mp 2372 11470 11707
intro 11708
+ 357 17
+ 11710 1
= 11711 135
imp 11712 89
all 11713
imp 11714 89
= 2352 11710
imp 11716 89
all 11717
imp 11718 89
+ 359 112
s 11720
+ 11721 1
+ 360 112
= 11722 11723
imp 11724 89
all 11725
imp 11726 89
+ 11723 1
= 11728 5
imp 11729 89
all 11730
imp 11731 89
= 11722 5
imp 11733 89
all 11734
imp 11735 89
imp 11732 11736
imp 11727 11737
+ 1293 1
= 11739 17
imp 11740 89
all 11741
imp 11742 89
= 11739 5
imp 11744 89
all 11745
imp 11746 89
imp 108 11747
imp 11743 11748
all 11749
+ 231 5
s 135
spec 125 11752 2753
spec 11750 11751 11753
spec 11738 25 11754
= 11752 11751
= 2351 1
imp 11757 11736
spec 110 11752 2753
spec 11758 11751 11759
= 1 11710
s 128
= 358 11762
spec 11 112 2753
spec 11763 5 11764
refl 11751
law 11766
subst 11761 11751 11752 11765 11767
mp 11756 11760 11768
mp 11719 11755 11769
= 1589 127
imp 11771 89
all 11772
imp 11773 89
= 11728 11585
imp 11775 89
all 11776
imp 11777 89
imp 121 11778
imp 11774 11779
= 1477 359
imp 11781 89
all 11782
imp 11783 89
+ 1001 17
+ 11785 1
= 11786 717
imp 11787 89
all 11788
imp 11789 89
imp 108 11790
imp 11784 11791
all 11792
= 3525 112
imp 11794 89
all 11795
imp 11796 89
+ 3524 17
+ 11798 1
= 11799 135
imp 11800 89
all 11801
imp 11802 89
imp 108 11803
imp 11797 11804
all 11805
all 11806
spec 144 231 2753
spec 11807 17 11808
spec 11793 5 11809
spec 11780 1 11810
mp 430 11811 2753
mp 108 11812 2753
mp 11715 11770 11813
intro 11814
intro 11815
gen 11816
gen 11817
gen 11818
gen 11819
mp 2362 11709 11820
intro 11821
imp 614 89
spec 354 112 11450
= 380 112
imp 11825 89
all 11826
imp 11827 89
spec 181 17 2753
imp 121 2325
imp 430 11830
= 1589 17
imp 11832 89
all 11833
imp 11834 89
imp 108 7664
imp 11835 11836
all 11837
spec 125 168 2753
spec 11838 5 11839
spec 11831 17 11840
mp 2321 11841 2753
imp 2296 10602
imp 10616 11843
imp 10598 11844
imp 10546 11845
imp 7105 10681
imp 10695 11847
imp 10677 11848
imp 10625 11849
all 11850
imp 7175 625
imp 10770 11852
imp 10756 11853
imp 10705 11854
all 11855
all 11856
imp 10847 2336
imp 10833 11858
imp 10781 11859
all 11860
all 11861
all 11862
spec 2343 127 2753
spec 11863 112 11864
spec 11857 17 11865
spec 11851 5 11866
spec 11846 1 11867
mp 2243 11868 2753
mp 2317 11869 2753
mp 1280 11870 2753
mp 614 11871 2753
mp 625 11842 11872
mp 11828 11829 11873
intro 11874
mp 11823 11824 11875
intro 11876
intro 11877
intro 11878
intro 11879
gen 11880
gen 11881
gen 11882
gen 11883
gen 11884
mp 2350 11822 11885
intro 11886
imp 2321 89
imp 2325 89
imp 11889 614
spec 1999 17 2753
spec 11890 5 11891
spec 7677 1 7678
spec 11837 112 11893
imp 10616 7664
imp 430 11895
imp 10598 11896
imp 2230 11897
imp 10546 11898
imp 10695 7674
imp 11835 11900
imp 10677 11901
imp 1451 11902
imp 10625 11903
all 11904
imp 10770 9904
imp 2321 11906
imp 10756 11907
imp 2760 11908
imp 10705 11909
all 11910
all 11911
imp 10847 2325
imp 2321 11913
imp 10833 11914
imp 610 11915
imp 10781 11916
all 11917
all 11918
all 11919
spec 2334 127 2753
spec 11920 112 11921
spec 11912 17 11922
spec 11905 5 11923
spec 11899 1 11924
mp 2243 11925 2753
spec 11213 1 11214
spec 11212 112 11927
imp 10616 223
imp 10695 223
all 11930
spec 1388 127 2753
spec 11210 127 11215
mp 1695 11933 11217
mp 2243 11934 2753
mp 2230 11932 11935
spec 11931 5 11936
spec 11929 1 11937
mp 1280 11938 2753
mp 223 11928 11939
mp 614 11940 2753
mp 610 11926 11941
mp 2317 11942 2753
mp 2321 11943 2753
mp 1280 11944 2753
mp 2325 11894 11945
mp 614 11946 2753
mp 11382 11383 11947
intro 11948
mp 11888 11892 11949
intro 11950
intro 11951
intro 11952
intro 11953
gen 11954
gen 11955
gen 11956
gen 11957
gen 11958
mp 2344 11887 11959
intro 11960
+ 1088 1
= 11962 17
imp 11963 89
all 11964
imp 11965 89
* 17 757
= 1477 11967
imp 11968 89
all 11969
imp 11970 89
+ 11967 1
= 11972 5
imp 11973 89
all 11974
imp 11975 89
imp 11976 7674
imp 11971 11977
* 1 359
spec 9907 11979 9909
spec 11978 5 11980
mp 2300 11981 2753
imp 10014 2265
all 11983
all 11984
* 112 902
s 11986
+ 11987 1
= 11988 10023
imp 11989 89
all 11990
imp 11991 89
+ 10028 11986
= 17 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 11992 11998
imp 11999 89
imp 12000 89
imp 11985 12001
imp 12002 89
imp 12003 89
imp 466 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 10098 10563
all 12013
all 12014
* 127 935
s 12016
+ 12017 1
= 12018 10104
imp 12019 89
all 12020
imp 12021 89
+ 10109 12016
= 17 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 12022 12028
imp 12029 89
imp 12030 89
imp 12015 12031
imp 12032 89
imp 12033 89
imp 466 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 11069 2281
imp 12043 89
imp 12044 89
imp 466 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 12053 11976
imp 12042 12054
imp 11774 12055
imp 2760 12056
= 169 1417
imp 12058 89
all 12059
imp 12060 89
imp 12061 10642
all 12062
all 12063
s 1414
* 12065 5
s 12066
= 358 12067
imp 12068 89
all 12069
imp 12070 89
* 1 12067
+ 12072 127
= 17 12073
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 12071 12078
imp 12079 89
imp 12080 89
imp 12064 12081
imp 12082 89
imp 12083 89
imp 466 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 11091 8844
imp 12093 89
imp 12094 89
imp 466 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 108
imp 12092 12104
imp 11784 12105
imp 2802 12106
all 12107
= 169 6128
imp 12109 89
all 12110
imp 12111 89
imp 12112 10721
all 12113
all 12114
s 1478
* 12116 5
s 12117
= 358 12118
imp 12119 89
all 12120
imp 12121 89
* 1 12118
+ 12123 127
= 17 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12122 12129
imp 12130 89
imp 12131 89
imp 12115 12132
imp 12133 89
imp 12134 89
imp 466 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 11166
imp 11797 12144
imp 2828 12145
all 12146
all 12147
spec 11203 231 11204
spec 12148 17 12149
spec 12108 11979 12150
spec 12057 5 12151
mp 1451 12152 11219
mp 430 12153 2753
* 112 935
s 12155
+ 12156 1
= 12157 10104
imp 12158 89
all 12159
imp 12160 89
+ 10109 12155
= 17 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12161 12167
imp 12168 89
imp 12169 89
imp 12015 12170
imp 12171 89
imp 12172 89
imp 466 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 10577 12181
imp 1005 10642
all 12183
all 12184
* 112 1416
s 12186
+ 12187 1
= 12188 1014
imp 12189 89
all 12190
imp 12191 89
+ 1019 12186
= 17 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12192 12198
imp 12199 89
imp 12200 89
imp 12185 12201
imp 12202 89
imp 12203 89
imp 466 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 10770 12212
all 12213
spec 1042 359 2753
spec 12214 112 12215
spec 12182 1 12216
mp 2292 12217 2753
mp 12012 12154 12218
mp 11062 12219 2753
mp 11966 11982 12220
intro 12221
mp 2300 12222 11232
intro 12223
mp 2296 12224 11240
intro 12225
mp 2303 12226 11248
intro 12227
mp 2292 12228 11256
intro 12229
mp 2306 12230 2753
mp 11835 2753 12231
intro 12232
gen 12233
mp 2308 11041 12234
intro 12235
dne 12236
intro 12237
intro 12238
intro 12239
intro 12240
intro 12241
gen 12242
gen 12243
gen 12244
gen 12245
gen 12246
mp 2335 11961 12247
intro 12248
= 313 5
imp 12250 89
all 12251
imp 12252 89
imp 192 121
imp 12253 12254
spec 2190 5 2753
spec 12255 1 12256
= 2244 127
imp 12258 89
all 12259
imp 12260 89
imp 8825 2265
all 12262
all 12263
= 1589 8830
imp 12265 89
all 12266
imp 12267 89
+ 8835 359
= 17 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12268 12274
imp 12275 89
imp 12276 89
imp 12264 12277
imp 12278 89
imp 12279 89
imp 466 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 2292 12253
imp 12288 12289
imp 12261 12290
= 2542 359
imp 12292 89
all 12293
imp 12294 89
imp 9693 10563
all 12296
all 12297
imp 12298 11140
imp 12299 89
imp 12300 89
imp 466 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 10577 2187
imp 12309 12310
imp 12295 12311
all 12312
= 2537 112
imp 12314 89
all 12315
imp 12316 89
imp 1473 10642
all 12318
all 12319
= 358 1480
imp 12321 89
all 12322
imp 12323 89
+ 1485 127
= 17 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 89
imp 12320 12333
imp 12334 89
imp 12335 89
imp 466 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 1162 10642
all 12345
all 12346
imp 12347 1197
imp 12348 89
imp 12349 89
imp 466 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 2187
imp 12344 12359
imp 12317 12360
all 12361
all 12362
imp 10724 2207
imp 12364 89
imp 12365 89
imp 466 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 11165 2187
imp 12374 12375
imp 132 12376
all 12377
all 12378
all 12379
spec 2225 127 2753
spec 12380 112 12381
spec 12363 17 12382
spec 12313 5 12383
spec 12291 1 12384
mp 132 12385 2753
mp 2218 12386 2753
mp 2023 12387 2753
mp 2187 12257 12388
spec 6825 1 6826
imp 2292 223
mp 2230 11932 2753
spec 11931 17 12392
spec 12391 1 12393
mp 2023 12394 2753
mp 223 12390 12395
subst 1748 1 0 2753 7034
mp 2531 12396 12397
intro 12398
mp 192 12389 12399
intro 12400
intro 12401
intro 12402
intro 12403
gen 12404
gen 12405
gen 12406
gen 12407
gen 12408
mp 2239 12249 12409
intro 12410
imp 10695 89
all 12412
imp 10770 89
all 12414
imp 12415 89
spec 1047 359 2753
spec 12416 1 12417
= 9569 112
imp 12419 89
all 12420
imp 12421 89
* 359 1
= 12423 5
imp 12424 89
all 12425
imp 12426 89
imp 10566 12277
imp 12428 89
imp 12429 89
imp 466 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
* 750 112
s 12439
+ 12440 1
= 12441 8830
imp 12442 89
all 12443
imp 12444 89
+ 8835 12439
= 17 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
imp 12453 89
imp 10566 12454
imp 12455 89
imp 12456 89
imp 466 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
s 4775
+ 12466 1
= 12467 9698
imp 12468 89
all 12469
imp 12470 89
+ 9703 4775
= 17 12472
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 12471 12477
imp 12478 89
imp 12479 89
imp 10645 12480
imp 12481 89
imp 12482 89
imp 466 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
= 395 1
imp 10656 12492
imp 12491 12493
imp 1473 10721
all 12495
all 12496
imp 12497 12333
imp 12498 89
imp 12499 89
imp 466 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12497 10147
imp 12509 89
imp 12510 89
imp 466 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12519 104
imp 12508 12520
all 12521
imp 11185 1233
imp 12523 89
imp 12524 89
imp 466 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 11196 104
imp 12533 12534
all 12535
all 12536
spec 1249 750 2753
spec 12537 127 12538
spec 12522 313 12539
spec 12494 17 12540
imp 749 10642
all 12542
all 12543
= 12467 10908
imp 12545 89
all 12546
imp 12547 89
+ 10913 4775
= 17 12549
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 12548 12554
imp 12555 89
imp 12556 89
imp 12544 12557
imp 12558 89
imp 12559 89
imp 466 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
+ 1469 757
= 169 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 10642
all 12574
all 12575
* 757 112
s 12577
+ 12578 1
+ 935 359
s 12580
* 12581 5
s 12582
= 12579 12583
imp 12584 89
all 12585
imp 12586 89
* 1 12583
+ 12588 12577
= 17 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12587 12594
imp 12595 89
imp 12596 89
imp 12576 12597
imp 12598 89
imp 12599 89
imp 466 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12358 12608
+ 1390 750
= 169 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 10721
all 12615
all 12616
* 902 112
s 12618
+ 12619 1
+ 1416 127
s 12621
* 12622 5
s 12623
= 12620 12624
imp 12625 89
all 12626
imp 12627 89
* 1 12624
+ 12629 12618
= 17 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12628 12635
imp 12636 89
imp 12637 89
imp 12617 12638
imp 12639 89
imp 12640 89
imp 466 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 10847 12649
all 12650
= 1477 9698
imp 12652 89
all 12653
imp 12654 89
+ 9703 750
= 17 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 12663 89
imp 12298 12664
imp 12665 89
imp 12666 89
imp 466 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12320 10147
imp 12676 89
imp 12677 89
imp 466 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 895 10798
all 12687
all 12688
imp 12689 989
imp 12690 89
imp 12691 89
imp 466 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
+ 1648 750
= 169 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 10798
all 12706
all 12707
+ 1469 127
s 12709
* 12710 5
s 12711
= 1291 12712
imp 12713 89
all 12714
imp 12715 89
* 1 12712
+ 12717 1289
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12716 12723
imp 12724 89
imp 12725 89
imp 12708 12726
imp 12727 89
imp 12728 89
imp 466 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12700 12737
all 12738
all 12739
imp 12686 12740
* 5 1639
s 12742
+ 12743 1
= 12744 491
imp 12745 89
all 12746
imp 12747 89
+ 496 12742
= 127 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12748 12754
imp 12755 89
imp 485 12756
imp 895 12757
all 12758
all 12759
imp 12760 989
imp 12761 89
imp 12762 89
imp 466 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 1285 12757
all 12772
all 12773
imp 12774 1309
imp 12775 89
imp 12776 89
imp 466 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12771 12785
all 12786
all 12787
imp 10847 12788
all 12789
spec 1326 750 2753
spec 12790 359 12791
spec 12741 112 12792
mp 12675 12793 2753
spec 12651 5 12794
spec 12609 1 12795
mp 10695 12796 2753
subst 12568 717 127 2753 12797
mp 12465 12541 12798
mp 12438 12799 2753
= 313 313
= 9569 395
imp 12802 89
spec 12803 1 2753
refl 313
law 12805
mp 12801 12804 12806
intro 12807
subst 12427 313 17 12800 12808
mp 12422 2753 12809
intro 12810
gen 12811
mp 12413 12418 12812
intro 12813
dne 12814
mp 533 2753 12815
intro 12816
gen 12817
mp 131 2753 12818
intro 12819
dne 12820
intro 12821
intro 12822
intro 12823
gen 12824
gen 12825
gen 12826
gen 12827
gen 12828
mp 2226 12411 12829
intro 12830
all 1342
imp 12832 89
= 113 148
imp 12834 89
all 12835
imp 12836 89
= 128 146
imp 12838 89
all 12839
imp 12840 89
imp 11295 848
imp 12841 12842
spec 10477 70 10478
spec 12843 5 12844
= 128 395
imp 12846 89
all 12847
imp 12848 89
imp 223 12849
spec 547 17 2753
spec 12850 1 12851
spec 7119 1 7120
mp 97 12853 7437
subst 191 0 1 2753 3840
mp 191 2753 12855
intro 12856
mp 6824 12854 12857
mp 223 12852 12858
mp 12837 12845 12859
= 148 1
imp 12861 11295
spec 110 70 2753
spec 12862 5 12863
mp 2184 12864 2753
mp 12833 12860 12865
intro 12866
mul0 17
law 12868
= 148 313
refl 70
law 12871
subst 12870 1 0 2753 12872
subst 12861 9447 0 12869 12873
= 1 148
subst 12875 70 5 2753 12872
subst 402 70 0 12874 12876
mp 269 2753 12877
intro 12878
mp 192 12867 12879
mp 117 2753 12880
intro 12881
gen 12882
mp 2186 2753 12883
intro 12884
dne 12885
intro 12886
intro 12887
gen 12888
gen 12889
mp 2191 12831 12890
intro 12891
= 51 51
imp 1689 12893
+ 1700 51
= 12895 51
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 2417 12900
imp 12901 89
imp 1695 12902
imp 12903 89
imp 12894 12904
imp 12905 89
imp 1689 2590
= 2655 51
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 2654 12912
imp 12913 89
imp 1695 12914
imp 12915 89
imp 12907 12916
imp 12917 89
imp 2181 104
imp 12918 12919
all 12920
imp 268 2590
= 1051 51
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 952 12927
imp 12928 89
imp 274 12929
imp 12930 89
imp 12922 12931
imp 12932 89
imp 268 1131
= 314 51
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 253 12939
imp 12940 89
imp 274 12941
imp 12942 89
imp 12934 12943
imp 12944 89
imp 12945 104
imp 12933 12946
all 12947
all 12948
spec 1067 51 2753
spec 12949 450 12950
spec 12921 1 12951
spec 12920 51 12952
mp 2181 12953 2753
* 450 0
+ 12955 51
= 12956 51
imp 12957 89
imp 2417 12958
imp 12959 89
+ 12955 1
= 12961 51
imp 12962 89
imp 1753 12963
imp 12964 89
imp 12965 2181
= 7445 51
imp 12967 89
imp 1753 12968
imp 12969 89
imp 12970 2181
all 12971
= 254 51
imp 12973 89
imp 253 12974
imp 12975 89
imp 12976 12945
all 12977
all 12978
spec 329 51 2753
spec 12979 450 12980
spec 12972 0 12981
spec 12966 51 12982
= 451 6
imp 12984 89
all 12985
imp 12986 89
imp 223 12987
spec 175 51 2753
spec 12988 51 12989
spec 92 51 2753
mp 6823 12990 12991
mp 2417 2753 12992
= 12956 1
+ 0 51
spec 3 51 2753
+ 1 51
= 12956 12997
= 12955 1
* 9916 0
mul0 9916
law 13001
* 1 0
= 12955 13003
refl 12955
law 13005
subst 13004 450 9916 9965 13006
subst 12999 13000 0 13002 13007
refl 12956
law 13009
subst 12998 12955 0 13008 13010
subst 12994 12995 51 12996 13011
mp 12957 12993 13012
intro 13013
mp 12960 12983 13014
mp 12906 12954 13015
intro 13016
gen 13017
mp 2183 12892 13018
intro 13019
imp 1899 89
spec 198 1 2753
mp 192 13022 2753
imp 2008 191
imp 1280 2031
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 274 13029
imp 2004 13030
imp 13031 89
imp 1069 13032
imp 13033 89
imp 13034 89
imp 13024 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 2248 191
imp 895 2265
all 13042
all 13043
imp 13044 989
imp 13045 89
imp 13046 89
imp 466 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
= 380 1088
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 552 13060
imp 13061 89
imp 13062 89
imp 13055 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 301 13068
imp 2243 13069
imp 13070 89
imp 297 13071
imp 13072 89
imp 13073 89
imp 13041 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
subst 331 5 193 2753 6777
= 2097 1088
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 2095 13085
imp 13086 89
imp 13087 89
imp 13055 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 2091 13093
imp 2243 13094
imp 13095 89
imp 2087 13096
imp 13097 89
imp 13098 89
imp 13041 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
spec 2123 17 2753
imp 1953 89
imp 848 89
imp 13107 278
spec 355 17 2753
spec 13108 51 13109
mp 13106 13110 2753
mp 1949 13105 13111
spec 13104 1 13112
subst 13079 193 5 13080 13113
mp 13040 2753 13114
intro 13115
gen 13116
mp 196 13023 13117
intro 13118
dne 13119
mp 2167 2753 13120
intro 13121
spec 2165 0 2753
imp 1953 1900
imp 470 1178
all 13125
all 13126
imp 13127 1119
imp 13128 89
imp 13129 89
imp 466 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 2063
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 223 13143
imp 1949 13144
imp 13145 89
imp 1902 13146
imp 13147 89
imp 13148 89
imp 13124 13149
imp 13150 89
spec 2160 5 2753
subst 13151 0 1 12397 13152
mp 1942 13123 13153
intro 13154
mp 2167 2753 13155
intro 13156
mp 192 13122 13157
intro 13158
dne 13159
mp 2167 2753 13160
intro 13161
imp 1953 13151
spec 2163 5 2753
spec 13163 1 13164
mp 1899 13165 2753
mp 1942 13123 13166
intro 13167
mp 2167 2753 13168
intro 13169
mp 13021 13162 13170
intro 13171
dne 13172
gen 13173
gen 13174
mp 2169 13020 13175
intro 13176
mp 1901 2753 9494
mp 1902 2753 9494
spec 181 51 2753
imp 121 2085
imp 1949 13181
imp 108 2085
imp 1906 13183
all 13184
spec 125 450 2753
spec 13185 5 13186
spec 13182 51 13187
mp 1906 13188 2753
mp 1899 13189 2753
mp 2412 13180 13190
intro 13191
dne 13192
intro 13193
intro 13194
mp 1936 13179 13195
intro 13196
mp 1939 13178 13197
intro 13198
intro 13199
gen 13200
gen 13201
mp 2164 13177 13202
intro 13203
mp 2129 2753 9494
mp 2130 2753 9494
spec 181 0 2753
= 2 0
imp 13208 89
all 13209
imp 13210 89
imp 97 223
imp 2134 13212
spec 11213 0 11214
spec 13213 0 13214
mp 2134 13215 2753
spec 92 0 2753
mp 13211 13216 13217
mp 2134 13207 13218
intro 13219
dne 13220
intro 13221
intro 13222
mp 2154 13206 13223
intro 13224
mp 2157 13205 13225
intro 13226
gen 13227
mp 2161 13204 13228
intro 13229
s 6
= 13231 0
imp 13232 191
= 219 489
imp 13234 89
all 13235
imp 13236 89
= 8 2096
imp 13238 89
all 13239
imp 13240 89
s 2096
+ 13242 1
= 13243 1969
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 13241 13248
imp 13249 89
imp 13250 89
imp 1968 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13237 13256
imp 1949 13257
imp 13258 89
imp 13233 13259
imp 13260 89
imp 13261 89
imp 1954 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 2121 13267
all 13268
imp 1899 191
imp 8306 191
= 451 1921
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 2128 13276
imp 13277 89
imp 13278 89
imp 1000 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 6823 13284
imp 1906 13285
imp 13286 89
imp 13271 13287
imp 13288 89
imp 13289 89
imp 13270 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
ind 2121
imp 8306 1900
= 451 2139
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 2128 13302
imp 13303 89
imp 13304 89
imp 1130 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 6823 13310
imp 2085 13311
imp 13312 89
imp 13297 13313
imp 13314 89
imp 13315 89
imp 2129 13316
imp 13317 89
spec 13293 0 2753
spec 1944 1 2753
spec 1943 51 13320
mp 2085 13321 2753
mp 13318 13319 13322
intro 13323
mp 13295 13296 13324
= 489 0
imp 13326 191
= 219 2096
imp 13328 89
all 13329
imp 13330 89
= 8 1012
imp 13332 89
all 13333
imp 13334 89
s 1012
+ 13336 1
= 13337 486
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
imp 13344 89
imp 1280 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13331 13350
imp 2004 13351
imp 13352 89
imp 13327 13353
imp 13354 89
imp 13355 89
imp 13024 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
= 219 231
imp 13362 89
all 13363
imp 13364 89
= 168 0
imp 13366 191
= 8 357
imp 13368 89
all 13369
imp 13370 89
+ 1012 1
= 13372 486
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13371 13377
imp 13378 89
imp 13379 89
imp 1280 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13365 13385
imp 2004 13386
imp 13387 89
imp 13367 13388
imp 13389 89
imp 13390 89
imp 13024 13391
imp 13392 89
imp 13393 13385
imp 13365 13394
imp 2004 13395
imp 13076 13068
imp 301 13397
imp 2243 13398
all 13399
spec 1995 17 2753
spec 13400 6 13401
spec 13396 1 13402
mp 1949 13403 2753
spec 229 5 2753
mp 2091 13404 13405
mp 2118 13406 2753
= 2096 0
imp 13408 191
= 219 1012
imp 13410 89
all 13411
imp 13412 89
s 360
= 8 13414
imp 13415 89
all 13416
imp 13417 89
s 13414
+ 13419 1
= 13420 1088
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 13418 13425
imp 13426 89
imp 13427 89
imp 13055 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13413 13433
imp 2243 13434
imp 13435 89
imp 13409 13436
imp 13437 89
imp 13438 89
imp 13041 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 2008 2086
imp 13326 2086
= 169 3524
imp 13447 89
all 13448
imp 13449 89
imp 13450 1266
all 13451
all 13452
* 13414 5
s 13454
= 380 13455
imp 13456 89
all 13457
imp 13458 89
* 1 13455
+ 13460 112
= 17 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 13459 13466
imp 13467 89
imp 13468 89
imp 13453 13469
imp 13470 89
imp 13471 89
imp 466 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 13345
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13331 13485
imp 2004 13486
imp 13487 89
imp 13446 13488
imp 13489 89
imp 13490 89
imp 13445 13491
imp 13492 89
spec 13442 6 2753
imp 2248 13366
imp 191 13366
= 380 10023
imp 13497 89
all 13498
imp 13499 89
+ 10028 112
= 17 13501
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 13500 13506
imp 13507 89
imp 13508 89
imp 11985 13509
imp 13510 89
imp 13511 89
imp 466 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
= 169 1088
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 204 13525
imp 13526 89
imp 13527 89
imp 13520 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 223 13533
imp 2243 13534
imp 13535 89
imp 13496 13536
imp 13537 89
imp 13538 89
imp 13495 13539
imp 13540 89
+ 1969 1
= 13542 2096
imp 13543 89
all 13544
imp 13545 89
* 17 359
+ 13547 1
= 13548 5
imp 13549 89
all 13550
imp 13551 89
= 8 13547
imp 13553 89
all 13554
imp 13555 89
= 1969 1
imp 13556 13557
imp 13552 13558
spec 214 1209 2753
spec 13559 489 13560
= 13337 5
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13566 13335
spec 1999 489 2753
spec 13567 1209 13568
mp 13248 13569 2753
mp 13546 13561 13570
mp 2101 13571 2753
imp 1005 1178
all 13573
all 13574
* 112 750
s 13576
+ 13577 1
= 13578 1014
imp 13579 89
all 13580
imp 13581 89
+ 1019 13576
= 17 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13590 89
imp 13575 13591
imp 13592 89
imp 13593 89
imp 466 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13480 13541
imp 2243 13603
imp 2546 269
imp 1162 10563
all 13606
all 13607
imp 13608 1197
imp 13609 89
imp 13610 89
imp 466 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
= 169 970
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 204 13624
imp 13625 89
imp 13626 89
imp 13619 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 223 13632
imp 10546 13633
imp 13634 89
imp 2055 13635
imp 13636 89
imp 13637 89
imp 13605 13638
imp 13639 89
imp 13055 13640
imp 10546 13641
all 13642
spec 2080 112 2753
spec 13643 6 13644
spec 13604 1209 13645
mp 2004 13646 2753
* 112 757
s 13648
+ 13649 1
= 13650 13455
imp 13651 89
all 13652
imp 13653 89
+ 13460 13648
= 17 13655
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 13654 13660
imp 13661 89
imp 13662 89
imp 13453 13663
imp 13664 89
imp 13665 89
imp 466 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 2023 13674
imp 1005 2265
all 13676
all 13677
= 11988 1014
imp 13679 89
all 13680
imp 13681 89
+ 1019 11986
= 17 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13682 13688
imp 13689 89
imp 13690 89
imp 13678 13691
imp 13692 89
imp 13693 89
imp 466 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13055 13702
all 13703
spec 1042 112 2753
spec 13704 5 13705
spec 13675 1 13706
mp 1968 13707 2753
mp 13602 13647 13708
subst 13541 1209 489 13572 13709
mp 13493 13494 13710
intro 13711
mp 13444 2753 13712
intro 13713
imp 13326 269
imp 2023 13345
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13331 13720
imp 2004 13721
imp 13722 89
imp 13715 13723
imp 13724 89
imp 13725 89
imp 2009 13726
imp 13727 89
spec 13442 5 2753
imp 13408 268
imp 2292 13428
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13413 13735
imp 2243 13736
imp 13737 89
imp 13730 13738
imp 13739 89
imp 13740 89
imp 2249 13741
imp 13742 89
imp 13341 13743
imp 13335 13744
imp 2023 13745
imp 13413 13746
imp 2243 13747
= 219 13414
imp 13749 89
all 13750
imp 13751 89
= 1012 0
imp 13753 269
= 8 10021
imp 13755 89
all 13756
imp 13757 89
s 10021
+ 13759 1
= 13760 970
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13758 13765
imp 13766 89
imp 13767 89
imp 13619 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13752 13773
imp 10546 13774
imp 13775 89
imp 13754 13776
imp 13777 89
imp 13778 89
imp 13605 13779
imp 13780 89
imp 13424 13781
imp 13418 13782
imp 13055 13783
imp 13752 13784
imp 10546 13785
all 13786
= 380 970
imp 13788 89
all 13789
imp 13790 89
imp 2541 269
= 358 1163
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 614 13797
imp 13798 89
imp 13799 89
imp 12358 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 274 13805
imp 10625 13806
imp 13807 89
imp 270 13808
imp 13809 89
imp 13810 89
imp 13792 13811
imp 13812 89
imp 13791 13813
imp 552 13814
imp 10695 13815
imp 274 13816
imp 10625 13817
all 13818
all 13819
spec 2052 112 2753
spec 13820 489 13821
spec 13787 5 13822
spec 13748 1 13823
mp 2004 13824 2753
spec 229 168 2753
mp 13331 13825 13826
mp 1968 13827 2753
= 380 2096
imp 13829 89
all 13830
imp 13831 89
= 25 357
imp 13833 89
all 13834
imp 13835 89
imp 2325 108
imp 13836 13837
spec 125 1 2753
spec 124 168 13839
spec 13838 489 13840
mp 2095 13841 2753
spec 102 168 2753
mp 13832 13842 13843
mp 13241 13828 13844
mp 13247 13845 2753
mp 13728 13729 13846
intro 13847
mp 13444 2753 13848
intro 13849
mp 13248 13714 13850
intro 13851
dne 13852
intro 13853
mp 2101 2753 2753
intro 13855
intro 13856
mp 2103 2753 13857
intro 13858
dne 13859
mp 2101 13854 13860
intro 13861
mp 2095 2753 2753
intro 13863
intro 13864
mp 2103 2753 13865
intro 13866
dne 13867
mp 2095 13862 13868
intro 13869
mp 2104 2753 2753
intro 13871
intro 13872
mp 2106 2753 13873
intro 13874
dne 13875
mp 2104 13870 13876
intro 13877
mp 1968 2753 2753
intro 13879
intro 13880
mp 2106 2753 13881
intro 13882
dne 13883
mp 1968 13878 13884
intro 13885
mp 2107 13886 2753
mp 13444 2753 13887
intro 13888
gen 13889
mp 2109 13407 13890
intro 13891
dne 13892
mp 13361 2753 13893
intro 13894
gen 13895
mp 2120 2753 13896
intro 13897
dne 13898
intro 13899
gen 13900
mp 13269 13325 13901
intro 13902
gen 13903
mp 2124 13230 13904
intro 13905
= 7 1921
imp 13907 89
all 13908
imp 13909 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 13913 89
imp 13914 89
imp 466 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
= 380 486
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 552 13928
imp 13929 89
imp 13930 89
imp 13923 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 301 13936
imp 2004 13937
imp 13938 89
imp 13912 13939
imp 13940 89
imp 13941 89
imp 13911 13942
imp 13943 89
imp 2059 13944
imp 204 13945
imp 1208 13946
imp 301 13947
imp 2004 13948
imp 2248 269
= 358 1088
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 614 13955
imp 13956 89
imp 13957 89
imp 10616 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 274 13963
imp 2243 13964
imp 13965 89
imp 270 13966
imp 13967 89
imp 13968 89
imp 13950 13969
imp 13970 89
imp 13927 13971
imp 552 13972
imp 1280 13973
imp 274 13974
imp 2243 13975
all 13976
= 358 970
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 614 13982
imp 13983 89
imp 13984 89
imp 13619 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 274 13990
imp 10546 13991
imp 13992 89
imp 270 13993
imp 13994 89
imp 13995 89
imp 13605 13996
imp 13997 89
imp 13059 13998
imp 552 13999
imp 13055 14000
imp 274 14001
imp 10546 14002
all 14003
all 14004
spec 2052 17 2753
spec 14005 1 14006
spec 13977 5 14007
spec 13949 1 14008
mp 1949 14009 2753
imp 1208 223
imp 1280 223
all 14012
spec 1388 17 2753
spec 11210 17 11215
mp 1695 14015 11217
mp 1949 14016 2753
mp 274 14014 14017
spec 14013 5 14018
spec 14011 1 14019
mp 1000 14020 2753
mp 223 14010 14021
mp 1000 14022 2753
spec 92 1 2753
mp 92 14023 14024
+ 453 1
= 14026 1921
imp 14027 89
all 14028
imp 14029 89
= 7 453
imp 14031 89
all 14032
imp 14033 89
= 169 7792
imp 14035 89
all 14036
imp 14037 89
= 7793 5
imp 14039 89
all 14040
imp 14041 89
imp 14042 186
imp 14038 14043
* 1 17
s 55
spec 7432 14046 7433
spec 14044 14045 14047
= 193 14046
= 6 1
imp 14050 186
spec 110 193 2753
spec 14051 14046 14052
= 1 453
= 453 1
spec 15 1 2753
spec 14 51 14056
= 1 11645
= 11645 1
s 8646
= 11653 193
add0 1
law 14062
refl 14060
law 14064
subst 14061 8646 1 14063 14065
addS 1 0
law 14067
subst 14059 14060 193 14066 14068
refl 12997
law 14070
subst 14058 12997 193 14069 14071
= 453 193
spec 56 1 2753
refl 14046
law 14075
subst 14073 55 1 14074 14076
subst 14055 193 12997 14072 14077
subst 14055 12997 219 14057 14078
subst 14054 14046 219 14079 14076
subst 14050 12997 219 14057 14072
subst 14050 219 14046 14080 14081
mp 14049 14053 14082
mp 14034 14048 14083
= 1070 1921
imp 14085 89
all 14086
imp 14087 89
= 14026 148
imp 14089 89
all 14090
imp 14091 89
= 7793 146
imp 14093 89
all 14094
imp 14095 89
imp 11295 14042
imp 14096 14097
+ 7706 1
= 14099 17
imp 14100 89
all 14101
imp 14102 89
= 14099 5
imp 14104 89
all 14105
imp 14106 89
imp 108 14107
imp 14103 14108
all 14109
spec 125 14046 2753
spec 14110 70 14111
spec 14098 14045 14112
= 7793 395
imp 14114 89
all 14115
imp 14116 89
imp 108 14117
imp 301 14118
imp 2004 14119
= 7793 10349
imp 14121 89
all 14122
imp 14123 89
imp 108 14124
imp 301 14125
imp 2243 14126
all 14127
spec 7810 17 7811
spec 14128 1 14129
spec 14120 1 14130
mp 1949 14131 2753
mp 223 14132 14021
mp 92 14133 14024
mp 14092 14113 14134
= 70 14045
spec 12862 14045 12863
spec 11513 1 11514
mp 14136 14137 14138
mp 14088 14135 14139
mp 14030 14084 14140
mp 13910 14025 14141
intro 14142
intro 14143
gen 14144
gen 14145
gen 14146
mp 2081 13906 14147
intro 14148
imp 3357 2085
imp 2243 14150
spec 13185 112 13186
spec 14151 51 14152
mp 2004 14153 2753
mp 2008 14154 2753
mp 2412 13180 14155
intro 14156
dne 14157
intro 14158
mp 2009 2753 14159
= 113 0
imp 14161 89
all 14162
imp 14163 89
imp 848 223
imp 610 14165
spec 11213 17 11214
spec 14166 0 14167
mp 274 14168 2753
imp 1766 848
spec 110 17 2753
spec 14170 0 14171
mp 268 14172 2753
mp 14164 14169 14173
mp 2134 13207 14174
intro 14175
dne 14176
intro 14177
mp 270 2753 14178
spec 2034 1 2753
mp 552 2753 2753
mp 1973 14181 2753
intro 14182
mp 1976 13879 14183
intro 14184
mp 1979 14180 14185
intro 14186
intro 14187
intro 14188
mp 2038 14179 14189
intro 14190
mp 2041 14160 14191
intro 14192
intro 14193
intro 14194
intro 14195
intro 14196
intro 14197
gen 14198
gen 14199
gen 14200
gen 14201
mp 2053 14149 14202
intro 14203
mp 186 2753 11452
intro 14205
dne 14206
intro 14207
gen 14208
gen 14209
mp 2000 14204 14210
intro 14211
mp 1987 2753 2753
intro 14213
intro 14214
mp 1989 2753 14215
intro 14216
dne 14217
mp 1984 2753 2753
intro 14219
intro 14220
mp 1986 14218 14221
intro 14222
dne 14223
mp 1949 14224 2753
mp 301 14225 2753
intro 14226
intro 14227
intro 14228
gen 14229
gen 14230
gen 14231
mp 1996 14212 14232
intro 14233
imp 1106 509
imp 14235 89
imp 14236 89
imp 466 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
= 7 7791
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 223 14250
imp 14251 89
imp 14252 89
imp 14245 14253
imp 14254 89
spec 1932 51 2753
spec 520 5 2753
mp 14245 2753 14257
mp 223 2753 2753
= 1 7791
spec 56 5 2753
refl 452
law 14262
subst 14260 452 5 14261 14263
subst 186 5 452 14264 2753
mp 14249 14259 14265
intro 14266
mp 14252 14258 14267
intro 14268
mp 14255 14256 14269
intro 14270
intro 14271
intro 14272
mp 1936 13179 14273
intro 14274
mp 1939 13178 14275
intro 14276
intro 14277
gen 14278
gen 14279
mp 1945 14234 14280
intro 14281
imp 1864 1103
all 14283
all 14284
imp 14285 1883
imp 14286 89
imp 14287 89
imp 466 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
* 112 127
s 14297
+ 14298 1
= 14299 1869
imp 14300 89
all 14301
imp 14302 89
+ 1874 14297
= 17 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14303 14309
imp 14310 89
imp 14311 89
imp 14285 14312
imp 14313 89
imp 14314 89
imp 466 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 1130 14323
spec 1042 1 2753
spec 1041 0 14325
spec 14324 51 14326
spec 520 1 2753
mp 520 14327 14328
subst 14296 55 1 14074 14329
gen 14330
mp 1895 14282 14331
intro 14332
+ 2779 1390
= 169 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 1410
all 14339
all 14340
+ 3002 1416
s 14342
* 14343 5
s 14344
= 380 14345
imp 14346 89
all 14347
imp 14348 89
* 1 14345
+ 14350 112
= 17 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14349 14356
imp 14357 89
imp 14358 89
imp 14341 14359
imp 14360 89
imp 14361 89
imp 466 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
all 14371
+ 1416 750
spec 8860 14373 8861
= 254 1639
imp 14375 89
imp 253 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 301 14381
imp 14382 89
imp 297 14383
imp 14384 89
imp 14385 89
all 14386
spec 2793 1 2794
+ 3922 1639
= 169 14389
imp 14390 89
all 14391
imp 14392 89
imp 14393 1410
all 14394
all 14395
+ 3863 1648
s 14397
* 14398 5
s 14399
= 380 14400
imp 14401 89
all 14402
imp 14403 89
* 1 14400
+ 14405 112
= 17 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 14404 14411
imp 14412 89
imp 14413 89
imp 14396 14414
imp 14415 89
imp 14416 89
imp 466 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
spec 8860 1649 8861
= 254 3863
imp 14429 89
imp 253 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 301 14435
imp 14436 89
imp 297 14437
imp 14438 89
imp 14439 89
all 14440
= 254 3919
imp 14442 89
imp 253 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 301 14448
imp 14449 89
imp 297 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
spec 309 1639 2753
spec 14455 1 14456
= 1416 1
= 750 5
imp 1689 14459
= 3530 17
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 3529 14465
imp 14466 89
imp 1695 14467
imp 14468 89
imp 14460 14469
imp 14470 89
= 757 17
imp 1689 14472
= 1415 450
imp 14474 89
all 14475
imp 14476 89
+ 1700 902
= 14478 112
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 14477 14483
imp 14484 89
imp 1695 14485
imp 14486 89
imp 14473 14487
imp 14488 89
imp 9686 7272
imp 14489 14490
imp 4390 104
imp 2666 14492
all 14493
imp 268 4526
= 1051 359
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 952 14500
imp 14501 89
imp 274 14502
imp 14503 89
imp 14495 14504
imp 14505 89
imp 268 7476
= 314 359
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 253 14512
imp 14513 89
imp 274 14514
imp 14515 89
imp 14507 14516
imp 14517 89
imp 14518 104
imp 14506 14519
all 14520
all 14521
spec 1067 5 2753
spec 14522 450 14523
spec 14494 750 14524
spec 14491 1 14525
imp 1689 7272
= 14478 5
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14477 14532
imp 14533 89
imp 1695 14534
imp 14535 89
imp 14527 14536
imp 14537 89
= 280 3919
imp 14539 89
imp 278 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 274 14545
imp 14546 89
imp 270 14547
imp 14548 89
+ 3870 3863
= 169 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 1410
all 14555
all 14556
s 14389
* 14558 5
s 14559
= 1589 14560
imp 14561 89
all 14562
imp 14563 89
* 1 14560
+ 14565 359
= 17 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14564 14571
imp 14572 89
imp 14573 89
imp 14557 14574
imp 14575 89
imp 14576 89
imp 466 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 2631 2797
* 935 902
+ 14587 1
= 14588 3002
imp 14589 89
imp 2832 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 2828 14595
imp 14596 89
imp 14586 14597
imp 14598 89
= 6129 9331
imp 14600 89
all 14601
imp 14602 89
+ 9336 1469
= 17 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14603 14609
imp 14610 89
imp 14611 89
imp 9329 14612
imp 14613 89
imp 14614 89
imp 466 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 3857 2956
* 2779 3002
+ 14625 1
= 14626 3919
imp 14627 89
imp 3867 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 3862 14633
imp 14634 89
imp 14624 14635
imp 14636 89
imp 3989 3003
* 3863 1639
+ 14639 1
= 14640 3922
imp 14641 89
imp 3998 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 3994 14647
imp 14648 89
imp 14638 14649
imp 14650 89
= 169 3919
imp 14652 89
all 14653
imp 14654 89
imp 14655 1410
all 14656
all 14657
+ 9095 1
* 6489 5
s 14660
= 14659 14661
imp 14662 89
all 14663
imp 14664 89
* 1 14661
+ 14666 1390
= 17 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14665 14672
imp 14673 89
imp 14674 89
imp 14658 14675
imp 14676 89
imp 14677 89
imp 466 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 2850 2631
* 1416 935
+ 14688 1
= 14689 1639
imp 14690 89
imp 2859 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 2855 14696
imp 14697 89
imp 14687 14698
imp 14699 89
+ 3951 3919
= 169 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 1410
all 14706
all 14707
+ 3960 2779
s 14709
* 14710 5
s 14711
= 1477 14712
imp 14713 89
all 14714
imp 14715 89
* 1 14712
+ 14717 750
= 17 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14716 14723
imp 14724 89
imp 14725 89
imp 14708 14726
imp 14727 89
imp 14728 89
imp 466 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
= 396 3922
imp 14738 89
imp 394 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 610 14744
imp 14745 89
imp 4914 14746
imp 14747 89
= 902 1
imp 14748 14749
imp 14737 14750
imp 14700 14751
imp 14686 14752
imp 14651 14753
imp 3988 14754
imp 4096 3857
* 3919 2779
+ 14757 1
= 14758 3960
imp 14759 89
imp 4105 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 4101 14765
imp 14766 89
imp 14756 14767
imp 14768 89
= 169 3922
imp 14770 89
all 14771
imp 14772 89
imp 14773 1410
all 14774
all 14775
+ 9160 1
s 3863
* 14778 5
s 14779
= 14777 14780
imp 14781 89
all 14782
imp 14783 89
* 1 14780
+ 14785 1648
= 17 14786
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 14784 14791
imp 14792 89
imp 14793 89
imp 14776 14794
imp 14795 89
imp 14796 89
imp 466 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 2877 2850
* 1469 1416
+ 14807 1
= 14808 2779
imp 14809 89
imp 2886 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 2882 14815
imp 14816 89
imp 14806 14817
imp 14818 89
+ 3885 3922
= 169 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 1410
all 14825
all 14826
s 14550
* 14828 5
s 14829
= 358 14830
imp 14831 89
all 14832
imp 14833 89
* 1 14830
+ 14835 127
= 17 14836
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14834 14841
imp 14842 89
imp 14843 89
imp 14827 14844
imp 14845 89
imp 14846 89
imp 466 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
= 254 3960
imp 14856 89
imp 253 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 301 14862
imp 14863 89
imp 297 14864
imp 14865 89
= 935 1
imp 14866 14867
imp 14855 14868
imp 14819 14869
imp 14805 14870
imp 14769 14871
imp 4095 14872
all 14873
imp 4204 3989
* 3922 3863
+ 14876 1
= 14877 3870
imp 14878 89
imp 4213 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 4209 14884
imp 14885 89
imp 14875 14886
imp 14887 89
= 169 3960
imp 14889 89
all 14890
imp 14891 89
imp 14892 1410
all 14893
all 14894
* 3920 5
s 14896
= 5634 14897
imp 14898 89
all 14899
imp 14900 89
* 1 14897
+ 14902 3002
= 17 14903
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
imp 14901 14908
imp 14909 89
imp 14910 89
imp 14895 14911
imp 14912 89
imp 14913 89
imp 466 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 3555 268
= 219 1390
imp 14924 89
all 14925
imp 14926 89
= 7 1648
imp 14928 89
all 14929
imp 14930 89
* 1390 112
+ 14932 1
= 14933 3863
imp 14934 89
imp 14931 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14927 14940
imp 14941 89
imp 14923 14942
imp 14943 89
+ 3900 3960
= 169 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 1410
all 14950
all 14951
s 14701
* 14953 5
s 14954
= 358 14955
imp 14956 89
all 14957
imp 14958 89
* 1 14955
+ 14960 127
= 17 14961
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 14959 14966
imp 14967 89
imp 14968 89
imp 14952 14969
imp 14970 89
imp 14971 89
imp 466 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
= 254 3870
imp 14981 89
imp 253 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 301 14987
imp 14988 89
imp 297 14989
imp 14990 89
imp 14991 402
imp 14980 14992
imp 14944 14993
imp 14922 14994
imp 14888 14995
imp 4203 14996
all 14997
all 14998
imp 4314 4096
* 3960 3919
+ 15001 1
= 15002 3951
imp 15003 89
imp 4323 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 4319 15009
imp 15010 89
imp 15000 15011
imp 15012 89
= 1477 3925
imp 15014 89
all 15015
imp 15016 89
+ 3930 750
= 17 15018
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 15017 15023
imp 15024 89
imp 15025 89
imp 3918 15026
imp 15027 89
imp 15028 89
imp 466 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
= 1507 3919
imp 15038 89
imp 394 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 610 15044
imp 15045 89
imp 1506 15046
imp 15047 89
+ 4001 3870
= 169 15049
imp 15050 89
all 15051
imp 15052 89
imp 15053 1410
all 15054
all 15055
s 14820
* 15057 5
s 15058
= 358 15059
imp 15060 89
all 15061
imp 15062 89
* 1 15059
+ 15064 127
= 17 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
imp 15072 89
imp 15056 15073
imp 15074 89
imp 15075 89
imp 466 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
= 254 3951
imp 15085 89
imp 253 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 301 15091
imp 15092 89
imp 297 15093
imp 15094 89
imp 15095 402
imp 15084 15096
imp 15048 15097
imp 15037 15098
imp 15013 15099
imp 4313 15100
all 15101
all 15102
all 15103
= 4487 3885
imp 15105 89
imp 4470 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 4466 15111
imp 15112 89
imp 4485 15113
imp 15114 89
= 1477 3963
imp 15116 89
all 15117
imp 15118 89
+ 3968 750
= 17 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 15127 89
imp 3958 15128
imp 15129 89
imp 15130 89
imp 466 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
+ 4108 3951
= 169 15140
imp 15141 89
all 15142
imp 15143 89
imp 15144 1410
all 15145
all 15146
s 14945
* 15148 5
s 15149
= 358 15150
imp 15151 89
all 15152
imp 15153 89
* 1 15150
+ 15155 127
= 17 15156
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 15154 15161
imp 15162 89
imp 15163 89
imp 15147 15164
imp 15165 89
imp 15166 89
imp 466 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
= 254 3885
imp 15176 89
imp 253 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 301 15182
imp 15183 89
imp 297 15184
imp 15185 89
imp 15186 402
imp 15175 15187
imp 1518 15188
imp 15139 15189
imp 15115 15190
imp 4460 15191
all 15192
all 15193
all 15194
all 15195
= 1415 4586
imp 15197 89
all 15198
imp 15199 89
+ 4591 902
= 17 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15200 15206
imp 15207 89
imp 15208 89
imp 4582 15209
imp 15210 89
imp 15211 89
imp 466 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
= 1457 3900
imp 15221 89
imp 1455 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 1451 15227
imp 15228 89
imp 1447 15229
imp 15230 89
= 1477 4070
imp 15232 89
all 15233
imp 15234 89
+ 4075 750
= 17 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15235 15241
imp 15242 89
imp 15243 89
imp 4066 15244
imp 15245 89
imp 15246 89
imp 466 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
+ 4216 3885
= 169 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 1410
all 15261
all 15262
s 15049
* 15264 5
s 15265
= 358 15266
imp 15267 89
all 15268
imp 15269 89
* 1 15266
+ 15271 127
= 17 15272
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
imp 15270 15277
imp 15278 89
imp 15279 89
imp 15263 15280
imp 15281 89
imp 15282 89
imp 466 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
= 254 3900
imp 15292 89
imp 253 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 301 15298
imp 15299 89
imp 297 15300
imp 15301 89
imp 15302 402
imp 15291 15303
imp 1518 15304
imp 15255 15305
imp 15231 15306
imp 15220 15307
all 15308
all 15309
all 15310
all 15311
all 15312
= 1415 4720
imp 15314 89
all 15315
imp 15316 89
+ 4725 902
= 17 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
imp 15325 89
imp 4716 15326
imp 15327 89
imp 15328 89
imp 466 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
= 1457 4001
imp 15338 89
imp 1455 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 1451 15344
imp 15345 89
imp 1447 15346
imp 15347 89
+ 4326 1469
= 169 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 1410
all 15354
all 15355
+ 4108 935
s 15357
* 15358 5
s 15359
= 358 15360
imp 15361 89
all 15362
imp 15363 89
* 1 15360
+ 15365 127
= 17 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
imp 15364 15371
imp 15372 89
imp 15373 89
imp 15356 15374
imp 15375 89
imp 15376 89
imp 466 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
= 254 4001
imp 15386 89
imp 253 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 301 15392
imp 15393 89
imp 297 15394
imp 15395 89
imp 15396 402
imp 15385 15397
imp 1518 15398
imp 1505 15399
imp 15348 15400
imp 15337 15401
all 15402
all 15403
all 15404
all 15405
all 15406
all 15407
= 1457 4108
imp 15409 89
imp 1455 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 1451 15415
imp 15416 89
imp 1447 15417
imp 15418 89
= 254 4108
imp 15420 89
imp 253 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 301 15426
imp 15427 89
imp 297 15428
imp 15429 89
imp 15430 402
imp 1555 15431
imp 1518 15432
imp 1505 15433
imp 15419 15434
imp 1444 15435
all 15436
all 15437
all 15438
all 15439
all 15440
all 15441
all 15442
spec 1580 3863 2753
spec 15443 2779 15444
spec 15408 1390 15445
spec 15313 1639 15446
spec 15196 1648 15447
spec 15104 902 15448
spec 14999 757 15449
spec 14874 17 15450
spec 14755 5 15451
mp 3950 15452 2753
mp 14637 15453 2753
mp 14623 15454 2753
mp 14599 15455 2753
mp 14585 15456 2753
mp 14549 15457 2753
subst 14538 757 5 15458 2753
mp 14471 14526 15459
mp 1765 15460 2753
refl 750
law 15462
subst 2680 750 1 15461 15463
= 1457 3922
imp 15465 89
imp 1455 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 1451 15471
imp 15472 89
imp 1447 15473
imp 15474 89
= 1415 14560
imp 15476 89
all 15477
imp 15478 89
+ 14565 902
= 17 15480
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 15479 15485
imp 15486 89
imp 15487 89
imp 14557 15488
imp 15489 89
imp 15490 89
imp 466 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
= 4717 14712
imp 15500 89
all 15501
imp 15502 89
+ 14717 935
= 17 15504
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 15503 15509
imp 15510 89
imp 15511 89
imp 14708 15512
imp 15513 89
imp 15514 89
imp 466 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
= 4748 3960
imp 15524 89
imp 2764 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 2760 15530
imp 15531 89
imp 4746 15532
imp 15533 89
= 127 359
imp 1689 15535
= 3321 750
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 3309 15541
imp 15542 89
imp 1695 15543
imp 15544 89
imp 15536 15545
imp 15546 89
= 1507 3922
imp 15548 89
imp 394 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 610 15554
imp 15555 89
imp 1506 15556
imp 15557 89
imp 9686 7637
imp 15558 15559
imp 14737 15560
imp 15547 15561
imp 15534 15562
imp 15523 15563
= 9042 14830
imp 15565 89
all 15566
imp 15567 89
+ 14835 1416
= 17 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15568 15574
imp 15575 89
imp 15576 89
imp 14827 15577
imp 15578 89
imp 15579 89
imp 466 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 2797 2547
* 902 757
+ 15590 1
= 15591 3870
imp 15592 89
imp 2806 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 2802 15598
imp 15599 89
imp 15589 15600
imp 15601 89
= 359 750
imp 1689 15603
= 3461 757
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 3460 15609
imp 15610 89
imp 1695 15611
imp 15612 89
imp 15604 15613
imp 15614 89
= 3525 14830
imp 15616 89
all 15617
imp 15618 89
+ 14835 757
= 17 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 15627 89
imp 14827 15628
imp 15629 89
imp 15630 89
imp 466 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
= 9725 3960
imp 15640 89
imp 9016 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 2230 15646
imp 15647 89
imp 2585 15648
imp 15649 89
imp 1765 7106
imp 15650 15651
imp 15639 15652
imp 15615 15653
imp 15602 15654
imp 15588 15655
all 15656
= 6129 14955
imp 15658 89
all 15659
imp 15660 89
+ 14960 1469
= 17 15662
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 15661 15667
imp 15668 89
imp 15669 89
imp 14952 15670
imp 15671 89
imp 15672 89
imp 466 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
= 14588 3951
imp 15682 89
imp 2832 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 2828 15688
imp 15689 89
imp 14586 15690
imp 15691 89
= 750 757
imp 1689 15693
= 3530 902
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 3529 15699
imp 15700 89
imp 1695 15701
imp 15702 89
imp 15694 15703
imp 15704 89
= 1589 14955
imp 15706 89
all 15707
imp 15708 89
+ 14960 359
= 17 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15709 15715
imp 15716 89
imp 15717 89
imp 14952 15718
imp 15719 89
imp 15720 89
imp 466 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
= 280 3870
imp 15730 89
imp 278 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 274 15736
imp 15737 89
imp 270 15738
imp 15739 89
imp 1765 7176
imp 15740 15741
imp 15729 15742
imp 15705 15743
imp 15692 15744
imp 15681 15745
all 15746
all 15747
= 14659 15059
imp 15749 89
all 15750
imp 15751 89
+ 15064 1390
= 17 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 15752 15758
imp 15759 89
imp 15760 89
imp 15056 15761
imp 15762 89
imp 15763 89
imp 466 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
= 14689 3885
imp 15773 89
imp 2859 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 2855 15779
imp 15780 89
imp 14687 15781
imp 15782 89
= 1589 15059
imp 15784 89
all 15785
imp 15786 89
+ 15064 359
= 17 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15787 15793
imp 15794 89
imp 15795 89
imp 15056 15796
imp 15797 89
imp 15798 89
imp 466 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
= 280 3951
imp 15808 89
imp 278 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 274 15814
imp 15815 89
imp 270 15816
imp 15817 89
imp 15818 1767
imp 15807 15819
imp 3453 15820
imp 15783 15821
imp 15772 15822
all 15823
all 15824
all 15825
= 14777 15150
imp 15827 89
all 15828
imp 15829 89
+ 15155 1648
= 17 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15830 15836
imp 15837 89
imp 15838 89
imp 15147 15839
imp 15840 89
imp 15841 89
imp 466 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 2877 1446
* 1469 359
+ 15852 1
= 15853 3900
imp 15854 89
imp 2886 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 2882 15860
imp 15861 89
imp 15851 15862
imp 15863 89
= 1589 15150
imp 15865 89
all 15866
imp 15867 89
+ 15155 359
= 17 15869
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
imp 15868 15874
imp 15875 89
imp 15876 89
imp 15147 15877
imp 15878 89
imp 15879 89
imp 466 15880
imp 15881 89
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
= 280 3885
imp 15889 89
imp 278 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 274 15895
imp 15896 89
imp 270 15897
imp 15898 89
imp 15899 1767
imp 15888 15900
imp 1712 15901
imp 15864 15902
imp 15850 15903
all 15904
all 15905
all 15906
all 15907
= 1415 15266
imp 15909 89
all 15910
imp 15911 89
+ 15271 902
= 17 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15912 15918
imp 15919 89
imp 15920 89
imp 15263 15921
imp 15922 89
imp 15923 89
imp 466 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 1589 15266
imp 15933 89
all 15934
imp 15935 89
+ 15271 359
= 17 15937
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 15936 15942
imp 15943 89
imp 15944 89
imp 15263 15945
imp 15946 89
imp 15947 89
imp 466 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
= 280 3900
imp 15957 89
imp 278 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 274 15963
imp 15964 89
imp 270 15965
imp 15966 89
imp 15967 1767
imp 15956 15968
imp 1712 15969
imp 15348 15970
imp 15932 15971
all 15972
all 15973
all 15974
all 15975
all 15976
= 1415 15360
imp 15978 89
all 15979
imp 15980 89
+ 15365 902
= 17 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15981 15987
imp 15988 89
imp 15989 89
imp 15356 15990
imp 15991 89
imp 15992 89
imp 466 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
= 1589 15360
imp 16002 89
all 16003
imp 16004 89
+ 15365 359
= 17 16006
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 16005 16011
imp 16012 89
imp 16013 89
imp 15356 16014
imp 16015 89
imp 16016 89
imp 466 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
= 280 4001
imp 16026 89
imp 278 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 274 16032
imp 16033 89
imp 270 16034
imp 16035 89
imp 16036 1767
imp 16025 16037
imp 1712 16038
imp 15419 16039
imp 16001 16040
all 16041
all 16042
all 16043
all 16044
all 16045
all 16046
spec 16047 1390 2753
spec 15977 359 16048
spec 15908 127 16049
spec 15826 112 16050
spec 15748 17 16051
spec 15657 5 16052
spec 15564 1 16053
mp 15499 16054 2753
mp 15475 16055 2753
mp 1712 16056 2753
mp 14585 16057 2753
mp 14549 16058 2753
mp 1765 16059 2753
subst 7637 1 750 15464 16060
= 935 127
imp 1689 16062
= 9042 450
imp 16064 89
all 16065
imp 16066 89
+ 1700 1416
= 16068 359
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
imp 16067 16073
imp 16074 89
imp 1695 16075
imp 16076 89
imp 16063 16077
imp 16078 89
= 1416 359
imp 1689 16080
= 6134 750
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 6133 16086
imp 16087 89
imp 1695 16088
imp 16089 89
imp 16081 16090
imp 16091 89
imp 2915 14458
imp 16092 16093
imp 5143 104
imp 3856 16095
all 16096
imp 268 6035
= 1051 902
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 952 16103
imp 16104 89
imp 274 16105
imp 16106 89
imp 16098 16107
imp 16108 89
imp 7570 104
imp 16109 16110
all 16111
all 16112
spec 1067 127 2753
spec 16113 450 16114
spec 16097 935 16115
spec 16094 112 16116
imp 1689 14458
= 6134 5
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 6133 16123
imp 16124 89
imp 1695 16125
imp 16126 89
imp 16118 16127
imp 16128 89
imp 3555 2877
* 1390 1469
+ 16131 1
= 16132 1639
imp 16133 89
imp 14931 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 14927 16139
imp 16140 89
imp 16130 16141
imp 16142 89
= 5634 9331
imp 16144 89
all 16145
imp 16146 89
+ 9336 3002
= 17 16148
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 16147 16153
imp 16154 89
imp 16155 89
imp 9329 16156
imp 16157 89
imp 16158 89
imp 466 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
= 6464 14661
imp 16168 89
all 16169
imp 16170 89
+ 14666 1639
= 17 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16171 16177
imp 16178 89
imp 16179 89
imp 14658 16180
imp 16181 89
imp 16182 89
imp 466 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 3630 3555
= 219 1648
imp 16193 89
all 16194
imp 16195 89
= 7 3002
imp 16197 89
all 16198
imp 16199 89
* 1648 1390
+ 16201 1
= 16202 2779
imp 16203 89
imp 16200 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16196 16209
imp 16210 89
imp 16192 16211
imp 16212 89
= 2765 3960
imp 16214 89
imp 2764 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 2760 16220
imp 16221 89
imp 2756 16222
imp 16223 89
= 1469 1
imp 16224 16225
imp 15523 16226
imp 16213 16227
imp 16191 16228
imp 5678 16229
imp 3988 16230
= 6490 14780
imp 16232 89
all 16233
imp 16234 89
+ 14785 2779
= 17 16236
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 16235 16241
imp 16242 89
imp 16243 89
imp 14776 16244
imp 16245 89
imp 16246 89
imp 466 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 2956 3630
= 219 3002
imp 16257 89
all 16258
imp 16259 89
= 7 1639
imp 16261 89
all 16262
imp 16263 89
* 3002 1648
+ 16265 1
= 16266 3863
imp 16267 89
imp 16264 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16260 16273
imp 16274 89
imp 16256 16275
imp 16276 89
= 1390 1
imp 14991 16278
imp 14855 16279
imp 16277 16280
imp 16255 16281
imp 5712 16282
imp 4095 16283
all 16284
+ 14778 1
= 16286 14897
imp 16287 89
all 16288
imp 16289 89
+ 14902 3863
= 17 16291
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 16290 16296
imp 16297 89
imp 16298 89
imp 14895 16299
imp 16300 89
imp 16301 89
imp 466 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 3003 268
= 219 1639
imp 16312 89
all 16313
imp 16314 89
= 7 2779
imp 16316 89
all 16317
imp 16318 89
* 1639 112
+ 16320 1
= 16321 3919
imp 16322 89
imp 16319 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16315 16328
imp 16329 89
imp 16311 16330
imp 16331 89
imp 14980 15096
imp 16332 16333
imp 16310 16334
imp 5747 16335
imp 4203 16336
all 16337
all 16338
imp 4314 4204
* 3960 3922
+ 16341 1
= 16342 3885
imp 16343 89
imp 4323 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 4319 16349
imp 16350 89
imp 16340 16351
imp 16352 89
imp 15084 15187
imp 15558 16354
imp 15037 16355
imp 16353 16356
imp 4313 16357
all 16358
all 16359
all 16360
= 4487 3900
imp 16362 89
imp 4470 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 4466 16368
imp 16369 89
imp 4485 16370
imp 16371 89
imp 15175 15303
imp 1518 16373
imp 15139 16374
imp 16372 16375
imp 4460 16376
all 16377
all 16378
all 16379
all 16380
imp 15291 15397
imp 1518 16382
imp 15255 16383
imp 15348 16384
imp 15220 16385
all 16386
all 16387
all 16388
all 16389
all 16390
imp 15385 15431
imp 1518 16392
imp 1505 16393
imp 15419 16394
imp 15337 16395
all 16396
all 16397
all 16398
all 16399
all 16400
all 16401
= 1457 4216
imp 16403 89
imp 1455 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 1451 16409
imp 16410 89
imp 1447 16411
imp 16412 89
= 254 4216
imp 16414 89
imp 253 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 301 16420
imp 16421 89
imp 297 16422
imp 16423 89
imp 16424 402
imp 1555 16425
imp 1518 16426
imp 1505 16427
imp 16413 16428
imp 1444 16429
all 16430
all 16431
all 16432
all 16433
all 16434
all 16435
all 16436
spec 1580 3919 2753
spec 16437 2779 16438
spec 16402 1390 16439
spec 16391 1639 16440
spec 16381 3002 16441
spec 16361 1469 16442
spec 16339 1416 16443
spec 16285 359 16444
spec 16231 127 16445
mp 3950 16446 2753
mp 5664 16447 2753
mp 16167 16448 2753
mp 16143 16449 2753
mp 15499 16450 2753
mp 15475 16451 2753
subst 16129 1416 127 16452 2753
mp 16079 16117 16453
mp 1712 16454 2753
subst 14458 112 750 16061 16455
mp 2934 2753 16456
intro 16457
gen 16458
mp 8869 8871 16459
intro 16460
dne 16461
mp 2903 2753 16462
intro 16463
gen 16464
mp 14441 14457 16465
intro 16466
dne 16467
mp 2876 2753 16468
intro 16469
gen 16470
mp 14427 14428 16471
intro 16472
dne 16473
mp 2849 2753 16474
intro 16475
gen 16476
mp 8869 8871 16477
intro 16478
dne 16479
mp 2823 2753 16480
intro 16481
gen 16482
mp 14387 14388 16483
intro 16484
dne 16485
mp 2796 2753 16486
intro 16487
gen 16488
mp 14372 14374 16489
intro 16490
dne 16491
intro 16492
intro 16493
intro 16494
intro 16495
intro 16496
intro 16497
gen 16498
gen 16499
gen 16500
gen 16501
gen 16502
gen 16503
gen 16504
intro 16505
intro 16506
intro 16507
intro 16508
gen 16509
gen 16510
gen 16511
gen 16512
gen 16513
gen 16514
mp 1860 14333 16515
intro 16516
= 11522 935
imp 16518 89
imp 253 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 301 16524
imp 16525 89
imp 13912 16526
imp 16527 89
imp 268 1328
+ 14297 1
= 16530 1416
imp 16531 89
imp 278 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 274 16537
imp 16538 89
imp 16529 16539
imp 16540 89
= 1070 1416
imp 16542 89
imp 278 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 274 16548
imp 16549 89
imp 1069 16550
imp 16551 89
imp 16552 1766
imp 16541 16553
= 147 1469
imp 16555 89
imp 394 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 610 16561
imp 16562 89
imp 1329 16563
imp 16564 89
= 396 1469
imp 16566 89
imp 394 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 610 16572
imp 16573 89
imp 4914 16574
imp 16575 89
imp 16576 104
imp 16565 16577
all 16578
= 1070 1390
imp 16580 89
imp 278 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 274 16586
imp 16587 89
imp 1069 16588
imp 16589 89
imp 16590 104
imp 1747 16591
all 16592
all 16593
spec 1086 902 2753
spec 16594 5 16595
spec 16579 17 16596
spec 16554 1 16597
imp 191 1328
= 13542 1416
imp 16600 89
imp 336 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 223 16606
imp 16607 89
imp 16599 16608
imp 16609 89
* 902 750
s 16611
+ 16612 1
= 16613 1530
imp 16614 89
all 16615
imp 16616 89
+ 1535 16611
= 17 16618
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16617 16623
imp 16624 89
imp 16625 89
imp 1526 16626
imp 16627 89
imp 16628 89
imp 466 16629
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
+ 1648 1390
= 169 16638
imp 16639 89
all 16640
imp 16641 89
imp 16642 1410
all 16643
all 16644
+ 1469 1416
s 16646
* 16647 5
s 16648
= 1589 16649
imp 16650 89
all 16651
imp 16652 89
* 1 16649
+ 16654 359
= 17 16655
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16653 16660
imp 16661 89
imp 16662 89
imp 16645 16663
imp 16664 89
imp 16665 89
imp 466 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
= 380 16649
imp 16675 89
all 16676
imp 16677 89
+ 16654 112
= 17 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 16678 16684
imp 16685 89
imp 16686 89
imp 16645 16687
imp 16688 89
imp 16689 89
imp 466 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 402
imp 16674 16699
+ 3002 1648
= 169 16701
imp 16702 89
all 16703
imp 16704 89
imp 16705 1410
all 16706
all 16707
s 1519
* 16709 5
s 16710
= 358 16711
imp 16712 89
all 16713
imp 16714 89
* 1 16711
+ 16716 127
= 17 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16715 16722
imp 16723 89
imp 16724 89
imp 16708 16725
imp 16726 89
imp 16727 89
imp 466 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
= 380 16711
imp 16737 89
all 16738
imp 16739 89
+ 16716 112
= 17 16741
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16740 16746
imp 16747 89
imp 16748 89
imp 16708 16749
imp 16750 89
imp 16751 89
imp 466 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
imp 16760 104
imp 16736 16761
all 16762
+ 757 750
spec 6621 16764 6622
spec 16763 5 16765
spec 16700 1289 16766
mp 1555 16767 2753
= 380 1419
imp 16769 89
all 16770
imp 16771 89
+ 1424 112
= 17 16773
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16772 16778
imp 16779 89
imp 16780 89
imp 1413 16781
imp 16782 89
imp 16783 89
imp 466 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
* 935 112
s 16793
+ 16794 1
= 16795 16649
imp 16796 89
all 16797
imp 16798 89
+ 16654 16793
= 17 16800
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16799 16805
imp 16806 89
imp 16807 89
imp 16645 16808
imp 16809 89
imp 16810 89
imp 466 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16792 16819
+ 3002 750
= 169 16821
imp 16822 89
all 16823
imp 16824 89
imp 16825 1410
all 16826
all 16827
* 1416 112
s 16829
+ 16830 1
+ 1390 127
s 16832
* 16833 5
s 16834
= 16831 16835
imp 16836 89
all 16837
imp 16838 89
* 1 16835
+ 16840 16829
= 17 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16839 16846
imp 16847 89
imp 16848 89
imp 16828 16849
imp 16850 89
imp 16851 89
imp 466 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 2431 16860
all 16861
= 380 8986
imp 16863 89
all 16864
imp 16865 89
+ 8991 112
= 17 16867
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 16866 16872
imp 16873 89
imp 16874 89
imp 8984 16875
imp 16876 89
imp 16877 89
imp 466 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
+ 1639 750
= 169 16887
imp 16888 89
all 16889
imp 16890 89
imp 16891 1410
all 16892
all 16893
+ 1648 127
s 16895
* 16896 5
s 16897
= 1291 16898
imp 16899 89
all 16900
imp 16901 89
* 1 16898
+ 16903 1289
= 17 16904
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
imp 16902 16909
imp 16910 89
imp 16911 89
imp 16894 16912
imp 16913 89
imp 16914 89
imp 466 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 2431 16923
all 16924
all 16925
imp 16886 16926
imp 1285 1410
all 16928
all 16929
imp 16930 1309
imp 16931 89
imp 16932 89
imp 466 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 2431 16941
all 16942
all 16943
imp 2431 16944
all 16945
spec 1326 450 2753
spec 16946 757 16947
spec 16927 359 16948
mp 1444 16949 2753
spec 16862 750 16950
spec 16820 112 16951
mp 1505 16952 2753
mp 16637 16768 16953
subst 331 5 1289 16954 6777
= 4748 1416
imp 16956 89
imp 2764 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 2760 16962
imp 16963 89
imp 4746 16964
imp 16965 89
= 10350 750
imp 16967 89
imp 9016 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 2230 16973
imp 16974 89
imp 3479 16975
imp 16976 89
* 750 127
= 16978 0
imp 16979 191
= 219 4761
imp 16981 89
all 16982
imp 16983 89
= 7 16611
imp 16985 89
all 16986
imp 16987 89
* 4761 5
+ 16989 1
= 16990 1416
imp 16991 89
imp 16988 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16984 16997
imp 16998 89
imp 16980 16999
imp 17000 89
imp 16977 17001
imp 16966 17002
imp 2230 17003
imp 2760 17004
= 9069 1469
imp 17006 89
imp 2806 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 2802 17012
imp 17013 89
imp 9067 17014
imp 17015 89
* 750 5
+ 17017 1
= 17018 17
imp 17019 89
imp 1455 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 1451 17025
imp 17026 89
imp 9766 17027
imp 17028 89
= 4761 0
imp 17030 191
= 219 16611
imp 17032 89
all 17033
imp 17034 89
* 935 757
= 7 17036
imp 17037 89
all 17038
imp 17039 89
* 16611 5
+ 17041 1
= 17042 1469
imp 17043 89
imp 17040 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17035 17049
imp 17050 89
imp 17031 17051
imp 17052 89
imp 17029 17053
imp 17016 17054
imp 1451 17055
imp 2802 17056
all 17057
imp 2631 269
* 935 17
+ 17060 1
= 17061 1390
imp 17062 89
imp 2832 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 2828 17068
imp 17069 89
imp 17059 17070
imp 17071 89
= 9068 0
imp 17073 191
= 219 16793
imp 17075 89
all 17076
imp 17077 89
* 1416 127
= 7 17079
imp 17080 89
all 17081
imp 17082 89
* 16793 5
+ 17084 1
= 17085 1390
imp 17086 89
imp 17083 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17078 17092
imp 17093 89
imp 17074 17094
imp 17095 89
imp 1351 17096
imp 17072 17097
imp 274 17098
imp 2828 17099
all 17100
all 17101
= 147 1648
imp 17103 89
imp 394 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 610 17109
imp 17110 89
imp 1329 17111
imp 17112 89
= 1364 1648
imp 17114 89
imp 1362 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 1357 17120
imp 17121 89
imp 1353 17122
imp 17123 89
imp 1351 17124
imp 17113 17125
imp 274 17126
imp 610 17127
all 17128
all 17129
all 17130
spec 1383 902 2753
spec 17131 359 17132
spec 17102 112 17133
spec 17058 127 17134
spec 17005 17 17135
imp 16886 223
spec 10380 757 10382
spec 17137 359 17138
mp 1444 17139 2753
mp 1451 17136 17140
imp 16792 223
spec 10380 750 10382
spec 17142 112 17143
mp 1505 17144 2753
mp 610 17141 17145
mp 1468 17146 2753
mp 1518 17147 2753
subst 16610 1289 5 16955 17148
mp 16528 16598 17149
mp 1566 17150 2753
intro 17151
intro 17152
intro 17153
intro 17154
intro 17155
intro 17156
gen 17157
gen 17158
gen 17159
gen 17160
gen 17161
gen 17162
gen 17163
gen 17164
gen 17165
mp 1581 16517 17166
intro 17167
imp 1158 223
all 17169
imp 1386 17170
all 17171
imp 1130 223
all 17173
ind 1386
imp 1920 1131
spec 1133 5 2753
spec 17176 1 17177
mp 1130 17178 2753
subst 1748 1 51 17179 7034
subst 223 51 1 17180 12991
intro 17181
gen 17182
mp 17174 17175 17183
imp 13450 1178
all 17185
all 17186
imp 17187 13469
imp 17188 89
imp 17189 89
imp 466 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
* 1 127
= 5 17199
imp 17200 89
imp 13923 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 17198 17206
imp 1005 1266
all 17208
all 17209
imp 17210 1147
imp 17211 89
imp 17212 89
imp 466 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
= 5 11979
imp 17222 89
imp 10616 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
imp 17221 17228
all 17229
spec 1219 17 2753
spec 17230 5 17231
spec 17207 1 17232
mp 1158 17233 2753
mp 1210 2753 2753
intro 17235
intro 17236
mp 1212 2753 17237
intro 17238
dne 17239
subst 331 5 1209 17240 6777
spec 528 1 2753
spec 527 112 17242
imp 13923 223
spec 17244 1 2753
mp 1208 2753 2753
intro 17246
intro 17247
mp 1212 2753 17248
intro 17249
dne 17250
mp 1208 17245 17251
mp 223 17243 17252
mp 610 17253 2753
subst 223 1209 5 17241 17254
mp 301 2753 17255
intro 17256
gen 17257
mp 1215 17234 17258
intro 17259
dne 17260
intro 17261
gen 17262
intro 17263
gen 17264
mp 17172 17184 17265
intro 17266
gen 17267
mp 1389 17168 17268
intro 17269
mp 1337 2753 2753
intro 17271
intro 17272
mp 1339 2753 17273
intro 17274
dne 17275
mp 610 17276 2753
= 385 0
imp 17278 269
= 219 1358
imp 17280 89
all 17281
imp 17282 89
= 7 1456
imp 17284 89
all 17285
imp 17286 89
* 1358 17
+ 17288 1
= 17289 750
imp 17290 89
imp 17287 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17283 17296
imp 17297 89
imp 17279 17298
imp 17299 89
= 147 112
imp 17301 89
imp 394 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 610 17307
imp 17308 89
imp 1329 17309
mp 17308 2753 2753
intro 17311
intro 17312
mp 17310 2753 17313
intro 17314
dne 17315
mp 610 17316 2753
= 1358 0
imp 17318 268
= 219 1456
imp 17320 89
all 17321
imp 17322 89
= 7 4747
imp 17324 89
all 17325
imp 17326 89
* 1456 112
+ 17328 1
= 17329 757
imp 17330 89
imp 17327 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17323 17336
imp 17337 89
imp 17319 17338
imp 17339 89
+ 17017 17
s 17341
+ 17342 1
= 17343 1456
imp 17344 89
all 17345
imp 17346 89
+ 12423 5
+ 17288 17348
= 17349 750
imp 17350 89
imp 17347 17351
imp 17352 89
= 1456 0
imp 17354 1328
= 219 4747
imp 17356 89
all 17357
imp 17358 89
= 7 15590
imp 17360 89
all 17361
imp 17362 89
* 4747 127
+ 17364 1
= 17365 902
imp 17366 89
imp 17363 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17359 17372
imp 17373 89
imp 17355 17374
imp 17375 89
imp 17333 17376
* 4747 5
+ 17378 1
= 17379 902
imp 17380 89
imp 17363 17381
imp 17382 89
= 4747 0
imp 17384 269
= 219 15590
imp 17386 89
all 17387
imp 17388 89
= 7 14587
imp 17390 89
all 17391
imp 17392 89
* 15590 17
+ 17394 1
= 17395 935
imp 17396 89
imp 17393 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 17389 17402
imp 17403 89
imp 17385 17404
imp 17405 89
imp 17383 17406
all 17407
imp 1559 7604
all 17409
all 17410
spec 295 750 2753
spec 17411 1358 17412
spec 17408 17 17413
spec 17377 17348 17414
* 750 6
+ 17416 1
= 17417 1456
imp 17418 89
all 17419
imp 17420 89
= 17343 17416
imp 17422 89
all 17423
imp 17424 89
* 757 17
+ 17426 112
s 17427
+ 17428 1
* 757 168
= 17429 17430
imp 17431 89
all 17432
imp 17433 89
+ 17430 1
= 17435 5
imp 17436 89
all 17437
imp 17438 89
= 17429 5
imp 17440 89
all 17441
imp 17442 89
imp 17439 17443
imp 17434 17444
+ 12618 127
s 17446
+ 17447 1
= 17448 17
imp 17449 89
all 17450
imp 17451 89
= 17448 5
imp 17453 89
all 17454
imp 17455 89
imp 108 17456
imp 17452 17457
all 17458
* 359 193
s 17348
spec 125 17461 2753
spec 17459 17460 17462
spec 17445 1358 17463
+ 17017 168
+ 17465 1
= 17466 17416
imp 17467 89
all 17468
imp 17469 89
= 17343 17465
imp 17471 89
all 17472
imp 17473 89
+ 17426 231
= 17429 17475
imp 17476 89
all 17477
imp 17478 89
+ 17475 1
= 17480 5
imp 17481 89
all 17482
imp 17483 89
imp 17484 17443
imp 17479 17485
+ 12423 6
spec 17459 17487 17462
spec 17486 17460 17488
= 17461 17487
= 17342 1
imp 17491 17443
spec 110 17461 2753
spec 17492 17487 17493
+ 11979 5
+ 51 17495
= 1 17465
= 17465 1
+ 11979 9993
+ 1088 219
+ 51 11962
= 17500 17501
+ 11967 8
+ 5 11972
= 17503 17504
all 17505
spec 34 11979 2753
spec 17506 51 17507
spec 17502 5 17508
+ 11979 6
+ 1088 168
= 17511 11962
refl 17510
law 17513
subst 17512 6 9993 11668 17514
+ 1 168
= 17465 17516
* 750 1
* 1 750
= 17518 17519
spec 66 359 2753
spec 17520 1 17521
refl 17487
law 17523
subst 17517 12423 11979 17522 17524
subst 17498 17510 17499 17515 17525
subst 17498 17499 17496 17509 17526
subst 17497 17487 17496 17527 17524
+ 17495 51
+ 1088 17
+ 17530 51
= 17531 1
+ 11979 11645
+ 1088 11649
= 17534 11962
refl 17533
law 17536
subst 17535 11645 9993 11648 17537
+ 17530 1
+ 1088 25
= 17539 17540
+ 11967 5
+ 17542 1
= 17543 17503
all 17544
spec 23 11979 2753
spec 17545 5 17546
spec 17541 51 17547
subst 17532 17533 17499 17538 17548
subst 17532 17499 17496 17509 17549
s 17495
= 1 17531
+ 17495 0
s 17553
+ 17530 0
s 17555
= 17556 193
add0 17495
law 17558
refl 17554
law 17560
subst 17557 17553 17495 17559 17561
addS 17495 0
law 17563
subst 17532 17554 17551 17562 17564
refl 17529
law 17566
subst 17552 17529 17551 17565 17567
= 17342 193
= 17341 42
refl 17348
law 17571
subst 17570 12423 11979 17522 17572
refl 17461
law 17574
subst 17569 17348 17495 17573 17575
subst 17491 17551 17529 17568 17576
subst 17491 17529 17496 17550 17577
subst 17491 17496 17487 17528 17578
mp 17490 17494 17579
mp 17474 17489 17580
+ 17017 750
+ 17582 1
= 17583 17416
imp 17584 89
all 17585
imp 17586 89
= 17466 17582
imp 17588 89
all 17589
imp 17590 89
+ 17426 757
= 17480 17592
imp 17593 89
all 17594
imp 17595 89
+ 17592 1
= 17597 5
imp 17598 89
all 17599
imp 17600 89
imp 17601 17484
imp 17596 17602
+ 12618 357
+ 17604 1
= 17605 17
imp 17606 89
all 17607
imp 17608 89
= 17605 5
imp 17610 89
all 17611
imp 17612 89
imp 108 17613
imp 17609 17614
all 17615
+ 12423 359
spec 125 17487 2753
spec 17616 17617 17618
spec 17603 17460 17619
= 17018 17017
imp 17621 89
all 17622
imp 17623 89
+ 17426 1
= 17625 17426
imp 17626 89
all 17627
imp 17628 89
+ 17426 5
= 17480 17630
imp 17631 89
all 17632
imp 17633 89
imp 7429 17634
imp 17629 17635
+ 12618 1
= 17637 12618
imp 17638 89
all 17639
imp 17640 89
+ 12618 17
+ 17642 1
+ 12618 5
= 17643 17644
imp 17645 89
all 17646
imp 17647 89
imp 108 17648
imp 17641 17649
all 17650
* 935 127
+ 17652 1
= 17653 112
imp 17654 89
all 17655
imp 17656 89
+ 17652 17
+ 17658 1
= 17659 135
imp 17660 89
all 17661
imp 17662 89
imp 108 17663
imp 17657 17664
all 17665
all 17666
spec 144 12423 2753
spec 17667 12423 17668
spec 17651 6 17669
spec 17636 359 17670
spec 92 12423 2753
mp 17624 17671 17672
mp 895 17673 2753
mp 17591 17620 17674
= 17617 17460
= 17582 1
imp 17677 17601
spec 110 17617 2753
spec 17678 17460 17679
+ 11979 359
= 1 17416
= 17416 1
* 359 219
* 750 9993
= 17685 1
+ 359 11979
+ 1 750
= 2542 17688
spec 15 359 2753
spec 17689 11979 17690
+ 10438 12423
* 750 51
+ 17693 17017
= 17694 1
+ 359 12423
+ 750 17017
= 17697 2542
refl 17696
law 17699
subst 17698 12423 11979 17522 17700
+ 1 17017
= 17694 17702
spec 53 359 2753
refl 17692
law 17705
subst 17703 10438 359 17704 17706
subst 17695 17696 17687 17701 17707
* 750 219
+ 17693 17518
= 17709 17710
* 757 8
+ 2667 6745
= 17712 17713
all 17714
spec 74 359 2753
spec 17715 51 17716
spec 17711 1 17717
subst 17686 17692 17687 17708 17718
subst 17686 17687 17681 17691 17719
= 17416 17518
refl 17460
law 17722
subst 17721 193 219 14081 17723
subst 17683 17684 17681 17720 17724
subst 17682 17460 17681 17725 17723
= 17582 17688
refl 17617
law 17728
subst 17727 12423 11979 17522 17729
subst 17677 17681 17460 17726 17730
mp 17676 17680 17731
mp 17587 17675 17732
mp 17470 17581 17733
mp 17425 17464 17734
= 2542 750
imp 17736 89
all 17737
imp 17738 89
= 2537 757
imp 17740 89
all 17741
imp 17742 89
= 17435 2667
imp 17744 89
all 17745
imp 17746 89
imp 186 17747
imp 17743 17748
= 3044 902
imp 17750 89
all 17751
imp 17752 89
= 9069 2807
imp 17754 89
all 17755
imp 17756 89
imp 108 17757
imp 17753 17758
all 17759
= 3120 112
imp 17761 89
all 17762
imp 17763 89
= 17061 148
imp 17765 89
all 17766
imp 17767 89
imp 108 17768
imp 17764 17769
all 17770
all 17771
spec 157 359 2753
spec 17772 359 17773
spec 17760 193 17774
spec 17749 127 17775
spec 92 359 2753
mp 17739 17776 17777
mp 394 17778 2753
mp 17421 17735 17779
mp 17347 2753 17780
+ 17328 17341
= 17782 1
* 359 147
+ 17784 5
+ 1289 5
* 750 17786
+ 17787 17
= 17788 1
+ 17518 17
= 17788 17790
refl 17785
law 17792
subst 17791 147 112 2753 17793
subst 17789 17786 750 2753 17794
* 127 359
* 17 17796
+ 5 17797
+ 11979 17798
= 1 17788
+ 11979 17797
+ 17801 5
* 359 750
* 112 17803
+ 1088 17804
+ 17805 17
= 17806 1
+ 17797 5
+ 11979 17808
+ 17804 17
+ 1088 17810
= 17811 11962
+ 17804 1
+ 1 17804
= 17813 17814
spec 15 17797 2753
spec 17815 5 17816
refl 17809
law 17818
subst 17812 17808 17798 17817 17819
+ 17805 1
+ 1088 17813
= 17821 17822
spec 17545 17797 17546
spec 17823 5 17824
subst 17807 17809 17799 17820 17825
= 17788 42
= 17787 1
* 17 127
+ 1 17829
* 359 17830
+ 5 1009
* 750 17832
= 17833 1
* 359 17829
+ 12423 17835
* 750 1009
+ 17017 17837
= 17838 1
+ 11979 17835
+ 1088 17837
= 17841 11962
= 17837 1
* 17 1358
* 112 1456
= 17845 313
spec 17520 127 17521
refl 17844
law 17848
subst 17846 1358 17796 17847 17849
* 13547 127
* 13576 1
* 112 17518
= 17852 17853
* 395 1
* 127 59
= 17855 17856
all 17857
spec 86 17 2753
spec 17858 359 17859
spec 17854 127 17860
* 9724 127
* 12439 359
= 17863 11979
spec 17520 17 17521
refl 17862
law 17866
subst 17864 9724 13547 17865 17867
= 1 17863
* 12439 1
* 750 313
= 17870 17871
* 2667 1
* 757 59
= 17873 17874
all 17875
spec 86 359 2753
spec 17876 17 17877
spec 17872 127 17878
subst 17869 17862 17835 17879 17867
subst 17843 17862 17851 17868 17880
subst 17843 17851 17844 17861 17881
subst 17843 17844 17797 17850 17882
refl 17840
law 17884
subst 17842 17835 17797 17883 17885
+ 1 17837
= 17838 17887
refl 17836
law 17889
subst 17888 12423 11979 17522 17890
subst 17839 17840 17801 17886 17891
* 750 8
+ 17017 17518
= 17893 17894
spec 17715 1 17716
spec 17895 17829 17896
subst 17834 17836 17801 17892 17897
= 17787 17518
= 17786 1
+ 17829 1
+ 1009 1
+ 1 1009
= 17902 17903
spec 15 17829 2753
spec 17904 1 17905
= 17786 13
= 12423 11979
spec 66 127 2753
spec 17908 17 17909
refl 147
law 17911
subst 17907 146 17829 17910 17912
subst 17900 17901 17830 17906 17913
refl 17784
law 17915
subst 17899 147 17830 17914 17916
subst 17828 17831 17801 17898 17917
subst 17827 17784 17801 17918 17793
subst 17789 17802 17799 17826 17919
subst 17800 17785 17799 17920 17793
+ 17797 17495
+ 17804 17530
= 17923 1
+ 17804 11962
= 17925 17822
* 750 757
* 127 17927
+ 17928 8
+ 17928 1
+ 5 17930
= 17929 17931
all 17932
spec 34 17797 2753
spec 17933 11979 17934
spec 17926 5 17935
subst 17924 17809 17799 17820 17936
+ 17797 17348
+ 17804 17341
= 17939 17813
refl 17938
law 17941
subst 17940 17348 17495 17573 17942
+ 1 17341
= 17782 17944
= 17328 1
* 17796 17
* 17803 112
= 17948 1
* 127 13547
* 359 13576
= 17951 1
* 17829 359
* 1009 1
* 112 12423
= 17954 17955
spec 17858 127 17859
spec 17956 359 17957
* 146 359
* 1289 750
= 17960 17519
refl 17959
law 17962
subst 17961 146 17829 17910 17963
= 1 17960
* 1289 1
* 359 313
= 17966 17967
* 17017 1
* 750 59
= 17969 17970
all 17971
spec 86 127 2753
spec 17972 17 17973
spec 17968 359 17974
subst 17965 17959 17950 17975 17963
subst 17952 17959 17953 17964 17976
subst 17952 17953 17797 17958 17977
* 127 9724
* 359 12439
= 17980 12423
refl 17979
law 17982
subst 17981 9724 13547 17865 17983
* 17803 1
* 359 17518
= 17985 17986
spec 17972 359 17973
spec 17987 17 17988
subst 17949 17979 17950 17984 17989
subst 17949 17950 17797 17978 17990
= 17328 1209
refl 17288
law 17993
subst 17992 1358 17796 17847 17994
subst 17946 17947 17797 17991 17995
refl 17349
law 17997
subst 17945 17288 17797 17996 17998
subst 17783 17938 17922 17943 17999
subst 17783 17922 17799 17937 18000
subst 17783 17799 17785 17921 18001
subst 17783 17785 750 17795 18002
mp 17350 17781 18003
intro 18004
mp 17353 17415 18005
intro 18006
mp 17301 2753 2753
intro 18008
intro 18009
mp 17303 2753 18010
intro 18011
dne 18012
mp 17301 18007 18013
intro 18014
mp 394 2753 2753
intro 18016
intro 18017
mp 17303 2753 18018
intro 18019
dne 18020
mp 394 18015 18021
intro 18022
mp 17304 18023 2753
mp 17340 2753 18024
intro 18025
gen 18026
mp 17306 17317 18027
intro 18028
dne 18029
intro 18030
mp 1330 2753 2753
intro 18032
intro 18033
mp 1332 2753 18034
intro 18035
dne 18036
mp 1330 18031 18037
intro 18038
mp 1332 2753 18018
intro 18040
dne 18041
mp 394 18039 18042
intro 18043
mp 1333 18044 2753
mp 17300 2753 18045
intro 18046
gen 18047
mp 1335 17277 18048
intro 18049
dne 18050
intro 18051
intro 18052
intro 18053
intro 18054
gen 18055
gen 18056
gen 18057
gen 18058
gen 18059
mp 1384 17270 18060
intro 18061
+ 902 1001
= 169 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 1266
all 18068
all 18069
+ 750 357
s 18071
* 18072 5
s 18073
= 1291 18074
imp 18075 89
all 18076
imp 18077 89
* 1 18074
+ 18079 1289
= 17 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 18078 18085
imp 18086 89
imp 18087 89
imp 18070 18088
imp 18089 89
imp 18090 89
imp 466 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 17221 18099
all 18100
imp 1322 18101
all 18102
+ 757 0
= 169 18104
imp 18105 89
all 18106
imp 18107 89
imp 18108 1178
all 18109
all 18110
s 385
+ 18112 1
s 8643
* 18114 5
s 18115
= 18113 18116
imp 18117 89
all 18118
imp 18119 89
* 1 18116
+ 18121 385
= 17 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18120 18127
imp 18128 89
imp 18129 89
imp 18111 18130
imp 18131 89
imp 18132 89
imp 466 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 13138 18141
all 18142
ind 1322
+ 902 0
= 169 18145
imp 18146 89
all 18147
imp 18148 89
imp 18149 1266
all 18150
all 18151
+ 750 0
s 18153
* 18154 5
s 18155
= 380 18156
imp 18157 89
all 18158
imp 18159 89
* 1 18156
+ 18161 112
= 17 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 18160 18167
imp 18168 89
imp 18169 89
imp 18152 18170
imp 18171 89
imp 18172 89
imp 466 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
= 1 69
= 70 17
imp 10886 1131
spec 1133 112 2753
spec 18184 1 18185
mp 13138 18186 2753
subst 1748 1 51 18187 7034
spec 53 5 2753
subst 18183 51 1 18188 18189
refl 59
law 18191
subst 18182 59 5 18190 18192
imp 749 1266
all 18194
all 18195
= 1589 10908
imp 18197 89
all 18198
imp 18199 89
+ 10913 359
= 17 18201
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 18200 18206
imp 18207 89
imp 18208 89
imp 18196 18209
imp 18210 89
imp 18211 89
imp 466 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
= 1 7725
add0 17
law 18222
refl 11654
law 18224
subst 18221 11654 17 18223 18225
subst 18220 17 11654 18226 2753
subst 18181 5 59 18193 18227
intro 18228
gen 18229
mp 18143 18144 18230
imp 13450 2265
all 18232
all 18233
imp 18234 13469
imp 18235 89
imp 18236 89
imp 466 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
= 5 17519
imp 18246 89
imp 12053 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18245 18252
imp 1005 10563
all 18254
all 18255
imp 18256 1147
imp 18257 89
imp 18258 89
imp 466 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
* 1 757
= 5 18268
imp 18269 89
imp 12358 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18267 18275
all 18276
spec 1219 127 2753
spec 18277 5 18278
spec 18253 1 18279
mp 17221 18280 2753
+ 935 3524
= 169 18282
imp 18283 89
all 18284
imp 18285 89
imp 18286 2265
all 18287
all 18288
s 16978
+ 18290 1
+ 757 360
s 18292
* 18293 5
s 18294
= 18291 18295
imp 18296 89
all 18297
imp 18298 89
* 1 18295
+ 18300 16978
= 17 18301
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 18299 18306
imp 18307 89
imp 18308 89
imp 18289 18309
imp 18310 89
imp 18311 89
imp 466 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
+ 1416 1414
= 169 18321
imp 18322 89
all 18323
imp 18324 89
imp 18325 10563
all 18326
all 18327
s 18063
* 18329 5
s 18330
= 380 18331
imp 18332 89
all 18333
imp 18334 89
* 1 18331
+ 18336 112
= 17 18337
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 18335 18342
imp 18343 89
imp 18344 89
imp 18328 18345
imp 18346 89
imp 18347 89
imp 466 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
* 313 359
* 395 750
= 18358 1
* 112 11979
* 127 1088
= 18361 9569
subst 331 5 11979 2753 6777
refl 18360
law 18364
subst 18362 11979 5 18363 18365
* 1 1009
= 1 18361
= 18361 1
* 1209 359
* 1969 1
* 5 9569
= 18371 18372
spec 86 1 2753
spec 85 112 18374
spec 18373 359 18375
= 18358 17519
= 9569 17199
spec 66 112 2753
spec 18378 1 18379
refl 18357
law 18381
subst 18377 313 1209 18380 18382
= 1 18358
* 10349 1
* 359 59
= 18385 18386
all 18387
spec 86 112 2753
spec 18388 1 18389
spec 17857 359 18390
subst 18384 18357 18360 18391 18382
subst 18369 18357 18370 18383 18392
subst 18369 18370 18367 18376 18393
subst 18368 18360 18367 18394 18365
subst 18359 18370 18367 18376 18383
subst 18359 18367 18360 18395 18396
subst 18359 18360 148 18366 18397
imp 749 10563
all 18399
all 18400
* 4775 935
s 18402
+ 18403 1
= 18404 10908
imp 18405 89
all 18406
imp 18407 89
+ 10913 18402
= 17 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18408 18414
imp 18415 89
imp 18416 89
imp 18401 18417
imp 18418 89
imp 18419 89
imp 466 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
+ 127 168
= 11721 1
+ 17 127
+ 51 18431
+ 359 231
= 1 18433
= 18433 1
+ 127 11619
+ 359 7714
= 18437 1
+ 51 133
+ 51 11720
= 18440 219
+ 1 359
= 2244 18442
spec 15 127 2753
spec 18443 17 18444
refl 18439
law 18446
subst 18441 133 18431 18445 18447
+ 359 219
+ 51 2244
= 18449 18450
+ 750 8
+ 5 2542
= 18452 18453
all 18454
spec 34 127 2753
spec 18455 51 18456
spec 18451 17 18457
subst 18438 18439 18432 18448 18458
= 18433 2244
= 231 1
spec 11624 51 11625
= 1 7717
= 7717 1
= 7726 193
refl 11655
law 18466
subst 18465 11654 17 18223 18467
addS 17 0
law 18469
subst 18464 11655 168 18468 18470
refl 11649
law 18472
subst 18463 11649 168 18471 18473
subst 18461 11649 11619 18462 18474
refl 18429
law 18476
subst 18460 168 11619 18475 18477
subst 18435 18436 18432 18459 18478
subst 18434 18429 18432 18479 18477
+ 18431 51
+ 112 359
+ 18482 51
= 18483 1
+ 51 127
+ 17 18485
+ 112 219
+ 51 113
= 18487 18488
+ 127 8
+ 5 128
= 18490 18491
all 18492
spec 34 17 2753
spec 18493 51 18494
spec 18489 127 18495
+ 17 7722
+ 359 51
+ 112 18498
= 18499 113
spec 18443 51 18444
refl 18497
law 18502
subst 18500 7722 18485 18501 18503
+ 18482 1
+ 112 2244
= 18505 18506
+ 11585 1
= 18508 18490
all 18509
spec 23 17 2753
spec 18510 127 18511
spec 18507 51 18512
subst 18484 18497 18486 18504 18513
subst 18484 18486 18432 18496 18514
s 18431
= 1 18483
+ 18431 0
s 18518
+ 18482 0
s 18520
= 18521 193
add0 18431
law 18523
refl 18519
law 18525
subst 18522 18518 18431 18524 18526
addS 18431 0
law 18528
subst 18484 18519 18516 18527 18529
refl 18481
law 18531
subst 18517 18481 18516 18530 18532
= 11721 193
refl 2351
law 18535
subst 18534 133 18431 18445 18536
subst 18430 18516 18481 18533 18537
subst 18430 18481 18432 18515 18538
subst 18430 18432 18429 18480 18539
+ 935 757
= 169 18541
imp 18542 89
all 18543
imp 18544 89
imp 18545 2265
all 18546
all 18547
+ 757 359
s 18549
* 18550 5
s 18551
= 12441 18552
imp 18553 89
all 18554
imp 18555 89
* 1 18552
+ 18557 12439
= 17 18558
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 18556 18563
imp 18564 89
imp 18565 89
imp 18548 18566
imp 18567 89
imp 18568 89
imp 466 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
+ 1416 902
= 169 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 10563
all 18583
all 18584
s 1281
* 18586 5
s 18587
= 380 18588
imp 18589 89
all 18590
imp 18591 89
* 1 18588
+ 18593 112
= 17 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18592 18599
imp 18600 89
imp 18601 89
imp 18585 18602
imp 18603 89
imp 18604 89
imp 466 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
s 18578
= 169 18614
imp 18615 89
all 18616
imp 18617 89
imp 18618 10563
all 18619
all 18620
s 18586
* 18622 5
s 18623
= 12157 18624
imp 18625 89
all 18626
imp 18627 89
* 1 18624
+ 18629 12155
= 17 18630
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 18628 18635
imp 18636 89
imp 18637 89
imp 18621 18638
imp 18639 89
imp 18640 89
imp 466 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18613 18649
spec 12214 133 12215
spec 18650 313 18651
= 12579 18588
imp 18653 89
all 18654
imp 18655 89
+ 18593 12577
= 17 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
imp 18656 18662
imp 18663 89
imp 18664 89
imp 18585 18665
imp 18666 89
imp 18667 89
imp 466 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 12053 18676
spec 18677 1 2753
mp 10616 18678 2753
mp 18577 18652 18679
subst 18428 2351 18429 18540 18680
subst 18356 18357 148 18398 18681
intro 18682
mp 17222 2753 2753
intro 18684
intro 18685
mp 17224 2753 18686
intro 18687
dne 18688
mp 17222 18683 18689
intro 18690
mp 10616 2753 2753
intro 18692
intro 18693
mp 17224 2753 18694
intro 18695
dne 18696
mp 10616 18691 18697
intro 18698
mp 17225 18699 2753
mp 18320 2753 18700
intro 18701
gen 18702
mp 17227 18281 18703
intro 18704
dne 18705
intro 18706
gen 18707
intro 18708
gen 18709
mp 18103 18231 18710
intro 18711
gen 18712
gen 18713
gen 18714
mp 1327 18062 18715
intro 18716
= 358 13455
imp 18718 89
all 18719
imp 18720 89
+ 13460 127
= 17 18722
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 18721 18727
imp 18728 89
imp 18729 89
imp 17187 18730
imp 18731 89
imp 18732 89
imp 466 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 17198 104
imp 18741 18742
all 18743
all 18744
imp 1248 18745
all 18746
= 358 453
imp 18748 89
all 18749
imp 18750 89
+ 458 127
= 17 18752
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 18751 18757
imp 18758 89
imp 18759 89
imp 1909 18760
imp 18761 89
imp 18762 89
imp 466 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 1920 104
imp 18771 18772
all 18773
all 18774
ind 1248
imp 13138 1131
spec 1133 17 2753
spec 18777 1 18778
mp 1920 18779 2753
subst 1748 1 51 18780 7034
spec 18777 5 18778
mp 18771 18782 2753
subst 402 51 1 18781 18783
intro 18784
intro 18785
gen 18786
gen 18787
mp 18775 18776 18788
= 17 17199
imp 18790 89
imp 13923 18791
imp 18792 89
imp 18793 89
all 18794
imp 10014 1266
all 18796
all 18797
imp 18798 13509
imp 18799 89
imp 18800 89
imp 466 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 12264 8844
imp 18810 89
imp 18811 89
imp 466 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
imp 18820 17223
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18809 18825
imp 13678 1147
imp 18827 89
imp 18828 89
imp 466 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 13619 18247
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18837 18842
all 18843
spec 1219 112 2753
spec 18844 17 18845
spec 18826 5 18846
mp 18741 18847 2753
= 17 11979
imp 18849 89
imp 18820 18850
imp 18851 89
imp 18852 89
all 18853
= 358 10023
imp 18855 89
all 18856
imp 18857 89
+ 10028 127
= 17 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
imp 18858 18864
imp 18865 89
imp 18866 89
imp 18798 18867
imp 18868 89
imp 18869 89
imp 466 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 10098 2265
all 18879
all 18880
imp 18881 10118
imp 18882 89
imp 18883 89
imp 466 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 12298 10066
imp 18893 89
imp 18894 89
imp 466 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 18247
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18892 18908
spec 18277 112 18278
spec 18909 5 18910
mp 18878 18911 2753
* 17 750
= 18913 1
mp 18849 2753 2753
intro 18915
intro 18916
mp 18851 2753 18917
intro 18918
dne 18919
subst 311 17 11979 18920 6748
= 18913 17519
imp 12264 11104
imp 18923 89
imp 18924 89
imp 466 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
= 1589 9698
imp 18934 89
all 18935
imp 18936 89
+ 9703 359
= 17 18938
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
imp 18937 18943
imp 18944 89
imp 18945 89
imp 12298 18946
imp 18947 89
imp 18948 89
imp 466 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18903 402
imp 18957 18958
imp 12686 104
imp 12344 18960
all 18961
spec 18962 5 2753
spec 18959 1 18963
= 112 486
imp 18965 89
imp 18933 18966
mp 18933 2753 2753
intro 18968
intro 18969
mp 18967 2753 18970
intro 18971
dne 18972
mp 18933 18964 18973
mp 18820 2753 2753
intro 18975
intro 18976
mp 18851 2753 18977
intro 18978
dne 18979
mp 18820 18974 18980
refl 486
law 18982
subst 18922 5 1 18981 18983
subst 18914 11979 17 18921 18984
mp 18965 2753 2753
intro 18986
intro 18987
mp 18967 2753 18988
intro 18989
dne 18990
subst 7637 486 17 18985 18991
mp 7475 2753 18992
intro 18993
gen 18994
mp 18854 18912 18995
intro 18996
dne 18997
mp 37 2753 18998
intro 18999
gen 19000
mp 18795 18848 19001
intro 19002
dne 19003
intro 19004
intro 19005
gen 19006
gen 19007
intro 19008
gen 19009
mp 18747 18789 19010
gen 19011
mp 1250 18717 19012
intro 19013
imp 18795 89
= 112 11979
imp 19016 89
imp 18820 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
* 360 17
s 19023
= 7 19024
imp 19025 89
all 19026
imp 19027 89
* 1 19024
+ 19029 5
= 112 19030
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
imp 19028 19035
imp 19036 89
imp 19037 89
all 19038
= 359 478
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
imp 476 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
all 19049
spec 589 5 2753
spec 19050 1 19051
spec 587 112 19052
= 127 17519
imp 19054 89
imp 18903 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
spec 19058 1 2753
= 127 459
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 457 19066
imp 19067 89
= 750 478
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
imp 476 19073
imp 19074 89
= 750 1258
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 1257 19080
imp 19081 89
imp 19075 19082
imp 1585 19083
all 19084
all 19085
= 169 1591
imp 19087 89
all 19088
imp 19089 89
+ 1596 17
= 127 19091
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
imp 19090 19096
imp 19097 89
imp 19098 89
imp 19086 19099
imp 19100 89
imp 19101 89
imp 19068 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
spec 18818 17 2753
= 451 7792
imp 19109 89
all 19110
imp 19111 89
* 1 7792
+ 19113 51
= 112 19114
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 19112 19119
imp 19120 89
* 489 127
s 19122
= 1165 19123
imp 19124 89
all 19125
imp 19126 89
* 1 19123
+ 19128 1163
= 359 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19127 19134
imp 19135 89
imp 959 19136
imp 1162 19137
all 19138
all 19139
imp 19140 19038
imp 19141 89
imp 19142 89
imp 19121 19143
imp 19144 89
spec 19105 5 2753
mp 19121 2753 2753
= 380 1414
imp 19148 89
all 19149
imp 19150 89
= 7 630
imp 19152 89
all 19153
imp 19154 89
* 1 630
+ 19156 5
= 750 19157
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
imp 19155 19162
imp 19163 89
* 2096 359
s 19165
= 1253 19166
imp 19167 89
all 19168
imp 19169 89
* 1 19166
+ 19171 1251
= 750 19172
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
imp 19170 19177
imp 19178 89
imp 19164 19179
imp 19151 19180
* 489 750
s 19182
= 2252 19183
imp 19184 89
all 19185
imp 19186 89
* 1 19183
+ 19188 2250
= 757 19189
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 19187 19194
imp 19195 89
imp 766 19196
imp 10098 19197
all 19198
spec 19199 5 2753
spec 19181 1 19200
= 2537 3524
imp 19202 89
all 19203
imp 19204 89
= 380 902
imp 19206 89
all 19207
imp 19208 89
imp 7267 7429
imp 19209 19210
= 358 17
imp 19212 89
all 19213
imp 19214 89
imp 108 2325
imp 19215 19216
all 19217
spec 125 6 2753
spec 19218 750 19219
spec 19211 1001 19220
mp 1162 19221 2753
spec 102 750 2753
mp 19205 19222 19223
mp 13450 19201 19224
mp 959 19225 2753
intro 19226
intro 19227
gen 19228
gen 19229
mp 19140 2753 19230
mp 19037 19231 2753
intro 19232
mp 19142 19147 19233
intro 19234
mp 19145 19146 19235
intro 19236
mp 19107 19108 19237
intro 19238
mp 18820 2753 19239
* 13414 17
s 19241
= 1090 19242
imp 19243 89
all 19244
imp 19245 89
* 1 19242
+ 19247 1088
= 112 19248
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
imp 19246 19253
imp 19254 89
= 358 19242
imp 19256 89
all 19257
imp 19258 89
+ 19247 127
= 112 19260
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 19259 19265
imp 19266 89
* 10021 112
s 19268
= 1589 19269
imp 19270 89
all 19271
imp 19272 89
* 1 19269
+ 19274 359
= 127 19275
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
imp 19273 19280
imp 19281 89
= 7 19269
imp 19283 89
all 19284
imp 19285 89
+ 19274 5
= 127 19287
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19286 19292
imp 19293 89
imp 19294 7637
imp 19282 19295
* 10102 127
s 19297
= 169 19298
imp 19299 89
all 19300
imp 19301 89
* 1 19298
+ 19303 17
= 359 19304
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
imp 19302 19309
imp 19310 89
= 7 19298
imp 19312 89
all 19313
imp 19314 89
+ 19303 5
= 359 19316
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
imp 19315 19321
imp 19322 89
imp 19323 104
imp 19311 19324
all 19325
= 169 630
imp 19327 89
all 19328
imp 19329 89
+ 19156 17
= 750 19331
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
imp 19330 19336
imp 19337 89
imp 19164 104
imp 19338 19339
all 19340
all 19341
= 757 704
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
imp 702 19347
imp 19348 89
= 757 830
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 829 19354
imp 19355 89
imp 19356 104
imp 19349 19357
all 19358
all 19359
all 19360
spec 843 17 2753
spec 19361 5 19362
spec 19342 357 19363
spec 19326 112 19364
spec 19296 11979 19365
mp 19267 19366 2753
= 1477 1001
imp 19368 89
all 19369
imp 19370 89
* 1001 112
s 19372
= 7 19373
imp 19374 89
all 19375
imp 19376 89
* 1 19373
+ 19378 5
= 127 19379
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 19377 19384
imp 19385 89
= 972 19269
imp 19387 89
all 19388
imp 19389 89
+ 19274 970
= 127 19391
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
imp 19390 19396
imp 19397 89
imp 19386 19398
imp 19371 19399
imp 13450 19137
all 19401
spec 19402 127 2753
spec 19400 1 19403
spec 92 357 2753
mp 10094 19404 19405
mp 19037 19406 2753
mp 19255 19367 19407
mp 19016 19240 19408
intro 19409
mp 19019 19061 19410
intro 19411
mp 19060 2753 19412
intro 19413
gen 19414
mp 19039 19053 19415
intro 19416
dne 19417
intro 19418
mp 1146 2753 2753
intro 19420
intro 19421
mp 1148 2753 19422
intro 19423
dne 19424
mp 1146 19419 19425
intro 19426
mp 1008 2753 2753
intro 19428
intro 19429
mp 1148 2753 19430
intro 19431
dne 19432
mp 1008 19427 19433
intro 19434
mp 1149 2753 2753
intro 19436
intro 19437
mp 1151 2753 19438
intro 19439
dne 19440
mp 1149 19435 19441
intro 19442
mp 466 2753 2753
intro 19444
intro 19445
mp 1151 2753 19446
intro 19447
dne 19448
mp 466 19443 19449
intro 19450
mp 1152 19451 2753
mp 19022 2753 19452
intro 19453
gen 19454
mp 1154 2753 19455
intro 19456
dne 19457
mp 19015 2753 19458
intro 19459
gen 19460
mp 1157 2753 19461
intro 19462
dne 19463
intro 19464
gen 19465
gen 19466
gen 19467
mp 1220 19014 19468
intro 19469
= 358 7792
imp 19471 89
all 19472
imp 19473 89
+ 19113 127
= 112 19475
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19474 19480
imp 19481 89
= 7 7792
imp 19483 89
all 19484
imp 19485 89
+ 19113 5
= 112 19487
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 19486 19492
imp 19493 89
imp 19494 1766
imp 19482 19495
= 169 7706
imp 19497 89
all 19498
imp 19499 89
* 1 7706
+ 19501 17
= 127 19502
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
imp 19500 19507
imp 19508 89
= 7 7706
imp 19510 89
all 19511
imp 19512 89
+ 19501 5
= 127 19514
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 19513 19519
imp 19520 89
imp 19521 104
imp 19509 19522
all 19523
= 750 704
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
imp 702 19529
imp 19530 89
= 750 830
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 829 19536
imp 19537 89
imp 19538 104
imp 19531 19539
all 19540
all 19541
all 19542
spec 843 5 2753
spec 19543 1 19544
spec 841 0 19545
spec 19524 17 19546
spec 19496 51 19547
mp 1118 19548 2753
mp 466 19549 2753
intro 19550
mp 1118 2753 2753
intro 19552
intro 19553
mp 1120 2753 19554
intro 19555
dne 19556
mp 1118 19551 19557
intro 19558
mp 1106 2753 2753
intro 19560
intro 19561
mp 1120 2753 19562
intro 19563
dne 19564
mp 1106 19559 19565
intro 19566
mp 1121 2753 2753
intro 19568
intro 19569
mp 1123 2753 19570
intro 19571
dne 19572
mp 1121 19567 19573
intro 19574
mp 1123 2753 19446
intro 19576
dne 19577
mp 466 19575 19578
intro 19579
mp 1124 19580 2753
mp 2573 2753 19581
intro 19582
gen 19583
mp 1126 2753 19584
intro 19585
dne 19586
mp 2590 2753 19587
intro 19588
gen 19589
mp 1129 2753 19590
intro 19591
dne 19592
intro 19593
gen 19594
gen 19595
mp 1134 19470 19596
intro 19597
imp 268 89
mp 288 2753 2753
intro 19600
intro 19601
mp 290 2753 19602
intro 19603
dne 19604
= 0 17
imp 19606 89
= 2 112
imp 19608 89
all 19609
imp 19610 89
spec 7119 17 7120
spec 97 17 2753
mp 19611 19612 19613
subst 191 0 17 2753 3840
mp 268 2753 19615
intro 19616
mp 19607 19614 19617
mp 274 19605 19618
mp 610 17276 7829
imp 7475 187
+ 385 5
= 19622 359
imp 19623 89
imp 749 19624
imp 19625 89
= 380 750
imp 19627 89
all 19628
imp 19629 89
+ 1358 17
= 19631 750
imp 19632 89
imp 19630 19633
imp 19634 89
= 11298 750
imp 19636 89
imp 9016 19637
imp 19638 89
imp 7508 403
imp 19640 89
imp 19639 19641
imp 19635 19642
= 358 757
imp 19644 89
all 19645
imp 19646 89
+ 1456 112
= 19648 757
imp 19649 89
imp 19647 19650
imp 19651 89
= 17018 757
imp 19653 89
imp 1455 19654
imp 19655 89
= 359 5
imp 1766 89
imp 19657 19658
imp 19659 89
imp 19656 19660
imp 19652 19661
all 19662
+ 4747 17
= 19664 902
imp 19665 89
imp 19209 19666
imp 19667 89
= 2765 902
imp 19669 89
imp 2764 19670
imp 19671 89
imp 14459 403
imp 19673 89
imp 19672 19674
imp 19668 19675
all 19676
all 19677
= 380 935
imp 19679 89
all 19680
imp 19681 89
= 17642 935
imp 19683 89
imp 19682 19684
imp 19685 89
= 2808 935
imp 19687 89
imp 2806 19688
imp 19689 89
imp 19690 405
imp 19686 19691
all 19692
all 19693
all 19694
= 386 1416
imp 19696 89
imp 384 19697
imp 19698 89
= 396 1416
imp 19700 89
imp 394 19701
imp 19702 89
imp 19703 405
imp 19699 19704
all 19705
all 19706
all 19707
all 19708
spec 412 359 2753
spec 19709 127 19710
spec 19695 112 19711
spec 19678 5 19712
spec 19663 17 19713
spec 19643 1 19714
mp 19626 19715 2753
mp 1333 19716 2753
mp 7475 2753 2753
intro 19718
intro 19719
mp 19621 19717 19720
intro 19721
dne 19722
intro 19723
mp 1330 19724 18037
intro 19725
mp 394 19726 18042
intro 19727
mp 1333 19728 2753
mp 7475 2753 19729
intro 19730
gen 19731
mp 1335 19620 19732
intro 19733
dne 19734
intro 19735
mp 281 2753 2753
intro 19737
intro 19738
mp 283 2753 19739
intro 19740
dne 19741
mp 281 19736 19742
intro 19743
mp 278 2753 2753
intro 19745
intro 19746
mp 283 2753 19747
intro 19748
dne 19749
mp 278 19744 19750
intro 19751
mp 284 19752 2753
mp 37 2753 19753
intro 19754
gen 19755
mp 286 19619 19756
intro 19757
dne 19758
mp 104 2753 19759
intro 19760
mp 1069 2753 2753
intro 19762
intro 19763
mp 1080 2753 19764
intro 19765
dne 19766
mp 268 19767 2753
subst 1748 1 0 19768 7034
mp 270 2753 2753
intro 19770
intro 19771
mp 290 2753 19772
intro 19773
dne 19774
mp 268 19775 2753
subst 402 0 1 19769 19776
mp 104 2753 19777
intro 19778
mp 19599 19761 19779
intro 19780
dne 19781
intro 19782
intro 19783
gen 19784
gen 19785
gen 19786
gen 19787
mp 1087 19598 19788
intro 19789
= 380 127
imp 19791 89
all 19792
imp 19793 89
imp 19794 1053
imp 19795 89
= 9570 359
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 9568 19801
imp 19802 89
imp 384 19798
imp 19804 89
imp 7475 89
imp 104 19806
= 358 359
imp 19808 89
all 19809
imp 19810 89
+ 395 112
= 19812 359
imp 19813 89
imp 19811 19814
imp 19815 89
= 1589 750
imp 19817 89
all 19818
imp 19819 89
+ 9724 127
= 19821 750
imp 19822 89
imp 19820 19823
imp 19824 89
imp 7637 89
imp 37 19826
imp 19827 89
imp 16970 19828
imp 19825 19829
= 1477 757
imp 19831 89
all 19832
imp 19833 89
+ 12439 359
= 19835 757
imp 19836 89
imp 19834 19837
imp 19838 89
imp 7106 89
imp 401 19840
imp 19841 89
imp 19656 19842
imp 19839 19843
all 19844
+ 4775 17
= 19846 902
imp 19847 89
imp 19209 19848
imp 19849 89
imp 2796 403
imp 19851 89
imp 19672 19852
imp 19850 19853
all 19854
all 19855
spec 19695 5 19711
spec 19856 112 19857
spec 19845 1 19858
spec 19830 17 19859
mp 19816 19860 2753
mp 19805 19861 2753
mp 19807 19862 19720
intro 19863
dne 19864
intro 19865
mp 384 2753 2753
mp 19797 19867 2753
intro 19868
mp 19805 19866 19869
mp 7475 2753 19870
intro 19871
gen 19872
mp 19799 2753 19873
intro 19874
dne 19875
intro 19876
mp 19800 2753 2753
intro 19878
intro 19879
mp 19802 2753 19880
intro 19881
dne 19882
mp 19800 19877 19883
intro 19884
mp 9568 2753 2753
intro 19886
intro 19887
mp 19802 2753 19888
intro 19889
dne 19890
mp 9568 19885 19891
intro 19892
imp 1328 4526
imp 610 19803
imp 19895 89
imp 19894 19896
mp 19895 2753 2753
intro 19898
intro 19899
mp 19897 2753 19900
intro 19901
dne 19902
mp 610 19903 7829
mp 19803 19893 19904
intro 19905
mp 19794 2753 2753
mp 1052 19907 2753
intro 19908
mp 19796 19906 19909
mp 37 2753 19910
intro 19911
gen 19912
mp 1054 2753 19913
intro 19914
dne 19915
intro 19916
mp 1055 2753 2753
intro 19918
intro 19919
mp 1057 2753 19920
intro 19921
dne 19922
mp 1055 19917 19923
intro 19924
mp 952 2753 2753
intro 19926
intro 19927
mp 1057 2753 19928
intro 19929
dne 19930
mp 952 19925 19931
intro 19932
mp 1059 2753 2753
intro 19934
intro 19935
mp 1061 2753 19936
intro 19937
dne 19938
mp 274 19939 19618
mp 1058 19933 19940
mp 104 2753 19941
intro 19942
mp 312 2753 2753
intro 19944
intro 19945
mp 324 2753 19946
intro 19947
dne 19948
mp 268 19949 2753
subst 1748 1 112 19950 7034
mp 1050 2753 2753
intro 19952
intro 19953
mp 1061 2753 19954
intro 19955
dne 19956
mp 268 19957 2753
subst 402 112 1 19951 19958
mp 104 2753 19959
intro 19960
mp 19599 19943 19961
intro 19962
dne 19963
intro 19964
intro 19965
gen 19966
gen 19967
gen 19968
gen 19969
mp 1068 19790 19970
intro 19971
imp 1158 89
all 19973
imp 19974 89
imp 1046 19975
all 19976
imp 1130 89
all 19978
imp 19979 89
ind 1046
spec 19978 51 2753
mp 520 19982 14328
intro 19983
mp 19980 19981 19984
imp 17198 89
all 19986
imp 19987 89
spec 19986 14045 2753
= 13578 13455
imp 19990 89
all 19991
imp 19992 89
+ 13460 13576
= 17 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19993 19999
imp 20000 89
imp 20001 89
imp 17187 20002
imp 20003 89
imp 20004 89
imp 466 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
imp 1208 20013
= 13650 1014
imp 20015 89
all 20016
imp 20017 89
+ 1019 13648
= 17 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20018 20024
imp 20025 89
imp 20026 89
imp 17210 20027
imp 20028 89
imp 20029 89
imp 466 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 1280 20038
all 20039
spec 1042 17 2753
spec 20040 5 20041
spec 20014 1 20042
mp 1000 20043 2753
mp 1039 19989 20044
intro 20045
mp 19988 2753 20046
intro 20047
gen 20048
mp 1045 2753 20049
intro 20050
dne 20051
intro 20052
gen 20053
mp 19977 19985 20054
gen 20055
mp 1048 19972 20056
intro 20057
* 127 750
s 20059
+ 20060 1
= 20061 13455
imp 20062 89
all 20063
imp 20064 89
+ 13460 20059
= 17 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20065 20071
imp 20072 89
imp 20073 89
imp 17187 20074
imp 20075 89
imp 20076 89
imp 466 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
* 359 757
s 20086
+ 20087 1
= 20088 10023
imp 20089 89
all 20090
imp 20091 89
+ 10028 20086
= 17 20093
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20092 20098
imp 20099 89
imp 20100 89
imp 18798 20101
imp 20102 89
imp 20103 89
imp 466 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
= 7 627
imp 20113 89
all 20114
imp 20115 89
* 1 627
+ 20117 5
= 750 20118
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 20116 20123
imp 20124 89
imp 20125 485
imp 10014 20126
all 20127
all 20128
imp 20129 89
imp 20100 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
all 20136
imp 766 485
imp 10098 20138
all 20139
all 20140
imp 20141 89
imp 10117 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
= 935 904
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
imp 901 20155
imp 20156 89
imp 20157 485
imp 895 20158
all 20159
all 20160
imp 20161 89
imp 891 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
all 20170
all 20171
spec 927 5 2753
spec 20172 1 20173
spec 925 231 20174
spec 20150 17829 20175
* 750 902
s 20177
+ 20178 1
= 20179 10104
imp 20180 89
all 20181
imp 20182 89
+ 10109 20177
= 17 20184
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
imp 20183 20189
imp 20190 89
imp 20191 89
imp 18881 20192
imp 20193 89
imp 20194 89
imp 466 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 12061 10563
all 20204
all 20205
* 757 935
s 20207
+ 20208 1
= 20209 12067
imp 20210 89
all 20211
imp 20212 89
+ 12072 20207
= 17 20214
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 20213 20219
imp 20220 89
imp 20221 89
imp 20206 20222
imp 20223 89
imp 20224 89
imp 466 20225
imp 20226 89
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
= 112 459
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
imp 457 20238
imp 20239 89
= 359 2257
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
imp 2256 20245
imp 20246 89
imp 19046 20247
imp 10098 20248
all 20249
all 20250
= 112 20184
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 20183 20256
imp 20257 89
imp 20258 89
imp 20251 20259
imp 20260 89
imp 20261 89
imp 20240 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
spec 20231 5 2753
spec 20265 1 2753
= 451 7706
imp 20270 89
all 20271
imp 20272 89
+ 19501 51
= 127 20274
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
imp 20273 20279
imp 20280 89
= 219 1001
imp 20282 89
all 20283
imp 20284 89
= 219 3524
imp 20286 89
all 20287
imp 20288 89
= 7 7682
imp 20290 89
all 20291
imp 20292 89
* 1 7682
+ 20294 5
= 359 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 20293 20300
imp 20301 89
imp 20302 19494
imp 20289 20303
spec 20128 0 2753
spec 20304 51 20305
spec 229 359 2753
mp 20285 20306 20307
mp 20281 20308 2753
mp 466 2753 20309
imp 6035 89
* 489 359
s 20312
= 1253 20313
imp 20314 89
all 20315
imp 20316 89
* 1 20313
+ 20318 1251
= 750 20319
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
imp 20317 20324
imp 20325 89
+ 489 1
= 20327 1414
imp 20328 89
all 20329
imp 20330 89
= 2097 1478
imp 20332 89
all 20333
imp 20334 89
* 2096 750
s 20336
= 7 20337
imp 20338 89
all 20339
imp 20340 89
* 1 20337
+ 20342 5
= 757 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20341 20348
imp 20349 89
* 2096 127
s 20351
= 7 20352
imp 20353 89
all 20354
imp 20355 89
* 1 20352
+ 20357 5
= 359 20358
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 20356 20363
imp 20364 89
imp 20350 20365
imp 20335 20366
* 1 902
imp 911 20125
imp 12061 20369
all 20370
spec 20371 6 2753
spec 20367 20368 20372
= 2097 6
imp 20374 89
all 20375
imp 20376 89
imp 7429 20377
spec 175 6 2753
spec 20378 757 20379
mp 1585 20380 2753
mp 20331 20373 20381
* 231 750
s 20383
= 7 20384
imp 20385 89
all 20386
imp 20387 89
* 1 20384
+ 20389 5
= 757 20390
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 20388 20395
imp 20396 89
= 2252 20337
imp 20398 89
all 20399
imp 20400 89
+ 20342 2250
= 757 20402
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
imp 20401 20407
imp 20408 89
imp 20397 20409
imp 19682 20410
* 489 757
s 20412
= 10550 20413
imp 20414 89
all 20415
imp 20416 89
* 1 20413
+ 20418 10548
= 902 20419
imp 20420 89
all 20421
imp 20422 89
imp 20423 89
imp 20417 20424
imp 20425 89
imp 911 20426
imp 9693 20427
all 20428
spec 20429 5 2753
spec 20411 1 20430
mp 1585 20431 2753
all 20371
imp 12112 945
all 20434
all 20435
= 380 1478
imp 20437 89
all 20438
imp 20439 89
imp 837 20397
imp 20440 20441
imp 20436 20442
= 169 9095
imp 20444 89
all 20445
imp 20446 89
* 168 935
s 20448
= 7 20449
imp 20450 89
all 20451
imp 20452 89
* 1 20449
+ 20454 5
= 1416 20455
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
imp 20453 20460
imp 20461 89
imp 20462 911
imp 20447 20463
all 20464
all 20465
imp 20125 911
imp 12061 20467
imp 20466 20468
all 20469
* 168 1416
s 20471
= 7 20472
imp 20473 89
all 20474
imp 20475 89
* 1 20472
+ 20477 5
= 1469 20478
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
imp 20476 20483
imp 20484 89
imp 20485 944
imp 749 20486
all 20487
all 20488
imp 766 944
imp 952 20490
imp 20489 20491
all 20492
all 20493
* 168 1469
s 20495
= 7 20496
imp 20497 89
all 20498
imp 20499 89
* 1 20496
+ 20501 5
= 1390 20502
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20500 20507
imp 20508 89
= 1416 759
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
imp 756 20514
imp 20515 89
imp 20509 20516
imp 749 20517
all 20518
all 20519
= 902 856
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
imp 854 20525
imp 20526 89
imp 20527 20462
imp 952 20528
imp 20520 20529
all 20530
all 20531
all 20532
* 168 1390
s 20534
= 7 20535
imp 20536 89
all 20537
imp 20538 89
* 1 20535
+ 20540 5
= 1648 20541
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
imp 20539 20546
imp 20547 89
imp 20548 766
imp 749 20549
all 20550
all 20551
imp 959 20485
imp 952 20553
imp 20552 20554
all 20555
all 20556
all 20557
all 20558
= 3002 937
imp 20560 89
all 20561
imp 20562 89
imp 20563 89
imp 934 20564
imp 20565 89
imp 20566 766
imp 749 20567
all 20568
all 20569
= 1390 759
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
imp 756 20575
imp 20576 89
imp 959 20577
imp 952 20578
imp 20570 20579
all 20580
all 20581
all 20582
all 20583
all 20584
spec 968 359 2753
spec 20585 127 20586
spec 20559 112 20587
spec 20533 17 20588
spec 20494 3524 20589
spec 20470 5 20590
spec 20443 1 20591
mp 20433 20592 2753
mp 10014 20593 2753
mp 485 20594 2753
mp 20125 20432 20595
mp 20326 20382 20596
intro 20597
= 25 902
imp 20599 89
all 20600
imp 20601 89
imp 403 7429
imp 121 20603
spec 210 5 2753
spec 20604 757 20605
spec 8804 757 8805
mp 10014 20607 2753
mp 20602 20606 20608
mp 20311 20609 2753
mp 1585 20598 20610
mp 1265 2753 20611
intro 20612
* 17 1416
s 20614
+ 20615 1
* 13231 127
s 20617
= 20616 20618
imp 20619 89
all 20620
imp 20621 89
* 1 20618
+ 20623 20614
= 359 20624
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 20622 20629
imp 20630 89
subst 331 5 757 2753 6777
* 12116 127
s 20633
= 2252 20634
imp 20635 89
all 20636
imp 20637 89
* 1 20634
+ 20639 2250
= 359 20640
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
imp 20638 20645
imp 20646 89
* 1414 112
s 20648
= 7 20649
imp 20650 89
all 20651
imp 20652 89
* 1 20649
+ 20654 5
= 127 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
imp 20653 20660
imp 20661 89
= 3525 20649
imp 20663 89
all 20664
imp 20665 89
+ 20654 757
= 127 20667
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
imp 20666 20672
imp 20673 89
* 1478 127
s 20675
= 1415 20676
imp 20677 89
all 20678
imp 20679 89
* 1 20676
+ 20681 902
= 359 20682
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
imp 20680 20687
imp 20688 89
= 7 20676
imp 20690 89
all 20691
imp 20692 89
+ 20681 5
= 359 20694
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 20693 20699
imp 20700 89
imp 20701 7272
imp 20689 20702
* 1417 359
s 20704
= 169 20705
imp 20706 89
all 20707
imp 20708 89
* 1 20705
+ 20710 17
= 750 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
imp 20709 20716
imp 20717 89
= 7 20705
imp 20719 89
all 20720
imp 20721 89
+ 20710 5
= 750 20723
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 20722 20728
imp 20729 89
imp 20730 104
imp 20718 20731
all 20732
= 169 20384
imp 20734 89
all 20735
imp 20736 89
+ 20389 17
= 757 20738
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
imp 20737 20743
imp 20744 89
imp 20397 104
imp 20745 20746
all 20747
all 20748
= 902 704
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
imp 702 20754
imp 20755 89
= 902 830
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 829 20761
imp 20762 89
imp 20763 104
imp 20756 20764
all 20765
all 20766
all 20767
spec 843 112 2753
spec 20768 17 20769
spec 20749 757 20770
spec 20733 750 20771
spec 20703 1 20772
* 1414 359
s 20774
= 3525 20775
imp 20776 89
all 20777
imp 20778 89
* 1 20775
+ 20780 757
= 750 20781
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 20779 20786
imp 20787 89
= 1415 1414
imp 20789 89
all 20790
imp 20791 89
= 4717 1478
imp 20793 89
all 20794
imp 20795 89
* 1478 750
s 20797
= 7 20798
imp 20799 89
all 20800
imp 20801 89
* 1 20798
+ 20803 5
= 757 20804
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
imp 20802 20809
imp 20810 89
imp 20811 20701
imp 20796 20812
spec 20371 757 2753
spec 20813 750 20814
spec 92 3524 2753
mp 20792 20815 20816
mp 20788 20817 2753
mp 20674 20773 20818
= 169 667
imp 20820 89
all 20821
imp 20822 89
* 1 667
+ 20824 17
= 359 20825
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
imp 20823 20830
imp 20831 89
subst 20832 5 757 2753 2753
mp 20662 20819 20833
subst 20647 750 1 20834 2753
subst 20631 757 5 20632 20835
mp 1265 2753 20836
intro 20837
mp 20311 20613 20838
intro 20839
dne 20840
intro 20841
intro 20842
gen 20843
gen 20844
mp 18798 2753 20845
mp 20100 20846 2753
intro 20847
mp 20103 20310 20848
intro 20849
mp 20106 20269 20850
intro 20851
mp 20267 20268 20852
intro 20853
intro 20854
mp 20129 2753 2753
intro 20856
intro 20857
mp 20131 2753 20858
intro 20859
dne 20860
mp 20129 20855 20861
intro 20862
mp 20100 2753 2753
intro 20864
intro 20865
mp 20131 2753 20866
intro 20867
dne 20868
mp 20100 20863 20869
intro 20870
mp 20132 20871 2753
mp 20233 2753 20872
intro 20873
gen 20874
mp 20134 2753 20875
intro 20876
dne 20877
mp 20203 2753 20878
intro 20879
gen 20880
mp 20137 20176 20881
intro 20882
dne 20883
intro 20884
mp 891 2753 2753
intro 20886
intro 20887
mp 990 2753 20888
intro 20889
dne 20890
mp 891 20885 20891
intro 20892
mp 988 2753 2753
intro 20894
intro 20895
mp 990 2753 20896
intro 20897
dne 20898
mp 988 20893 20899
intro 20900
mp 991 2753 2753
intro 20902
intro 20903
mp 993 2753 20904
intro 20905
dne 20906
mp 991 20901 20907
intro 20908
mp 993 2753 19446
intro 20910
dne 20911
mp 466 20909 20912
intro 20913
mp 994 20914 2753
mp 20112 2753 20915
intro 20916
gen 20917
mp 996 2753 20918
intro 20919
dne 20920
mp 20085 2753 20921
intro 20922
gen 20923
mp 999 2753 20924
intro 20925
dne 20926
intro 20927
gen 20928
gen 20929
gen 20930
mp 1043 20058 20931
intro 20932
* 231 757
s 20934
= 7 20935
imp 20936 89
all 20937
imp 20938 89
* 1 20935
+ 20940 5
= 902 20941
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
imp 20939 20946
imp 20947 89
imp 20948 89
all 20949
imp 944 89
all 20951
imp 20952 89
= 1416 478
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
imp 476 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
all 20963
spec 589 750 2753
spec 20964 359 20965
spec 20953 5 20966
= 169 20935
imp 20968 89
all 20969
imp 20970 89
+ 20940 17
= 902 20972
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
imp 20971 20977
imp 20978 89
* 357 902
s 20980
= 7 20981
imp 20982 89
all 20983
imp 20984 89
* 1 20981
+ 20986 5
= 935 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20985 20992
imp 20993 89
* 357 750
s 20995
= 169 20996
imp 20997 89
all 20998
imp 20999 89
* 1 20996
+ 21001 17
= 757 21002
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 21000 21007
imp 21008 89
= 7 20996
imp 21010 89
all 21011
imp 21012 89
+ 21001 5
= 757 21014
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 21013 21019
imp 21020 89
imp 21021 104
imp 21009 21022
* 360 757
s 21024
= 169 21025
imp 21026 89
all 21027
imp 21028 89
* 1 21025
+ 21030 17
= 902 21031
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 21029 21036
imp 21037 89
= 7 21025
imp 21039 89
all 21040
imp 21041 89
+ 21030 5
= 902 21043
imp 21044 89
all 21045
imp 21046 89
imp 21047 89
imp 21042 21048
imp 21049 89
imp 21050 104
imp 21038 21051
all 21052
* 231 902
s 21054
= 169 21055
imp 21056 89
all 21057
imp 21058 89
* 1 21055
+ 21060 17
= 935 21061
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
imp 21059 21066
imp 21067 89
= 7 21055
imp 21069 89
all 21070
imp 21071 89
+ 21060 5
= 935 21073
imp 21074 89
all 21075
imp 21076 89
imp 21077 89
imp 21072 21078
imp 21079 89
imp 21080 104
imp 21068 21081
all 21082
all 21083
= 1416 704
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
imp 702 21089
imp 21090 89
= 1416 830
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 829 21096
imp 21097 89
imp 21098 104
imp 21091 21099
all 21100
all 21101
all 21102
spec 843 359 2753
spec 21103 127 21104
spec 21084 17 21105
spec 21053 1 21106
spec 21023 5 21107
imp 20994 21021
imp 19811 21109
imp 895 20463
all 21111
spec 21112 17 2753
spec 21110 1 21113
mp 19794 21114 2753
mp 20948 21115 2753
mp 19164 21108 21116
mp 19338 21117 2753
subst 20994 1 5 21118 2753
mp 20979 2753 21119
intro 21120
gen 21121
mp 20950 20967 21122
intro 21123
dne 21124
intro 21125
intro 21126
intro 21127
gen 21128
gen 21129
gen 21130
gen 21131
gen 21132
gen 21133
gen 21134
mp 969 20933 21135
intro 21136
imp 614 556
imp 223 21138
all 21139
+ 359 17
+ 21141 1
= 21142 5
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
imp 21140 21147
imp 21148 89
imp 21149 89
imp 223 21150
imp 21151 89
imp 21152 89
all 21153
+ 750 112
+ 21155 1
= 21156 5
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 559 21161
imp 21162 89
imp 21163 89
imp 223 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
spec 569 113 2753
spec 21169 5 21170
imp 944 485
imp 1162 21172
all 21173
all 21174
imp 21175 89
imp 1232 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 911 863
imp 895 21185
all 21186
all 21187
imp 21188 89
all 21189
imp 2296 556
imp 223 21191
all 21192
imp 944 863
imp 1162 21194
all 21195
all 21196
imp 21197 89
all 21198
imp 21199 89
imp 3317 21200
imp 21193 21201
imp 223 21202
imp 20462 863
imp 749 21204
all 21205
all 21206
imp 21207 89
all 21208
imp 21209 89
imp 7171 21210
imp 559 21211
imp 223 21212
all 21213
= 1469 759
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
imp 756 21219
imp 21220 89
imp 21221 863
imp 749 21222
all 21223
all 21224
imp 21225 89
all 21226
imp 21227 89
imp 7267 21228
imp 559 21229
imp 223 21230
all 21231
all 21232
spec 876 127 2753
spec 21233 112 21234
spec 21214 17 21235
spec 21203 1 21236
mp 223 21237 2753
mp 21140 21238 2753
= 2244 21141
imp 21240 89
all 21241
imp 21242 89
= 2542 21155
imp 21244 89
all 21245
imp 21246 89
imp 21160 3317
imp 21247 21248
= 2537 17
imp 21250 89
all 21251
imp 21252 89
imp 108 7171
imp 21253 21254
all 21255
spec 125 127 2753
spec 21256 11585 21257
spec 21249 1 21258
= 11585 11585
spec 21241 5 2753
refl 11585
law 21262
mp 21260 21261 21263
intro 21264
mp 21243 21259 21265
mp 21146 21266 2753
mp 3357 21239 21267
imp 20462 485
imp 1585 21269
all 21270
all 21271
imp 21272 89
imp 1604 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
* 360 112
s 21282
= 358 21283
imp 21284 89
all 21285
imp 21286 89
* 1 21283
+ 21288 127
= 5 21289
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 21287 21294
imp 21295 89
= 127 20118
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 20116 21301
imp 21302 89
= 112 20118
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 20116 21308
imp 21309 89
imp 21303 21310
imp 1162 21311
all 21312
all 21313
imp 21314 89
imp 21296 21315
imp 21316 89
imp 21317 89
all 21318
imp 2296 662
imp 223 21320
all 21321
imp 7105 735
imp 223 21323
all 21324
* 1001 127
s 21326
= 169 21327
imp 21328 89
all 21329
imp 21330 89
* 1 21327
+ 21332 17
= 5 21333
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
imp 21331 21338
imp 21339 89
= 359 759
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
imp 756 21345
imp 21346 89
imp 21347 773
imp 1585 21348
all 21349
all 21350
imp 21351 89
imp 21340 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 552 21357
imp 21325 21358
imp 274 21359
imp 552 618
imp 223 21361
all 21362
= 5 19331
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 19330 21368
imp 21369 89
= 750 904
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
imp 901 21375
imp 21376 89
= 112 904
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
imp 901 21382
imp 21383 89
imp 21377 21384
imp 749 21385
all 21386
all 21387
imp 21388 89
imp 21370 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
imp 614 21394
imp 21363 21395
imp 610 21396
all 21397
spec 789 1 2753
spec 788 5 21399
spec 21398 112 21400
spec 21360 17 21401
mp 301 21402 2753
mp 21322 21403 2753
= 21156 17
imp 21405 89
all 21406
imp 21407 89
= 113 21155
imp 21409 89
all 21410
imp 21411 89
+ 757 127
= 128 21413
imp 21414 89
all 21415
imp 21416 89
+ 21413 1
= 21418 5
imp 21419 89
all 21420
imp 21421 89
imp 21422 848
imp 21417 21423
spec 10477 21141 10478
spec 21424 5 21425
+ 17 359
= 21427 21141
spec 21410 359 2753
spec 11624 359 11625
mp 21428 21429 21430
intro 21431
mp 21412 21426 21432
mp 21408 21433 2753
mp 117 21404 21434
imp 20485 485
imp 8825 21436
all 21437
all 21438
imp 21439 89
imp 9651 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
spec 21446 1 2753
imp 944 21310
imp 1162 21450
all 21451
all 21452
imp 21453 89
imp 21296 21454
imp 21455 89
spec 21276 17 2753
mp 21296 2753 2753
= 359 20390
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 20388 21463
imp 21464 89
= 127 20390
imp 21466 89
all 21467
imp 21468 89
imp 21469 89
imp 20388 21470
imp 21471 89
imp 21465 21472
imp 19209 21473
= 359 904
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 901 21479
imp 21480 89
imp 21377 21481
imp 8825 21482
all 21483
spec 21484 5 2753
spec 21474 1 21485
mp 1162 21486 2753
* 231 935
s 21488
= 7 21489
imp 21490 89
all 21491
imp 21492 89
* 1 21489
+ 21494 5
= 1416 21495
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
imp 21493 21500
imp 21501 89
imp 21502 21465
imp 19209 21503
imp 20485 21377
imp 8825 21505
all 21506
spec 21507 5 2753
spec 21504 1 21508
mp 1162 21509 2753
mp 944 21510 2753
mp 21303 21487 21511
intro 21512
intro 21513
gen 21514
gen 21515
mp 21453 21458 21516
intro 21517
mp 21456 21457 21518
intro 21519
mp 21278 21449 21520
intro 21521
intro 21522
mp 21314 2753 2753
intro 21524
intro 21525
mp 21316 2753 21526
intro 21527
dne 21528
mp 21314 21523 21529
intro 21530
intro 21458
intro 21532
mp 21316 2753 21533
intro 21534
dne 21535
mp 21296 21531 21536
intro 21537
mp 21317 21538 2753
mp 21448 2753 21539
intro 21540
gen 21541
mp 21319 21435 21542
intro 21543
dne 21544
mp 21281 2753 21545
intro 21546
gen 21547
mp 21190 21268 21548
intro 21549
dne 21550
intro 21551
mp 21146 2753 2753
intro 21553
intro 21554
mp 21148 2753 21555
intro 21556
dne 21557
mp 21146 21552 21558
intro 21559
mp 21140 2753 2753
intro 21561
intro 21562
mp 21148 2753 21563
intro 21564
dne 21565
mp 21140 21560 21566
intro 21567
mp 21149 2753 2753
intro 21569
intro 21570
mp 21151 2753 21571
intro 21572
dne 21573
mp 21149 21568 21574
intro 21575
intro 14259
intro 21577
mp 21151 2753 21578
intro 21579
dne 21580
mp 223 21576 21581
intro 21582
mp 21152 21583 2753
mp 21184 2753 21584
intro 21585
gen 21586
mp 21154 21171 21587
intro 21588
dne 21589
gen 21590
gen 21591
gen 21592
gen 21593
mp 928 21137 21594
intro 21595
imp 911 21310
imp 9568 21597
all 21598
all 21599
imp 21600 89
all 21601
imp 21602 89
imp 552 21603
all 21604
= 25 17
imp 21606 89
all 21607
imp 21608 89
spec 21604 5 2753
spec 92 5 2753
mp 21609 21610 21611
intro 21612
= 169 357
imp 21614 89
all 21615
imp 21616 89
imp 21617 21597
all 21618
all 21619
imp 21620 89
all 21621
imp 21622 89
imp 253 21623
imp 21604 21624
all 21625
= 2 17
imp 21627 89
all 21628
imp 21629 89
imp 470 864
all 21631
all 21632
imp 21633 89
all 21634
imp 21635 89
imp 21630 21636
ind 21604
= 0 478
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
imp 476 21643
imp 21644 89
imp 20125 21645
imp 470 21646
all 21647
all 21648
spec 21634 0 2753
= 169 17
imp 21651 89
all 21652
imp 21653 89
spec 181 5 2753
= 380 0
imp 21656 89
all 21657
imp 21658 89
imp 97 7429
imp 21659 21660
spec 19218 0 19219
spec 21661 5 21662
mp 470 21663 2753
spec 97 5 2753
mp 21630 21664 21665
mp 21654 21655 21666
intro 21667
dne 21668
intro 21669
intro 21670
gen 21671
gen 21672
mp 21649 21650 21673
intro 21674
intro 21675
mp 21637 21638 21676
= 169 360
imp 21678 89
all 21679
imp 21680 89
imp 944 773
imp 21681 21682
all 21683
all 21684
imp 21685 89
all 21686
imp 21687 89
imp 20397 89
all 21689
imp 911 89
all 21691
imp 21692 89
= 935 478
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
imp 476 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
all 21703
spec 589 359 2753
spec 21704 127 21705
spec 21693 5 21706
imp 20462 21384
imp 1005 21708
all 21709
all 21710
imp 21711 89
all 21712
imp 21713 89
* 357 359
s 21715
= 169 21716
imp 21717 89
all 21718
imp 21719 89
* 1 21716
+ 21721 17
= 5 21722
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
imp 21720 21727
imp 21728 89
imp 21481 21384
imp 895 21730
all 21731
all 21732
imp 21733 89
imp 21729 21734
imp 21735 89
imp 21736 89
all 21737
= 59 750
imp 21739 89
all 21740
imp 21741 89
imp 2296 21742
imp 223 21743
all 21744
* 360 750
s 21746
= 169 21747
imp 21748 89
all 21749
imp 21750 89
* 1 21747
+ 21752 17
= 5 21753
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 21751 21758
imp 21759 89
= 750 937
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
imp 934 21765
imp 21766 89
= 112 937
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 934 21772
imp 21773 89
imp 21767 21774
imp 1162 21775
all 21776
all 21777
imp 21778 89
imp 21760 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
imp 2296 21784
imp 21745 21785
imp 2230 21786
= 59 757
imp 21788 89
all 21789
imp 21790 89
imp 552 21791
imp 223 21792
all 21793
= 5 20972
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
imp 20971 21799
imp 21800 89
= 757 20455
imp 21802 89
all 21803
imp 21804 89
imp 21805 89
imp 20453 21806
imp 21807 89
= 112 20455
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
imp 20453 21813
imp 21814 89
imp 21808 21815
imp 749 21816
all 21817
all 21818
imp 21819 89
imp 21801 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
imp 7105 21825
imp 21794 21826
imp 1451 21827
all 21828
= 902 759
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
imp 756 21834
imp 21835 89
imp 21836 773
imp 749 21837
all 21838
all 21839
imp 21840 89
imp 745 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
imp 552 21846
imp 738 21847
imp 274 21848
all 21849
all 21850
spec 789 5 2753
spec 21851 112 21852
spec 21829 17 21853
spec 21787 1 21854
mp 610 21855 2753
imp 7175 21742
imp 223 21857
spec 21858 1 2753
mp 223 21859 2753
imp 3357 108
imp 10681 21861
spec 124 112 13839
spec 21862 359 21863
mp 614 21864 2753
mp 10468 21865 2753
mp 7105 21860 21866
intro 21867
intro 21868
gen 21869
mp 621 21856 21870
= 2537 127
imp 21872 89
all 21873
imp 21874 89
imp 7267 108
imp 20602 21876
spec 124 750 13839
spec 21877 112 21878
* 357 757
s 21880
= 7 21881
imp 21882 89
all 21883
imp 21884 89
* 1 21881
+ 21886 5
= 902 21887
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
imp 21885 21892
imp 21893 89
imp 21894 7271
imp 944 10201
all 21896
= 8 1416
imp 21898 89
all 21899
imp 21900 89
imp 20960 21901
all 21902
all 21903
spec 794 750 2753
spec 21904 359 21905
spec 21897 17 21906
spec 21895 1 21907
mp 20397 21908 2753
mp 7175 21879 21909
mp 21875 21910 2753
mp 614 21871 21911
imp 20485 21774
imp 13450 21913
all 21914
all 21915
imp 21916 89
all 21917
imp 21918 89
spec 21917 1 2753
imp 8338 89
= 380 757
imp 21922 89
all 21923
imp 21924 89
= 750 21073
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
imp 21072 21930
imp 21931 89
= 127 21073
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 21072 21937
imp 21938 89
imp 21932 21939
imp 21925 21940
= 359 20455
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
imp 20453 21946
imp 21947 89
imp 21808 21948
imp 1585 21949
all 21950
spec 21951 5 2753
spec 21941 1 21952
mp 895 21953 2753
* 231 1416
s 21955
= 7 21956
imp 21957 89
all 21958
imp 21959 89
* 1 21956
+ 21961 5
= 1469 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21960 21967
imp 21968 89
imp 21969 21932
imp 21925 21970
imp 20509 21808
imp 1585 21972
all 21973
spec 21974 5 2753
spec 21971 1 21975
mp 895 21976 2753
mp 20462 21977 2753
mp 21481 21954 21978
intro 21979
spec 20604 359 20605
spec 8804 359 8805
mp 1005 21982 2753
mp 10488 21981 21983
mp 21921 21984 2753
mp 895 21980 21985
mp 21384 2753 21986
intro 21987
* 6 902
s 21989
= 169 21990
imp 21991 89
all 21992
imp 21993 89
* 1 21990
+ 21995 17
= 127 21996
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
imp 21994 22001
imp 22002 89
subst 331 5 359 2753 6777
* 1001 935
s 22005
= 7 22006
imp 22007 89
all 22008
imp 22009 89
* 1 22006
+ 22011 5
= 1416 22012
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
imp 22010 22017
imp 22018 89
* 3524 902
s 22020
= 7 22021
imp 22022 89
all 22023
imp 22024 89
* 1 22021
+ 22026 5
= 127 22027
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
imp 22025 22032
imp 22033 89
= 358 22006
imp 22035 89
all 22036
imp 22037 89
+ 22011 127
= 1416 22039
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
imp 22038 22044
imp 22045 89
* 3524 1416
s 22047
= 1589 22048
imp 22049 89
all 22050
imp 22051 89
* 1 22048
+ 22053 359
= 1469 22054
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 22052 22059
imp 22060 89
= 7 22048
imp 22062 89
all 22063
imp 22064 89
+ 22053 5
= 1469 22066
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
imp 22065 22071
imp 22072 89
imp 22073 7637
imp 22061 22074
* 1414 1469
s 22076
= 169 22077
imp 22078 89
all 22079
imp 22080 89
* 1 22077
+ 22082 17
= 1390 22083
imp 22084 89
all 22085
imp 22086 89
imp 22087 89
imp 22081 22088
imp 22089 89
= 7 22077
imp 22091 89
all 22092
imp 22093 89
+ 22082 5
= 1390 22095
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
imp 22094 22100
imp 22101 89
imp 22102 104
imp 22090 22103
all 22104
* 231 1390
s 22106
= 169 22107
imp 22108 89
all 22109
imp 22110 89
* 1 22107
+ 22112 17
= 1648 22113
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 22111 22118
imp 22119 89
= 7 22107
imp 22121 89
all 22122
imp 22123 89
+ 22112 5
= 1648 22125
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 22124 22130
imp 22131 89
imp 22132 104
imp 22120 22133
all 22134
all 22135
= 3002 704
imp 22137 89
all 22138
imp 22139 89
imp 22140 89
imp 702 22141
imp 22142 89
= 3002 830
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
imp 829 22148
imp 22149 89
imp 22150 104
imp 22143 22151
all 22152
all 22153
all 22154
spec 843 935 2753
spec 22155 902 22156
spec 22136 359 22157
spec 22105 112 22158
spec 22075 1 22159
mp 22046 22160 2753
mp 22019 22161 2753
subst 22034 112 1 22162 2753
intro 22163
* 6 1416
s 22165
= 169 22166
imp 22167 89
all 22168
imp 22169 89
* 1 22166
+ 22171 17
= 1469 22172
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 22170 22177
imp 22178 89
refl 359
law 22180
subst 2685 359 5 22004 22181
subst 22179 5 359 22182 2753
mp 22019 22164 22183
subst 22003 359 5 22004 22184
mp 21384 2753 22185
intro 22186
mp 21921 21988 22187
intro 22188
dne 22189
intro 22190
intro 22191
gen 22192
gen 22193
mp 21711 21920 22194
intro 22195
intro 22196
mp 21733 2753 2753
intro 22198
intro 22199
mp 21735 2753 22200
intro 22201
dne 22202
mp 21733 22197 22203
intro 22204
mp 21729 2753 2753
intro 22206
intro 22207
mp 21735 2753 22208
intro 22209
dne 22210
mp 21729 22205 22211
intro 22212
mp 21736 22213 2753
mp 21919 2753 22214
intro 22215
gen 22216
mp 21738 21912 22217
intro 22218
dne 22219
mp 21714 2753 22220
intro 22221
gen 22222
mp 21690 21707 22223
intro 22224
dne 22225
mp 21688 2753 22226
intro 22227
gen 22228
mp 21602 14181 22229
intro 22230
dne 22231
intro 22232
= 25 168
imp 22234 89
all 22235
imp 22236 89
imp 186 108
imp 22237 22238
spec 124 193 13839
spec 22239 17 22240
spec 102 1 2753
mp 102 22241 22242
mp 253 22243 2753
mp 552 22233 22244
intro 22245
intro 22246
gen 22247
mp 21626 21677 22248
mp 21605 21613 22249
intro 22250
intro 22251
intro 22252
gen 22253
gen 22254
gen 22255
gen 22256
mp 877 21596 22257
intro 22258
+ 712 5
= 22260 359
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 829 22265
imp 22266 89
+ 712 17
= 22268 359
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
imp 702 22273
imp 22274 89
= 380 21716
imp 22276 89
all 22277
imp 22278 89
* 21716 1
+ 22280 112
= 22281 750
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
imp 22279 22286
imp 22287 89
= 7 21716
imp 22289 89
all 22290
imp 22291 89
+ 22280 5
= 22293 750
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
imp 22292 22298
imp 22299 89
imp 22300 402
imp 22288 22301
* 21747 1
+ 22303 17
= 22304 757
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
imp 21751 22309
imp 22310 89
= 7 21747
imp 22312 89
all 22313
imp 22314 89
+ 22303 5
= 22316 757
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
imp 22315 22321
imp 22322 89
imp 22323 104
imp 22311 22324
all 22325
= 800 902
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 799 22331
imp 22332 89
= 237 902
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
imp 235 22338
imp 22339 89
imp 22340 104
imp 22333 22341
all 22342
all 22343
spec 819 127 2753
spec 22344 471 22345
spec 22326 5 22346
spec 22302 1 22347
+ 21721 5
= 750 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22292 22354
imp 22355 89
imp 22356 22300
* 752 1
+ 22358 5
= 22359 757
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
imp 756 22364
imp 22365 89
imp 766 22366
all 22367
= 902 478
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
imp 476 22373
imp 22374 89
= 572 902
imp 22376 89
all 22377
imp 22378 89
imp 22379 89
imp 476 22380
imp 22381 89
imp 22375 22382
all 22383
all 22384
spec 824 127 2753
spec 22385 112 22386
spec 22368 17 22387
spec 22357 5 22388
mp 711 22389 2753
mp 22275 22348 22390
spec 22357 1 22388
mp 837 22392 2753
mp 22267 22391 22393
intro 22394
intro 22395
gen 22396
gen 22397
gen 22398
gen 22399
gen 22400
mp 844 22259 22401
intro 22402
mp 476 2753 2753
intro 22404
intro 22405
mp 484 2753 22406
intro 22407
dne 22408
mp 476 2753 22409
mp 482 2753 2753
intro 22411
intro 22412
mp 484 2753 22413
intro 22414
dne 22415
spec 22270 1 2753
* 670 5
+ 22418 17
= 22419 1
subst 2690 127 478 2753 10522
= 22419 42
= 712 703
spec 66 472 2753
spec 22423 1 22424
refl 572
law 22426
subst 22422 571 477 22425 22427
subst 22420 478 127 22421 22428
mp 573 22417 22429
intro 22430
mp 22272 2753 22431
intro 22432
gen 22433
mp 481 22416 22434
intro 22435
dne 22436
mp 576 22410 22437
intro 22438
intro 22439
gen 22440
gen 22441
gen 22442
gen 22443
mp 825 22403 22444
intro 22445
imp 370 89
all 22447
+ 365 17
= 366 22449
= 7718 11623
imp 22451 7508
= 18442 13
imp 22453 19657
all 22454
spec 46 112 2753
spec 22455 17 22456
spec 22452 365 22457
+ 19023 127
= 22459 1
* 360 1
+ 22461 112
+ 19023 112
= 22462 22463
spec 9862 1 9863
= 380 360
imp 22466 89
all 22467
imp 22468 89
= 358 1001
imp 22470 89
all 22471
imp 22472 89
+ 1182 112
= 22474 750
+ 22461 127
= 22476 750
imp 22477 204
imp 22475 22478
imp 22473 22479
= 1589 3524
imp 22481 89
all 22482
imp 22483 89
+ 1590 127
= 22485 757
* 1001 1
+ 22487 359
= 22488 757
imp 22489 204
imp 22486 22490
imp 22484 22491
all 22492
= 1477 1414
imp 22494 89
all 22495
imp 22496 89
+ 8829 359
= 22498 902
* 3524 1
+ 22500 17
= 22501 902
imp 22502 204
imp 22499 22503
imp 22497 22504
all 22505
all 22506
= 358 1478
imp 22508 89
all 22509
imp 22510 89
+ 9697 112
= 22512 935
* 1414 1
+ 22514 17
= 22515 935
imp 22516 204
imp 22513 22517
imp 22511 22518
all 22519
all 22520
all 22521
= 366 1416
= 369 1416
imp 22524 204
imp 22523 22525
imp 364 22526
all 22527
all 22528
all 22529
all 22530
spec 378 359 2753
spec 22531 127 22532
spec 22522 17 22533
spec 22507 112 22534
spec 22493 1 22535
spec 22480 5 22536
mp 22469 22537 2753
mp 370 22538 2753
mp 367 22539 2753
mp 108 22465 22540
= 1589 1001
imp 22542 89
all 22543
imp 22544 89
= 22459 750
= 22462 750
imp 22547 552
imp 22546 22548
imp 22545 22549
= 1477 3524
imp 22551 89
all 22552
imp 22553 89
+ 1590 359
= 22555 757
+ 22487 127
= 22557 757
imp 22558 204
imp 22556 22559
imp 22554 22560
all 22561
= 3525 1414
imp 22563 89
all 22564
imp 22565 89
+ 8829 750
= 22567 902
imp 22568 22503
imp 22566 22569
all 22570
all 22571
spec 22522 112 22533
spec 22572 17 22573
spec 22562 5 22574
spec 22550 1 22575
mp 364 22576 2753
mp 367 22577 2753
mp 370 22578 2753
mp 204 22541 22579
subst 331 5 1 22580 6777
subst 1748 1 5 22581 7034
refl 22449
law 22583
subst 22464 5 1 22582 22584
= 1 22474
refl 369
law 22587
subst 22586 369 359 2753 22588
subst 7176 369 22449 22585 22589
subst 22460 359 22449 22590 2753
mp 22450 22458 22591
mp 7475 2753 22592
intro 22593
gen 22594
mp 22448 2753 22595
intro 22596
dne 22597
mp 37 2753 22598
intro 22599
gen 22600
mp 803 2753 22601
intro 22602
dne 22603
intro 22604
mp 811 2753 2753
intro 22606
intro 22607
mp 813 2753 22608
intro 22609
dne 22610
mp 811 22605 22611
intro 22612
mp 235 2753 2753
intro 22614
intro 22615
mp 813 2753 22616
intro 22617
dne 22618
mp 235 22613 22619
intro 22620
mp 814 22621 2753
intro 22622
mp 804 2753 2753
intro 22624
intro 22625
mp 806 2753 22626
intro 22627
dne 22628
mp 804 22623 22629
intro 22630
mp 799 2753 2753
intro 22632
intro 22633
mp 806 2753 22634
intro 22635
dne 22636
mp 799 22631 22637
intro 22638
mp 807 22639 2753
intro 22640
intro 22641
gen 22642
gen 22643
gen 22644
gen 22645
mp 820 22446 22646
intro 22647
+ 5 477
= 22649 127
spec 10679 477 2753
* 5 670
+ 17 22652
= 22653 1
spec 11646 477 11647
subst 22654 478 127 22421 22655
mp 22650 22651 22656
intro 22657
mp 10681 2753 22658
intro 22659
gen 22660
mp 481 22416 22661
intro 22662
dne 22663
intro 22664
gen 22665
gen 22666
gen 22667
gen 22668
mp 795 22648 22669
intro 22670
* 6 359
s 22672
* 22673 1
* 21716 17
s 22675
= 22674 22676
imp 22677 89
all 22678
imp 22679 89
imp 278 22680
all 22681
imp 22682 89
all 22683
imp 204 618
imp 223 22685
all 22686
* 6 750
s 22688
* 22689 1
* 20384 17
s 22691
= 22690 22692
imp 22693 89
all 22694
imp 22695 89
imp 253 22696
all 22697
imp 22698 89
all 22699
imp 22700 89
imp 22687 22701
imp 610 22702
spec 684 17 2753
spec 22703 5 22704
mp 274 22705 2753
mp 738 22706 2753
+ 21721 112
= 5 22708
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
imp 22279 22713
imp 22714 89
imp 911 21384
imp 895 22716
all 22717
all 22718
imp 22719 89
imp 22715 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
s 22418
* 669 359
+ 22727 17
* 22726 22728
+ 359 22729
= 22730 704
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
imp 702 22735
imp 22736 89
* 21747 112
s 22738
* 21746 757
+ 22740 127
* 22739 22741
+ 757 22742
= 22743 759
imp 22744 89
all 22745
imp 22746 89
imp 22747 89
imp 756 22748
imp 22749 89
imp 766 22750
imp 749 22751
all 22752
all 22753
imp 22754 89
imp 22737 22755
imp 22756 89
s 571
* 471 127
+ 22759 5
* 22758 22760
+ 127 22761
spec 22723 22762 2753
= 25 669
imp 22764 89
all 22765
imp 22766 89
imp 121 8803
spec 175 5 2753
spec 22768 471 22769
= 128 669
imp 22771 89
all 22772
imp 22773 89
= 25 127
imp 22775 89
all 22776
imp 22777 89
imp 3357 121
imp 10421 22779
spec 11048 112 11049
spec 22780 471 22781
mp 22778 22782 2753
+ 7681 1
= 22784 669
imp 22785 89
all 22786
imp 22787 89
= 128 7681
imp 22789 89
all 22790
imp 22791 89
= 2244 7692
imp 22793 89
all 22794
imp 22795 89
= 8312 5
imp 22797 89
all 22798
imp 22799 89
imp 22800 3357
imp 22796 22801
= 2542 17
imp 22803 89
all 22804
imp 22805 89
imp 108 3317
imp 22806 22807
all 22808
spec 125 112 2753
spec 22809 7705 22810
spec 22802 471 22811
= 112 7705
imp 7637 3357
spec 110 112 2753
spec 22814 7705 22815
= 1 7681
refl 7705
law 22818
subst 22817 7705 112 7742 22819
mp 22813 22816 22820
mp 22792 22812 22821
= 219 357
imp 22823 89
all 22824
imp 22825 89
= 8312 365
imp 22827 89
all 22828
imp 22829 89
imp 3357 22830
imp 22826 22831
= 219 360
imp 22833 89
all 22834
imp 22835 89
= 8425 1182
imp 22837 89
all 22838
imp 22839 89
imp 108 22840
imp 22836 22841
all 22842
= 8425 148
imp 22844 89
all 22845
imp 22846 89
imp 108 22847
imp 274 22848
all 22849
all 22850
spec 157 51 2753
spec 22851 168 22852
spec 22843 112 22853
spec 22832 112 22854
spec 229 17 2753
mp 13365 22855 22856
mp 7783 22857 7831
mp 22788 22822 22858
mp 22774 22783 22859
mp 22767 22770 22860
mp 702 2753 22861
* 1 22760
+ 22863 127
* 22864 472
+ 22865 5
= 22762 22866
spec 22732 22864 2753
s 712
* 22869 22728
+ 359 22870
* 1 22728
+ 22872 359
* 22873 670
+ 22874 17
= 22871 22875
s 22280
* 21715 750
+ 22878 5
* 22877 22879
+ 750 22880
* 1 22879
+ 22882 750
* 22883 21716
+ 22884 5
= 22881 22885
all 22886
s 22303
* 21746 17
+ 22889 5
* 22888 22890
+ 17 22891
* 1 22890
+ 22893 17
* 22894 21747
+ 22895 5
= 22892 22896
all 22897
all 22898
spec 697 471 2753
spec 22899 127 22900
spec 22887 5 22901
spec 22876 1 22902
mp 22867 22868 22903
intro 22904
mp 22734 22862 22905
intro 22906
mp 22737 2753 22907
= 22358 22742
imp 22909 89
all 22910
imp 22911 89
* 20935 1
= 22913 5
imp 22914 89
all 22915
imp 22916 89
+ 902 5
= 22918 20972
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
imp 20971 22923
imp 22924 89
imp 22917 22925
imp 20979 22926
+ 22878 112
* 22676 22928
= 169 20981
imp 22930 89
all 22931
imp 22932 89
+ 20986 17
= 935 22934
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
imp 22933 22939
imp 22940 89
* 20981 1
= 22942 5
imp 22943 89
all 22944
imp 22945 89
+ 935 5
= 22947 22934
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
imp 22933 22952
imp 22953 89
imp 22946 22954
imp 22941 22955
all 22956
= 169 21489
imp 22958 89
all 22959
imp 22960 89
+ 21494 17
= 1416 22962
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 22961 22967
imp 22968 89
* 21489 1
= 22970 5
imp 22971 89
all 22972
imp 22973 89
+ 1416 5
= 22975 22962
imp 22976 89
all 22977
imp 22978 89
imp 22979 89
imp 22961 22980
imp 22981 89
imp 22974 22982
imp 22969 22983
all 22984
all 22985
= 1469 704
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
imp 702 22991
imp 22992 89
+ 1469 5
= 22994 704
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 702 22999
imp 23000 89
imp 716 23001
imp 22993 23002
all 23003
all 23004
all 23005
spec 730 750 2753
spec 23006 359 23007
spec 22986 5 23008
spec 22957 1 23009
spec 22927 22929 23010
mp 766 23011 2753
= 22358 22739
imp 23013 89
all 23014
imp 23015 89
* 1001 757
s 23017
* 23018 127
s 23019
= 22913 23020
imp 23021 89
all 23022
imp 23023 89
* 23020 5
= 22913 23025
imp 23026 89
all 23027
imp 23028 89
imp 23024 23029
= 22942 17
imp 23031 89
all 23032
imp 23033 89
= 22942 69
imp 23035 89
all 23036
imp 23037 89
imp 23034 23038
all 23039
spec 540 22673 2753
spec 23040 22676 23041
spec 23030 22928 23042
* 6 757
s 23044
* 23045 1
= 23046 23020
imp 23047 89
all 23048
imp 23049 89
imp 9016 23050
spec 23051 5 2753
mp 749 23052 2753
mp 23016 23043 23053
mp 22912 23012 23054
intro 23055
intro 23056
gen 23057
gen 23058
mp 22754 22908 23059
intro 23060
mp 22757 22763 23061
intro 23062
mp 22725 2753 23063
intro 23064
gen 23065
mp 22684 22707 23066
intro 23067
dne 23068
intro 23069
intro 23070
intro 23071
gen 23072
gen 23073
gen 23074
gen 23075
mp 790 22671 23076
intro 23077
mp 702 2753 2753
intro 23079
intro 23080
mp 710 2753 23081
intro 23082
dne 23083
mp 702 2753 23084
mp 708 2753 2753
intro 23086
intro 23087
mp 710 2753 23088
intro 23089
dne 23090
+ 750 17
= 23092 22708
imp 23093 89
all 23094
imp 23095 89
= 22280 17
imp 23097 89
all 23098
+ 757 112
+ 21752 127
= 23100 23101
imp 23102 89
all 23103
imp 23104 89
* 8 21716
+ 23106 112
= 23092 23107
spec 23103 8 2753
* 18 21747
+ 23110 127
= 11623 23111
* 5 21716
+ 23113 112
subst 2680 750 23114 2753 15463
* 17 21747
+ 23116 127
+ 23117 1
= 23118 23111
* 21747 5
= 1 23120
refl 22280
law 23122
subst 23121 22280 17 2753 23123
subst 311 17 22280 23124 6748
+ 23117 23120
= 23126 1
* 1 17796
* 5 17796
+ 486 112
+ 23129 23130
+ 5 23131
+ 11979 23132
+ 23128 23133
+ 1 23134
= 1 23111
= 23111 1
+ 23129 486
+ 5 23138
+ 11979 23139
+ 23128 23140
+ 1 23141
+ 23142 112
* 5 17803
* 17 17803
+ 23145 18913
+ 17 23146
+ 1088 23147
+ 23144 23148
+ 5 23149
+ 23150 127
= 23151 1
+ 23141 112
+ 1 23153
+ 23149 127
+ 5 23155
= 23156 8
= 23155 1
+ 23140 112
+ 23128 23159
+ 23148 127
+ 23144 23161
+ 23144 1
= 23162 23163
= 23161 1
+ 23139 112
+ 11979 23166
+ 23147 127
+ 1088 23168
= 23169 11962
= 23168 1
+ 23138 112
+ 5 23172
+ 23146 127
+ 17 23174
= 23175 25
+ 23146 1
+ 18913 1
+ 23145 23178
= 23177 23179
* 112 17927
+ 23181 5
+ 23182 1
+ 23181 8
= 23183 23184
all 23185
spec 23 23129 2753
spec 23186 486 23187
spec 23180 112 23188
refl 23173
law 23190
subst 23176 23172 23131 23189 23191
+ 23147 1
+ 17 23177
= 23193 23194
+ 112 8
= 159 23196
all 23197
spec 23 5 2753
spec 23198 23138 23199
spec 23195 112 23200
subst 23171 23173 23132 23192 23201
refl 23167
law 23203
subst 23170 23166 23132 23202 23204
+ 23148 1
+ 1088 23193
= 23206 23207
spec 17545 23139 17546
spec 23208 112 23209
subst 23165 23167 23133 23205 23210
refl 23160
law 23212
subst 23164 23159 23133 23211 23213
+ 23149 1
+ 23144 23206
= 23215 23216
* 17 17927
+ 23218 5
+ 23219 1
+ 23218 8
= 23220 23221
all 23222
spec 23 23128 2753
spec 23223 23140 23224
spec 23217 112 23225
subst 23158 23160 23134 23214 23226
refl 23154
law 23228
subst 23157 23153 23134 23227 23229
+ 23150 1
+ 5 23215
= 23231 23232
spec 23 1 2753
spec 22 23141 23234
spec 23233 112 23235
subst 23152 23154 23135 23230 23236
= 23111 7718
= 23110 1
+ 17796 359
+ 51 23240
* 13 23241
+ 5 17
+ 17803 750
+ 51 23244
* 23243 23245
= 23246 1
+ 23128 11979
+ 1 23248
+ 23249 23139
+ 23144 1088
+ 5 23251
+ 23252 23147
= 23253 1
+ 23248 23139
+ 1 23255
+ 23251 23147
+ 5 23257
= 23258 8
+ 23251 1
+ 23144 11962
= 23260 23261
spec 23223 11979 23224
spec 23262 23139 23263
refl 23256
law 23265
subst 23259 23255 23141 23264 23266
+ 23252 1
+ 5 23260
= 23268 23269
spec 22 23248 23234
spec 23270 23139 23271
subst 23254 23256 23142 23267 23272
* 1 23241
* 5 23241
+ 23274 23275
* 5 23245
* 17 23245
+ 23277 23278
= 23279 1
+ 23249 23275
+ 23252 23278
= 23282 23268
= 23278 1
* 5 51
* 5 23240
+ 23285 23286
* 17 23244
+ 9920 23288
= 23289 1
+ 5 23286
+ 17 23288
= 23292 25
+ 17803 1
* 17 23294
+ 23145 70
= 23295 23296
* 112 8
+ 148 313
= 23298 23299
all 23300
spec 74 5 2753
spec 23301 17796 23302
spec 23297 359 23303
refl 23291
law 23305
subst 23293 23286 23138 23304 23306
+ 1 23288
= 23289 23308
refl 23287
law 23310
subst 23309 23285 5 18189 23311
subst 23290 23291 23139 23307 23312
* 17 219
+ 9920 70
= 23314 23315
spec 23301 51 23302
spec 23316 23240 23317
subst 23284 23287 23139 23313 23318
refl 23281
law 23320
subst 23283 23275 23139 23319 23321
+ 1 23278
= 23279 23323
= 23277 1
* 1 23240
+ 52 23326
* 5 23244
+ 23285 23328
= 23329 1
+ 1 23326
+ 5 23328
= 23332 8
* 5 23294
+ 23144 59
= 23334 23335
spec 74 1 2753
spec 73 17796 23337
spec 23336 359 23338
refl 23331
law 23340
subst 23333 23326 23248 23339 23341
+ 1 23328
= 23329 23343
spec 53 1 2753
refl 23327
law 23346
subst 23344 52 1 23345 23347
subst 23330 23331 23249 23342 23348
* 5 219
+ 23285 59
= 23350 23351
spec 73 51 23337
spec 23352 23240 23353
subst 23325 23327 23249 23349 23354
refl 23276
law 23356
subst 23324 23274 23249 23355 23357
subst 23280 23281 23250 23322 23358
* 23243 1
+ 59 70
= 23360 23361
spec 80 1 2753
spec 79 5 23363
spec 23362 23241 23364
subst 23247 23276 23250 23359 23365
subst 23247 23250 23142 23273 23366
* 13 21716
* 23243 21747
= 23369 23360
= 21747 1
+ 23240 51
+ 23244 51
= 23373 1
+ 51 359
+ 17796 23375
+ 17803 219
+ 51 23294
= 23377 23378
+ 17927 8
+ 17927 1
+ 5 23381
= 23380 23382
all 23383
spec 34 17796 2753
spec 23384 51 23385
spec 23379 359 23386
+ 17796 18498
+ 750 51
+ 17803 23389
= 23390 23294
spec 17689 51 17690
refl 23388
law 23393
subst 23391 18498 23375 23392 23394
+ 23244 1
+ 17803 2542
= 23396 23397
+ 17927 5
+ 23399 1
= 23400 23380
all 23401
spec 23 17796 2753
spec 23402 359 23403
spec 23398 51 23404
subst 23374 23388 23376 23395 23405
subst 23374 23376 23241 23387 23406
s 23240
= 1 23373
+ 23240 0
s 23410
+ 23244 0
s 23412
= 23413 193
add0 23240
law 23415
refl 23411
law 23417
subst 23414 23410 23240 23416 23418
addS 23240 0
law 23420
subst 23374 23411 23408 23419 23421
refl 23372
law 23423
subst 23409 23372 23408 23422 23424
= 21747 193
= 21746 1
* 18485 359
* 23375 750
= 23429 1
+ 359 17796
spec 17689 17796 17690
+ 7692 17796
+ 7763 17803
+ 1 17803
= 23434 23435
refl 23433
law 23437
subst 23436 7692 359 8648 23438
* 23375 1
+ 55 12423
= 23440 23441
spec 9997 127 9998
spec 23442 359 23443
subst 23430 23433 23431 23439 23444
subst 23430 23431 23240 23432 23445
= 21746 17519
= 360 1
= 1 18498
= 18498 1
= 18114 193
refl 7728
law 23452
subst 23451 7727 127 8683 23453
addS 127 0
law 23455
subst 23450 7728 357 23454 23456
refl 7722
law 23458
subst 23449 7722 357 23457 23459
subst 23448 7722 18485 18501 23460
refl 21715
law 23462
subst 23447 357 18485 23461 23463
subst 23427 23428 23240 23446 23464
refl 21716
law 23466
subst 23426 21715 23240 23465 23467
subst 23371 23408 23372 23425 23468
subst 23371 23372 23241 23407 23469
refl 23368
law 23471
subst 23370 21716 23241 23470 23472
= 23110 21752
spec 11646 1 11647
refl 23106
law 23476
subst 23474 8 13 23475 23477
subst 23239 23368 23242 23473 23478
subst 23239 23242 23142 23367 23479
refl 23107
law 23481
subst 23238 23106 23142 23480 23482
subst 23137 23143 23135 23237 23483
subst 23136 23107 23135 23484 23482
+ 23132 23249
+ 18913 127
+ 23145 23487
+ 17 23488
+ 23489 23252
= 23490 1
+ 11979 23131
+ 23128 23492
+ 1 23493
+ 5 23494
+ 1088 23488
+ 23144 23496
+ 5 23497
+ 17 23498
= 23499 1
+ 5 23493
+ 1 23501
+ 17 23497
+ 5 23503
= 23504 8
= 23503 1
+ 5 23492
+ 23128 23507
+ 17 23496
+ 23144 23509
= 23510 23163
+ 17 11962
= 23512 17540
+ 5 113
= 23196 23514
all 23515
spec 34 5 2753
spec 23516 11979 23517
spec 23513 23131 23518
refl 23508
law 23520
subst 23511 23507 23133 23519 23521
+ 17 23163
+ 23144 25
= 23523 23524
spec 23516 23128 23517
spec 23525 23492 23526
subst 23506 23508 23134 23522 23527
refl 23502
law 23529
subst 23505 23501 23134 23528 23530
spec 23516 1 23517
spec 32 23493 23532
subst 23500 23502 23135 23531 23533
+ 23131 23249
+ 5 23535
+ 23488 23252
+ 17 23537
= 23538 25
= 23537 1
+ 11979 23130
+ 23128 23541
+ 1 23542
+ 23129 23543
+ 1088 23487
+ 23144 23545
+ 5 23546
+ 23145 23547
= 23548 1
+ 23129 23542
+ 1 23550
+ 23145 23546
+ 5 23552
= 23553 8
= 23552 1
+ 23129 23541
+ 23128 23556
+ 23145 23545
+ 23144 23558
= 23559 23163
+ 23145 11962
+ 23145 1
+ 1088 23562
= 23561 23563
+ 23181 1
+ 5 23565
= 23184 23566
all 23567
spec 34 23129 2753
spec 23568 11979 23569
spec 23564 23130 23570
refl 23557
law 23572
subst 23560 23556 23492 23571 23573
+ 23145 23163
+ 23144 23562
= 23575 23576
spec 23568 23128 23569
spec 23577 23541 23578
subst 23555 23557 23493 23574 23579
refl 23551
law 23581
subst 23554 23550 23493 23580 23582
+ 23145 8
+ 5 23562
= 23584 23585
spec 23568 1 23569
spec 23586 23542 23587
subst 23549 23551 23494 23583 23588
+ 23130 23249
+ 23129 23590
+ 23487 23252
+ 23145 23592
= 23593 23562
= 23592 1
+ 11979 112
+ 23128 23596
+ 1 23597
+ 486 23598
+ 1088 127
+ 23144 23600
+ 5 23601
+ 18913 23602
= 23603 1
+ 486 23597
+ 1 23605
+ 18913 23601
+ 5 23607
= 23608 8
= 23607 1
+ 486 23596
+ 23128 23611
+ 18913 23600
+ 23144 23613
= 23614 23163
+ 18913 11962
+ 1088 23178
= 23616 23617
+ 13648 8
+ 13648 1
+ 5 23620
= 23619 23621
all 23622
spec 34 486 2753
spec 23623 11979 23624
spec 23618 112 23625
refl 23612
law 23627
subst 23615 23611 23541 23626 23628
+ 18913 23163
+ 23144 23178
= 23630 23631
spec 23623 23128 23624
spec 23632 23596 23633
subst 23610 23612 23542 23629 23634
refl 23606
law 23636
subst 23609 23605 23542 23635 23637
+ 18913 8
+ 5 23178
= 23639 23640
spec 23623 1 23624
spec 23641 23597 23642
subst 23604 23606 23543 23638 23643
+ 112 23249
+ 486 23645
+ 127 23252
+ 18913 23647
= 23648 23178
= 23647 1
+ 112 23248
+ 1 23651
+ 127 23251
+ 5 23653
= 23654 8
= 23653 1
+ 112 11979
+ 23128 23657
+ 127 1088
+ 23144 23659
= 23660 23163
spec 7719 11979 7720
refl 23658
law 23663
subst 23661 23657 23596 23662 23664
+ 127 23163
+ 23144 128
= 23666 23667
+ 359 8
+ 5 2244
= 23669 23670
all 23671
spec 34 112 2753
spec 23672 23128 23673
spec 23668 11979 23674
subst 23656 23658 23597 23665 23675
refl 23652
law 23677
subst 23655 23651 23597 23676 23678
spec 23672 1 23673
spec 18492 23248 23680
subst 23650 23652 23598 23679 23681
refl 23646
law 23683
subst 23649 23645 23598 23682 23684
+ 23487 1
+ 18913 128
= 23686 23687
+ 13648 5
+ 23689 1
= 23690 23619
all 23691
spec 23 486 2753
spec 23692 112 23693
spec 23688 23249 23694
subst 23595 23646 23599 23685 23695
subst 23595 23599 23543 23644 23696
refl 23591
law 23698
subst 23594 23590 23543 23697 23699
+ 23488 1
+ 23145 23686
= 23701 23702
spec 23186 23130 23187
spec 23703 23249 23704
subst 23540 23591 23544 23700 23705
subst 23540 23544 23494 23589 23706
refl 23536
law 23708
subst 23539 23535 23494 23707 23709
+ 23489 1
+ 17 23701
= 23711 23712
spec 23198 23131 23199
spec 23713 23249 23714
subst 23491 23536 23495 23710 23715
subst 23491 23495 23135 23534 23716
+ 23132 22280
+ 23489 23120
= 23719 23711
= 23120 1
* 23241 1
* 23245 5
= 23723 1
* 23240 1
+ 55 23725
* 23244 5
+ 452 23727
= 23728 1
+ 1 23725
+ 5 23727
= 23731 8
= 23727 1
* 17796 1
+ 23734 12423
* 17803 5
+ 23736 17017
= 23737 1
+ 23128 12423
+ 23144 17017
= 23740 23163
refl 23739
law 23742
subst 23741 12423 11979 17522 23743
= 23737 17702
= 23736 1
* 127 11979
* 359 1088
= 23748 1
* 17199 359
* 486 1
* 5 12423
= 23751 23752
spec 85 127 18374
spec 23753 359 23754
* 9569 359
* 10349 750
= 23757 17519
spec 17908 1 17909
refl 23756
law 23760
subst 23758 9569 17199 23759 23761
= 1 23757
spec 17972 1 17973
spec 18387 359 23764
subst 23763 23756 23747 23765 23761
subst 23749 23756 23750 23762 23766
subst 23749 23750 23128 23755 23767
* 127 12423
* 359 17017
= 23770 12423
refl 23769
law 23772
subst 23771 12423 11979 17522 23773
spec 17987 1 17988
subst 23746 23769 23747 23774 23775
subst 23746 23747 23128 23768 23776
refl 23735
law 23778
subst 23745 23734 23128 23777 23779
subst 23738 23739 23248 23744 23780
* 23244 1
+ 17985 17518
= 23782 23783
* 23399 1
* 17927 1
+ 23786 59
= 23785 23787
all 23788
spec 80 17796 2753
spec 23789 359 23790
spec 23784 1 23791
subst 23733 23735 23248 23781 23792
refl 23730
law 23794
subst 23732 23725 23248 23793 23795
+ 1 23727
= 23728 23797
refl 23726
law 23799
subst 23798 55 1 14074 23800
subst 23729 23730 23249 23796 23801
* 23245 1
+ 55 23782
= 23803 23804
spec 9997 23240 9998
spec 23805 1 23806
subst 23724 23726 23249 23802 23807
= 23120 64
subst 23809 21716 23241 23470 23123
subst 23721 23722 23249 23808 23810
refl 23718
law 23812
subst 23720 22280 23249 23811 23813
+ 1 23120
= 23126 23815
= 23117 1
= 23117 7718
= 23116 1
= 23116 70
refl 23113
law 23821
subst 23820 21716 23241 23470 23822
subst 23819 23275 23139 23319 23823
refl 23114
law 23825
subst 23818 23113 23139 23824 23826
subst 23817 23166 23132 23202 23827
+ 23114 22280
refl 23829
law 23830
subst 23816 23114 23132 23828 23831
subst 23127 23718 23486 23814 23832
subst 23127 23486 23135 23717 23833
subst 23127 23135 23107 23485 23834
subst 23119 22280 17 23125 23835
subst 23112 23114 750 23115 23836
mp 23108 23109 23837
intro 23838
mp 23105 2753 23839
intro 23840
gen 23841
mp 23099 2753 23842
intro 23843
dne 23844
mp 23096 2753 23845
intro 23846
gen 23847
mp 707 23091 23848
intro 23849
dne 23850
mp 721 23085 23851
intro 23852
intro 23853
intro 23854
gen 23855
gen 23856
gen 23857
gen 23858
gen 23859
mp 731 23078 23860
intro 23861
* 878 386
+ 112 23863
= 23864 1
* 1 1921
* 1 11521
* 112 112
* 17 23868
* 1 23869
+ 17 11521
+ 5 23871
+ 23870 23872
+ 23867 23873
+ 23866 23874
+ 64 23875
* 5 386
+ 23877 112
* 23878 357
+ 23879 17
= 1 23880
= 23880 1
+ 23870 23871
+ 23867 23883
+ 23866 23884
+ 64 23885
+ 23886 5
* 5 17829
* 5 14297
* 127 127
* 112 23890
* 5 23891
+ 112 14297
+ 23892 23893
+ 23889 23894
+ 23888 23895
+ 2139 23896
+ 23897 17
= 23898 1
+ 23885 5
+ 64 23900
+ 23896 17
+ 2139 23902
= 23903 11520
= 23902 1
+ 23884 5
+ 23866 23906
+ 23895 17
+ 23888 23908
+ 23888 1
= 23909 23910
= 23908 1
+ 23883 5
+ 23867 23913
+ 23894 17
+ 23889 23915
+ 23889 1
= 23916 23917
= 23915 1
+ 23871 5
+ 23870 23920
+ 23893 17
+ 23892 23922
+ 23892 1
= 23923 23924
= 23922 1
+ 5 11521
+ 17 23927
+ 112 25
+ 17 113
= 23929 23930
spec 18493 5 18494
spec 23931 11521 23932
+ 11521 5
+ 17 23934
+ 14297 17
+ 112 23936
= 23937 113
+ 1 14297
= 16530 23939
spec 15 11521 2753
spec 23940 5 23941
refl 23935
law 23943
subst 23938 23934 23927 23942 23944
+ 23893 1
+ 112 16530
= 23946 23947
spec 18510 11521 18511
spec 23948 5 23949
subst 23926 23935 23928 23945 23950
subst 23926 23928 23872 23933 23951
refl 23921
law 23953
subst 23925 23920 23872 23952 23954
+ 23894 1
+ 23892 23946
= 23956 23957
* 359 359
* 127 23959
* 17 23960
+ 23961 5
+ 23962 1
+ 23961 8
= 23963 23964
all 23965
spec 23 23870 2753
spec 23966 23871 23967
spec 23958 5 23968
subst 23919 23921 23873 23955 23969
refl 23914
law 23971
subst 23918 23913 23873 23970 23972
+ 23895 1
+ 23889 23956
= 23974 23975
+ 17808 1
+ 17797 8
= 23977 23978
all 23979
spec 23 23867 2753
spec 23980 23883 23981
spec 23976 5 23982
subst 23912 23914 23874 23973 23983
refl 23907
law 23985
subst 23911 23906 23874 23984 23986
+ 23896 1
+ 23888 23974
= 23988 23989
* 17 1009
+ 23991 5
+ 23992 1
+ 23991 8
= 23993 23994
all 23995
spec 23 23866 2753
spec 23996 23884 23997
spec 23990 5 23998
subst 23905 23907 23875 23987 23999
refl 23901
law 24001
subst 23904 23900 23875 24000 24002
+ 23897 1
+ 2139 23988
= 24004 24005
+ 23934 1
+ 11521 8
= 24007 24008
all 24009
spec 23 64 2753
spec 24010 23885 24011
spec 24006 5 24012
subst 23899 23901 23876 24003 24013
= 23880 42
= 23879 1
+ 23867 17
+ 64 24017
* 24018 7714
+ 23889 112
+ 2139 24020
* 24021 18485
= 24022 1
+ 64 23866
+ 24024 23884
+ 2139 23888
+ 24026 1
+ 2139 23910
= 24027 24028
spec 24010 23866 24011
spec 24029 23884 24030
* 64 7714
* 24017 7714
+ 24032 24033
* 2139 18485
* 24020 18485
+ 24035 24036
= 24037 1
+ 24024 24033
+ 24026 24036
= 24040 24027
= 24036 1
+ 23867 23870
+ 24043 23871
+ 23889 23892
+ 24045 1
+ 23889 23924
= 24046 24047
spec 23980 23870 23981
spec 24048 23871 24049
* 23867 7714
* 17 7714
+ 24051 24052
* 23889 18485
* 112 18485
+ 24054 24055
= 24056 1
+ 24043 24052
+ 24045 24055
= 24059 24046
= 24055 1
+ 9920 11521
+ 9922 14297
= 24063 23939
refl 24062
law 24065
subst 24064 9920 17 9928 24066
spec 9940 112 9946
subst 24061 24062 23871 24067 24068
refl 24058
law 24070
subst 24060 24052 23871 24069 24071
+ 1 24055
= 24056 24073
= 24054 1
* 23867 51
* 23867 112
+ 24076 24077
* 23889 51
* 23889 127
+ 24079 24080
= 24081 1
+ 23867 24077
+ 23889 24080
= 24084 23917
= 24080 1
* 11521 112
* 1 24087
* 14297 127
* 5 24089
= 24090 59
* 14297 1
* 112 9569
= 24092 24093
spec 17858 112 17859
spec 24094 112 24095
refl 24088
law 24097
subst 24091 24087 23869 24096 24098
* 23889 1
* 5 24092
= 24100 24101
spec 85 11521 18374
spec 24102 112 24103
subst 24086 24088 23870 24099 24104
refl 24083
law 24106
subst 24085 24077 23870 24105 24107
+ 1 24080
= 24081 24109
spec 53 23867 2753
refl 24078
law 24112
subst 24110 24076 23867 24111 24113
subst 24082 24083 24043 24108 24114
* 23889 219
+ 24079 24100
= 24116 24117
* 17797 8
* 17797 5
* 17797 1
+ 24120 24121
= 24119 24122
all 24123
spec 74 23867 2753
spec 24124 51 24125
spec 24118 112 24126
subst 24075 24078 24043 24115 24127
refl 24053
law 24129
subst 24074 24051 24043 24128 24130
subst 24057 24058 24044 24072 24131
* 24020 1
+ 24100 313
= 24133 24134
* 17808 1
+ 24121 59
= 24136 24137
all 24138
spec 80 23867 2753
spec 24139 17 24140
spec 24135 7714 24141
subst 24042 24053 24044 24132 24142
subst 24042 24044 23884 24050 24143
refl 24039
law 24145
subst 24041 24033 23884 24144 24146
+ 1 24036
= 24037 24148
= 24035 1
* 64 51
* 64 112
+ 24151 24152
* 2139 51
* 2139 127
+ 24154 24155
= 24156 1
+ 64 24152
+ 2139 24155
= 24159 11520
* 2139 1
* 5 70
= 24161 24162
spec 85 5 18374
spec 24163 112 24164
refl 24158
law 24166
subst 24160 24152 23866 24165 24167
+ 1 24155
= 24156 24169
spec 53 64 2753
refl 24153
law 24172
subst 24170 24151 64 24171 24173
subst 24157 24158 24024 24168 24174
* 2139 219
+ 24154 24161
= 24176 24177
* 11521 8
* 11521 5
* 11521 1
+ 24180 24181
= 24179 24182
all 24183
spec 74 64 2753
spec 24184 51 24185
spec 24178 112 24186
subst 24150 24153 24024 24175 24187
refl 24034
law 24189
subst 24149 24032 24024 24188 24190
subst 24038 24039 24025 24147 24191
* 24021 1
+ 24161 24133
= 24193 24194
* 23934 1
+ 24181 59
= 24196 24197
all 24198
spec 80 64 2753
spec 24199 24017 24200
spec 24195 7714 24201
subst 24023 24034 24025 24192 24202
subst 24023 24025 23886 24031 24203
* 24018 231
* 24021 357
= 24206 24193
refl 24205
law 24208
subst 24207 231 7714 7749 24209
* 1 357
= 23879 24211
= 23878 1
+ 64 23867
+ 24214 17
+ 2139 23889
+ 24216 1
+ 2139 23917
= 24217 24218
spec 24010 23867 24011
spec 24219 17 24220
= 23878 11623
= 23877 1
* 1 23927
* 5 25
+ 2139 59
= 24225 24226
spec 73 5 23337
spec 24227 11521 24228
= 23877 59
= 386 1
= 386 42
spec 18378 17 18379
refl 687
law 24234
subst 24232 279 11521 24233 24235
subst 24231 23934 23927 23942 24236
refl 690
law 24238
subst 24230 687 23927 24237 24239
subst 24223 24224 24214 24229 24240
refl 691
law 24242
subst 24222 690 24214 24241 24243
subst 24213 24215 24018 24221 24244
refl 692
law 24246
subst 24212 691 24018 24245 24247
subst 24016 24205 24019 24210 24248
subst 24016 24019 23886 24204 24249
refl 693
law 24251
subst 24015 692 23886 24250 24252
subst 23882 23887 23876 24014 24253
subst 23881 693 23876 24254 24252
+ 23870 23927
+ 23867 24256
+ 23866 24257
+ 64 24258
+ 17 24259
+ 17 14297
+ 23892 24261
+ 23889 24262
+ 23888 24263
+ 2139 24264
+ 112 24265
= 24266 1
+ 17 24258
+ 64 24268
+ 112 24264
+ 2139 24270
= 24271 11520
= 24270 1
+ 17 24257
+ 23866 24274
+ 112 24263
+ 23888 24276
= 24277 23910
= 24276 1
+ 17 24256
+ 23867 24280
+ 112 24262
+ 23889 24282
= 24283 23917
= 24282 1
+ 23870 23928
+ 112 24261
+ 23892 24287
= 24288 23924
refl 24286
law 24290
subst 24289 23928 23872 23933 24291
+ 112 23924
+ 23892 113
= 24293 24294
spec 18493 23870 18494
spec 24295 23927 24296
subst 24285 24286 23873 24292 24297
refl 24281
law 24299
subst 24284 24280 23873 24298 24300
+ 112 23917
+ 23889 113
= 24302 24303
spec 18493 23867 18494
spec 24304 24256 24305
subst 24279 24281 23874 24301 24306
refl 24275
law 24308
subst 24278 24274 23874 24307 24309
+ 112 23910
+ 23888 113
= 24311 24312
spec 18493 23866 18494
spec 24313 24257 24314
subst 24273 24275 23875 24310 24315
refl 24269
law 24317
subst 24272 24268 23875 24316 24318
+ 112 11520
+ 2139 113
= 24320 24321
spec 18493 64 18494
spec 24322 24258 24323
subst 24267 24269 23876 24319 24324
= 23864 113
= 23863 1
+ 1 1209
+ 51 24328
* 24329 23927
+ 5 1969
+ 51 24331
* 24332 24261
= 24333 1
+ 23866 24043
+ 64 24335
+ 23927 24336
+ 23888 24045
+ 2139 24338
+ 24261 24339
= 24340 1
+ 23870 11521
+ 23867 24342
+ 23866 24343
+ 64 24344
+ 5 24345
+ 23892 14297
+ 23889 24347
+ 23888 24348
+ 2139 24349
+ 17 24350
= 24351 1
+ 5 24344
+ 64 24353
+ 17 24349
+ 2139 24355
= 24356 11520
= 24355 1
+ 5 24343
+ 23866 24359
+ 17 24348
+ 23888 24361
= 24362 23910
= 24361 1
+ 5 24342
+ 23867 24365
+ 17 24347
+ 23889 24367
= 24368 23917
+ 17 23924
+ 23892 25
= 24370 24371
spec 23516 23870 23517
spec 24372 11521 24373
refl 24366
law 24375
subst 24369 24365 24256 24374 24376
+ 17 23917
+ 23889 25
= 24378 24379
spec 23516 23867 23517
spec 24380 24342 24381
subst 24364 24366 24257 24377 24382
refl 24360
law 24384
subst 24363 24359 24257 24383 24385
+ 17 23910
+ 23888 25
= 24387 24388
spec 23516 23866 23517
spec 24389 24343 24390
subst 24358 24360 24258 24386 24391
refl 24354
law 24393
subst 24357 24353 24258 24392 24394
+ 17 11520
+ 2139 25
= 24396 24397
spec 23516 64 23517
spec 24398 24344 24399
subst 24352 24354 24259 24395 24400
+ 11521 24336
+ 5 24402
+ 14297 24339
+ 17 24404
= 24405 25
= 24404 1
+ 11521 24335
+ 64 24408
+ 14297 24338
+ 2139 24410
= 24411 11520
= 24410 1
+ 11521 24043
+ 23866 24414
+ 14297 24045
+ 23888 24416
= 24417 23910
= 24416 1
+ 11521 23870
+ 23867 24420
+ 14297 23892
+ 23889 24422
= 24423 23917
spec 23940 23870 23941
refl 24421
law 24426
subst 24424 24420 24342 24425 24427
+ 14297 23917
+ 23889 16530
= 24429 24430
+ 17796 8
+ 17796 1
+ 5 24433
= 24432 24434
all 24435
spec 34 11521 2753
spec 24436 23867 24437
spec 24431 23870 24438
subst 24419 24421 24343 24428 24439
refl 24415
law 24441
subst 24418 24414 24343 24440 24442
+ 14297 23910
+ 23888 16530
= 24444 24445
spec 24436 23866 24437
spec 24446 24043 24447
subst 24413 24415 24344 24443 24448
refl 24409
law 24450
subst 24412 24408 24344 24449 24451
+ 14297 11520
+ 2139 16530
= 24453 24454
spec 24436 64 24437
spec 24455 24335 24456
subst 24407 24409 24345 24452 24457
refl 24403
law 24459
subst 24406 24402 24345 24458 24460
+ 24261 1
+ 17 16530
= 24462 24463
spec 23198 11521 23199
spec 24464 24336 24465
subst 24341 24403 24346 24461 24466
subst 24341 24346 24259 24401 24467
* 51 23927
* 24328 23927
+ 24469 24470
* 51 24261
* 24331 24261
+ 24472 24473
= 24474 1
+ 23927 24470
+ 24261 24473
= 24477 24462
= 24473 1
+ 23866 23870
+ 24214 24480
+ 23888 23892
+ 24216 24482
= 24483 1
+ 23867 24480
+ 64 24485
+ 23889 24482
+ 2139 24487
= 24488 11520
+ 23889 23910
+ 23888 23917
= 24490 24491
+ 17797 1
+ 5 24493
= 23978 24494
all 24495
spec 34 23867 2753
spec 24496 23866 24497
spec 24492 23870 24498
refl 24486
law 24500
subst 24489 24485 24335 24499 24501
spec 24219 24480 24220
subst 24484 24486 24336 24502 24503
* 1209 23927
+ 24224 24505
* 5 24261
* 1969 24261
+ 24507 24508
= 24509 1
+ 24214 24505
+ 24216 24508
= 24512 24217
= 24508 1
* 1209 5
* 1209 11521
+ 24515 24516
* 1969 17
* 1969 14297
+ 24518 24519
= 24520 1
+ 23866 24516
+ 23888 24519
= 24523 23910
= 24519 1
* 112 11521
* 1 24526
* 127 14297
* 5 24528
= 24529 59
= 24528 1
* 279 112
* 385 127
= 24533 17199
refl 24532
law 24535
subst 24534 279 11521 24233 24536
= 1 24533
* 385 1
* 127 313
= 24539 24540
spec 18388 17 18389
spec 24541 112 24542
subst 24538 24532 24526 24543 24536
subst 24531 24532 24087 24537 24544
subst 24531 24087 23869 24096 24545
refl 24527
law 24547
subst 24530 24526 23869 24546 24548
spec 18373 11521 18375
subst 24525 24527 23870 24549 24550
refl 24522
law 24552
subst 24524 24516 23870 24551 24553
+ 1 24519
= 24520 24555
= 24518 1
* 1 148
* 5 146
= 24559 59
spec 18378 5 18379
refl 24558
law 24562
subst 24560 148 1921 24561 24563
spec 18373 5 18375
subst 24557 24558 23866 24564 24565
refl 24517
law 24567
subst 24556 24515 23866 24566 24568
subst 24521 24522 24480 24554 24569
* 1969 25
+ 24518 18371
= 24571 24572
* 13547 8
* 13547 5
* 13547 1
+ 24575 24576
= 24574 24577
all 24578
spec 74 1209 2753
spec 24579 5 24580
spec 24573 11521 24581
subst 24514 24517 24480 24570 24582
refl 24511
law 24584
subst 24513 24505 24480 24583 24585
+ 1 24508
= 24509 24587
refl 24506
law 24589
subst 24588 24224 24214 24229 24590
subst 24510 24511 24481 24586 24591
* 24331 1
+ 59 18371
= 24593 24594
spec 79 1209 23363
spec 24595 23927 24596
subst 24479 24506 24481 24592 24597
subst 24479 24481 24336 24504 24598
refl 24476
law 24600
subst 24478 24470 24336 24599 24601
+ 1 24473
= 24474 24603
= 24472 1
* 51 11521
+ 452 24606
* 51 14297
+ 7791 24608
= 24609 1
+ 5 24606
+ 17 24608
= 24612 25
spec 56 11521 2753
refl 24611
law 24615
subst 24613 24606 11521 24614 24616
+ 1 24608
= 24609 24618
refl 24607
law 24620
subst 24619 452 5 14261 24621
subst 24610 24611 23927 24617 24622
* 51 25
+ 7791 55
= 24624 24625
* 51 8
+ 452 55
= 24627 24628
all 24629
spec 74 51 2753
spec 24630 5 24631
spec 24626 11521 24632
subst 24605 24607 23927 24623 24633
refl 24471
law 24635
subst 24604 24469 23927 24634 24636
subst 24475 24476 24337 24602 24637
* 24332 1
+ 55 24593
= 24639 24640
spec 9997 24328 9998
spec 24641 23927 24642
subst 24334 24471 24337 24638 24643
subst 24334 24337 24259 24468 24644
* 24329 687
* 24332 386
= 24647 24639
refl 24646
law 24649
subst 24648 687 23927 24237 24650
* 1 386
= 23863 24652
= 878 1
+ 24328 51
+ 24331 51
= 24656 1
+ 51 1209
+ 1 24658
+ 5 219
+ 51 8
= 24660 24661
spec 34 1 2753
spec 33 51 24663
spec 24662 1209 24664
+ 1209 51
+ 1 24666
+ 1969 51
+ 5 24668
= 24669 8
+ 1 1969
= 13542 24671
spec 15 1209 2753
spec 24672 51 24673
refl 24667
law 24675
subst 24670 24666 24658 24674 24676
+ 24331 1
+ 5 13542
= 24678 24679
spec 22 1209 23234
spec 24680 51 24681
subst 24657 24667 24659 24677 24682
subst 24657 24659 24329 24665 24683
s 24328
= 1 24656
+ 24328 0
s 24687
+ 24331 0
s 24689
= 24690 193
add0 24328
law 24692
refl 24688
law 24694
subst 24691 24687 24328 24693 24695
addS 24328 0
law 24697
subst 24657 24688 24685 24696 24698
refl 24655
law 24700
subst 24686 24655 24685 24699 24701
= 878 193
= 365 1
* 7714 1
* 18485 5
= 24706 1
+ 55 313
+ 452 395
= 24709 1
+ 1 313
+ 5 395
= 24712 8
refl 24711
law 24714
subst 24713 313 1209 18380 24715
+ 1 395
= 24709 24717
refl 24708
law 24719
subst 24718 55 1 14074 24720
subst 24710 24711 24328 24716 24721
* 18485 1
+ 55 9569
= 24723 24724
spec 9997 112 9998
spec 24725 1 24726
subst 24707 24708 24328 24722 24727
= 365 64
refl 236
law 24730
subst 24729 231 7714 7749 24731
subst 24704 24705 24328 24728 24732
refl 686
law 24734
subst 24703 236 24328 24733 24735
subst 24654 24685 24655 24702 24736
subst 24654 24655 24329 24684 24737
refl 688
law 24739
subst 24653 686 24329 24738 24740
subst 24327 24646 24330 24651 24741
subst 24327 24330 24259 24645 24742
refl 689
law 24744
subst 24326 688 24259 24743 24745
subst 23865 24260 23876 24325 24746
subst 23865 23876 693 24255 24747
gen 24748
gen 24749
gen 24750
gen 24751
mp 698 23862 24752
intro 24753
imp 253 22680
all 24755
imp 24756 89
all 24757
imp 24758 89
imp 204 24759
all 24760
spec 24760 1 2753
mp 92 24762 14024
intro 24763
imp 235 22680
all 24765
imp 24766 89
all 24767
imp 24768 89
imp 336 24769
imp 24760 24770
all 24771
imp 7419 676
all 24773
imp 24774 89
all 24775
imp 24776 89
imp 97 24777
ind 24760
* 6 112
s 24780
* 24781 1
* 472 0
s 24783
= 24782 24784
imp 24785 89
all 24786
imp 24787 89
imp 7419 24788
all 24789
spec 24775 0 2753
mp 24790 24791 7443
intro 24792
intro 24793
mp 24778 24779 24794
spec 22239 5 22240
mp 102 24796 22242
mp 336 24797 2753
mp 204 2753 24798
= 7 357
imp 24800 89
all 24801
imp 24802 89
* 21747 17
s 24804
= 22690 24805
imp 24806 89
all 24807
imp 24808 89
imp 24803 24809
all 24810
imp 24811 89
all 24812
imp 24813 89
* 630 5
= 24815 22877
imp 24816 89
all 24817
imp 24818 89
imp 24819 89
all 24820
* 752 5
= 24822 22888
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 278 24829
imp 7783 24830
imp 21745 24831
imp 2230 24832
imp 7105 21791
imp 223 24834
all 24835
* 897 5
s 22913
= 24837 24838
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 336 24845
imp 10681 24846
imp 24836 24847
imp 1451 24848
all 24849
= 59 902
imp 24851 89
all 24852
imp 24853 89
imp 614 24854
imp 223 24855
all 24856
* 930 5
* 21055 1
s 24859
= 24858 24860
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
all 24865
imp 24866 89
imp 336 24867
imp 625 24868
imp 24857 24869
imp 2760 24870
all 24871
all 24872
spec 646 112 2753
spec 24873 17 24874
spec 24850 17 24875
spec 24833 5 24876
mp 610 24877 2753
mp 621 24878 2753
mp 11316 24879 11343
mp 952 24880 2753
= 7 360
imp 24882 89
all 24883
imp 24884 89
* 23018 17
s 24886
= 23046 24887
imp 24888 89
all 24889
imp 24890 89
imp 24885 24891
all 24892
imp 24893 89
all 24894
imp 24895 89
= 7 1001
imp 24897 89
all 24898
imp 24899 89
* 21990 1
* 22021 17
s 24902
= 24901 24903
imp 24904 89
all 24905
imp 24906 89
imp 24900 24907
all 24908
imp 24909 89
all 24910
imp 24911 89
* 127 24887
+ 24913 17
* 23018 24914
s 24915
= 23046 24916
imp 24917 89
all 24918
imp 24919 89
imp 24885 24920
all 24921
* 17 22877
+ 24923 1
spec 24910 24924 2753
* 930 1
= 24926 5
imp 24927 89
all 24928
imp 24929 89
s 23120
* 22739 24931
* 112 24931
+ 24933 5
* 21747 24934
s 24935
= 1 24916
* 23018 1
s 24938
* 127 24939
+ 24940 1
* 23018 24941
s 24942
* 23020 24939
= 24943 24944
* 22021 1
s 24946
* 5 24947
+ 24948 1
* 22021 24949
s 24950
* 22021 5
s 24952
* 24953 24947
= 24951 24954
all 24955
spec 657 21747 2753
spec 24956 112 24957
spec 24945 5 24958
refl 24936
law 24960
subst 24937 24936 24932 24959 24961
imp 7476 89
* 23020 24887
= 23046 24964
imp 24965 89
all 24966
imp 24967 89
* 22021 359
s 24969
= 24926 24970
imp 24971 89
all 24972
imp 24973 89
* 24970 5
= 24926 24975
imp 24976 89
all 24977
imp 24978 89
imp 24974 24979
= 22970 17
imp 24981 89
all 24982
imp 24983 89
= 22970 69
imp 24985 89
all 24986
imp 24987 89
imp 24984 24988
all 24989
* 193 750
s 24991
spec 540 24992 2753
spec 24990 22739 24993
spec 24980 24931 24994
= 24901 24970
imp 24996 89
all 24997
imp 24998 89
imp 9016 24999
spec 25000 1 2753
spec 210 1 2753
spec 209 127 25002
spec 217 1 2753
spec 216 127 25004
mp 24885 25005 2753
mp 2296 25003 25006
mp 24963 25007 2753
mp 394 25001 25008
mp 23050 24995 25009
mp 24968 2753 25010
intro 25011
* 22021 112
s 25013
* 24970 25014
= 24901 25015
imp 25016 89
all 25017
imp 25018 89
subst 1748 1 127 2753 7034
* 1001 902
s 25021
* 25022 1
= 25023 5
imp 25024 89
all 25025
imp 25026 89
* 24931 22739
= 1 24964
* 23020 1
* 1 23020
= 25030 25031
spec 66 22739 2753
spec 25032 24931 25033
refl 24932
law 25035
subst 25029 24932 25028 25034 25036
* 21025 1
= 25038 24887
imp 25039 89
all 25040
imp 25041 89
= 25023 25014
imp 25043 89
all 25044
imp 25045 89
* 25014 5
= 25023 25047
imp 25048 89
all 25049
imp 25050 89
imp 25046 25051
* 3524 935
s 25053
* 25054 1
= 25055 17
imp 25056 89
all 25057
imp 25058 89
= 25055 69
imp 25060 89
all 25061
imp 25062 89
imp 25059 25063
all 25064
spec 540 20996 2753
spec 25065 24931 25066
spec 25052 22739 25067
* 20996 17
= 25069 24931
spec 25040 17 2753
mp 25070 25071 2753
intro 25072
mp 25042 25068 25073
subst 25027 25028 24932 25037 25074
subst 25019 127 1 25020 25075
mp 24968 2753 25076
intro 25077
mp 24963 25012 25078
intro 25079
dne 25080
subst 24930 24932 24936 24962 25081
intro 25082
gen 25083
mp 24922 24925 25084
intro 25085
mp 24912 2753 25086
intro 25087
gen 25088
mp 24818 2753 25089
intro 25090
dne 25091
mp 24896 2753 25092
intro 25093
gen 25094
mp 24821 24881 25095
intro 25096
dne 25097
mp 24814 2753 25098
intro 25099
gen 25100
mp 24758 24799 25101
intro 25102
dne 25103
intro 25104
intro 25105
gen 25106
mp 24772 24795 25107
mp 24761 24764 25108
intro 25109
intro 25110
gen 25111
gen 25112
mp 685 24754 25113
intro 25114
s 148
* 17 25116
+ 25117 5
* 112 25118
s 25119
= 25120 1
* 17 17
* 5 25122
* 1 25123
+ 14045 2139
+ 25124 25125
+ 51 25126
s 279
* 25128 25116
= 1 25129
= 25129 1
+ 51 2139
+ 51 14045
* 25132 25133
+ 51 11521
+ 51 1921
* 25135 25136
= 25137 1
+ 25124 2139
+ 25133 25139
* 5 23869
+ 25141 11521
+ 25136 25142
= 25143 1
+ 14045 25139
+ 51 25145
+ 1921 25142
+ 51 25147
= 25148 219
+ 25141 1
+ 1921 25150
+ 1921 1
+ 25141 25152
= 25151 25153
+ 17829 8
+ 5 17901
= 25155 25156
all 25157
spec 34 14045 2753
spec 25158 25124 25159
spec 25154 2139 25160
refl 25146
law 25162
subst 25149 25145 25126 25161 25163
+ 25136 1
+ 51 25152
= 25165 25166
+ 9993 1
= 25168 24661
all 25169
spec 23 51 2753
spec 25170 14045 25171
spec 25167 25139 25172
subst 25144 25146 25127 25164 25173
* 51 25133
* 2139 25133
+ 25175 25176
* 51 25136
* 11521 25136
+ 25178 25179
= 25180 1
+ 25133 25176
+ 25136 25179
= 25183 25165
= 25179 1
+ 2139 25124
spec 11524 25124 11525
* 2139 14045
+ 24154 25188
* 11521 51
* 11521 1921
+ 25190 25191
= 25192 1
+ 2139 25188
+ 11521 25191
= 25195 11522
= 25191 1
* 1 25122
* 5 25198
* 5 23868
* 17 25200
= 25201 1
* 64 25122
spec 24163 25122 24164
* 59 25122
* 69 23868
* 1 23868
= 25206 25207
spec 66 5 2753
spec 14136 1 25209
refl 25205
law 25211
subst 25208 59 64 25210 25212
= 1 25206
* 148 1
* 112 59
= 25215 25216
all 25217
spec 86 5 2753
spec 25218 1 25219
spec 84 25122 25220
subst 25214 25205 25199 25221 25212
subst 25202 25205 25203 25213 25222
subst 25202 25203 25124 25204 25223
* 17 14045
* 5 25225
* 112 1921
* 17 25227
= 25228 70
= 25227 1
* 14045 17
* 1921 1
* 5 313
= 25232 25233
spec 85 17 18374
spec 25234 17 25235
* 70 17
* 148 112
= 25238 1209
refl 25237
law 25240
subst 25239 70 14045 14138 25241
= 1 25238
spec 17858 1 17859
spec 25217 17 25244
subst 25243 25237 25225 25245 25241
subst 25230 25237 25231 25242 25246
subst 25230 25231 25198 25236 25247
refl 25226
law 25249
subst 25229 25225 25198 25248 25250
* 17 313
= 24181 25252
spec 25218 17 25219
spec 25253 14045 25254
subst 25197 25226 25199 25251 25255
subst 25197 25199 25124 25224 25256
refl 25194
law 25258
subst 25196 25188 25124 25257 25259
+ 1 25191
= 25192 25261
spec 53 2139 2753
refl 25189
law 25264
subst 25262 24154 2139 25263 25265
subst 25193 25194 25186 25260 25266
* 11521 219
+ 25190 24181
= 25268 25269
* 14297 8
* 14297 5
+ 25272 24092
= 25271 25273
all 25274
spec 74 2139 2753
spec 25275 51 25276
spec 25270 14045 25277
subst 25185 25189 25186 25267 25278
subst 25185 25186 25139 25187 25279
refl 25182
law 25281
subst 25184 25176 25139 25280 25282
+ 1 25179
= 25180 25284
= 25178 1
* 51 51
* 51 14045
+ 25287 25288
* 51 1921
+ 25287 25290
= 25291 1
+ 51 25288
+ 51 25290
= 25294 219
spec 56 14045 2753
refl 25293
law 25297
subst 25295 25288 14045 25296 25298
+ 1 25290
= 25291 25300
spec 56 51 2753
refl 25289
law 25303
subst 25301 25287 51 25302 25304
subst 25292 25293 25133 25299 25305
* 51 219
+ 25287 55
= 25307 25308
spec 24630 51 24631
spec 25309 14045 25310
subst 25286 25289 25133 25306 25311
refl 25177
law 25313
subst 25285 25175 25133 25312 25314
subst 25181 25182 25140 25283 25315
* 25135 1
+ 55 24181
= 25317 25318
spec 9997 2139 9998
spec 25319 25133 25320
subst 25138 25177 25140 25316 25321
subst 25138 25140 25127 25174 25322
* 25132 648
* 25135 25116
= 25325 25317
= 25116 1
+ 14045 51
+ 1 1921
= 25152 25329
spec 15 14045 2753
spec 25330 51 25331
s 14045
+ 1921 51
= 1 25334
= 25334 1
+ 14045 0
s 25337
+ 1921 0
s 25339
= 25340 193
add0 14045
law 25342
refl 25338
law 25344
subst 25341 25337 14045 25343 25345
addS 14045 0
law 25347
subst 25336 25338 25333 25346 25348
refl 25328
law 25350
subst 25335 25328 25333 25349 25351
= 25116 193
refl 648
law 25354
subst 25353 70 14045 14138 25355
subst 25327 25333 25328 25352 25356
subst 25327 25328 25133 25332 25357
refl 25324
law 25359
subst 25326 648 25133 25358 25360
* 1 25116
= 25129 25362
= 25128 1
+ 2139 51
spec 11524 51 11525
s 2139
+ 11521 51
= 1 25368
= 25368 1
+ 2139 0
s 25371
+ 11521 0
s 25373
= 25374 193
add0 2139
law 25376
refl 25372
law 25378
subst 25375 25371 2139 25377 25379
addS 2139 0
law 25381
subst 25370 25372 25367 25380 25382
refl 25365
law 25384
subst 25369 25365 25367 25383 25385
= 25128 193
refl 653
law 25388
subst 25387 69 2139 11515 25389
subst 25364 25367 25365 25386 25390
subst 25364 25365 25132 25366 25391
refl 654
law 25393
subst 25363 653 25132 25392 25394
subst 25131 25324 25134 25361 25395
subst 25131 25134 25127 25323 25396
subst 25130 654 25127 25397 25394
+ 25126 51
+ 1921 11521
+ 25141 25400
+ 25401 51
= 25402 1
+ 51 25125
+ 25124 25404
+ 25141 219
+ 51 25150
= 25406 25407
* 17 23891
+ 25409 8
+ 25409 1
+ 5 25411
= 25410 25412
all 25413
spec 34 25124 2753
spec 25414 51 25415
spec 25408 25125 25416
+ 25125 51
+ 25124 25418
+ 25400 51
+ 25141 25420
= 25421 25150
= 25420 1
+ 14045 25132
+ 1921 219
= 25425 25166
spec 25158 51 25159
spec 25426 2139 25427
+ 14045 25365
+ 1921 25368
= 25430 25152
refl 25429
law 25432
subst 25431 25365 25132 25366 25433
+ 25400 1
+ 1921 11522
= 25435 25436
+ 17829 5
+ 25438 1
= 25439 25155
all 25440
spec 23 14045 2753
spec 25441 2139 25442
spec 25437 51 25443
subst 25423 25429 25424 25434 25444
subst 25423 25424 25404 25428 25445
refl 25419
law 25447
subst 25422 25418 25404 25446 25448
+ 25401 1
+ 25141 25435
= 25450 25451
+ 25409 5
+ 25453 1
= 25454 25410
all 25455
spec 23 25124 2753
spec 25456 25125 25457
spec 25452 51 25458
subst 25403 25419 25405 25449 25459
subst 25403 25405 25127 25417 25460
s 25126
= 1 25402
+ 25126 0
s 25464
+ 25401 0
s 25466
= 25467 193
add0 25126
law 25469
refl 25465
law 25471
subst 25468 25464 25126 25470 25472
addS 25126 0
law 25474
subst 25403 25465 25462 25473 25475
refl 25399
law 25477
subst 25463 25399 25462 25476 25478
= 25120 193
= 25119 1
* 1 2139
+ 25482 5
+ 1 25483
* 17 25484
* 5 11521
+ 25486 17
+ 5 25487
* 112 25488
= 25489 1
* 17 25483
+ 70 25491
* 112 25487
+ 148 25493
= 25494 1
+ 14045 25491
+ 1921 25493
= 25497 25152
= 25493 1
* 17 25482
+ 25500 69
* 112 25486
+ 25502 279
= 25503 1
+ 25124 69
+ 25141 279
= 25506 25150
refl 25505
law 25508
subst 25507 69 2139 11515 25509
= 25503 11634
= 25502 1
* 17 2139
* 1 25513
* 5 24526
= 25515 59
= 24526 1
* 2139 17
spec 25253 17 25254
* 69 17
= 24532 1209
refl 25520
law 25522
subst 25521 69 2139 11515 25523
= 1 24532
* 279 1
* 112 70
= 25526 25527
spec 17858 5 17859
spec 25528 17 25529
subst 25525 25520 25513 25530 25523
subst 25517 25520 25518 25524 25531
subst 25517 25518 25123 25519 25532
refl 25514
law 25534
subst 25516 25513 25123 25533 25535
* 14045 2139
spec 25234 2139 25235
* 70 2139
* 148 11521
= 25540 23867
refl 25539
law 25542
subst 25541 70 14045 14138 25543
= 1 25540
spec 25217 2139 25244
subst 25545 25539 25500 25546 25543
subst 25512 25539 25537 25544 25547
subst 25512 25537 25514 25538 25548
subst 25512 25514 25124 25536 25549
refl 25501
law 25551
subst 25511 25500 25124 25550 25552
subst 25504 25505 25139 25510 25553
+ 25486 1
* 112 25555
+ 25502 313
= 25556 25557
spec 9944 25482 9945
spec 25558 5 25559
subst 25499 25501 25139 25554 25560
refl 25496
law 25562
subst 25498 25491 25139 25561 25563
+ 1 25493
= 25494 25565
refl 25492
law 25567
subst 25566 70 14045 14138 25568
subst 25495 25496 25145 25564 25569
spec 9944 1 9945
spec 23300 25483 25571
subst 25490 25492 25145 25570 25572
subst 25490 25145 25126 25161 25573
= 25119 313
= 25118 1
+ 25483 1
+ 25487 5
= 25578 1
+ 25482 13
+ 25486 8
+ 5 25555
= 25581 25582
* 17 14297
+ 25584 8
+ 25584 1
+ 5 25586
= 25585 25587
all 25588
spec 34 25482 2753
spec 25589 1 25590
spec 25583 5 25591
+ 25482 8
+ 25486 18
= 25594 25555
refl 25593
law 25596
subst 25595 8 13 23475 25597
+ 25487 1
+ 25486 25
= 25599 25600
+ 25584 5
+ 25602 1
= 25603 25585
all 25604
spec 23 25482 2753
spec 25605 5 25606
spec 25601 1 25607
subst 25579 25593 25580 25598 25608
subst 25579 25580 25484 25592 25609
= 25118 13
= 25117 1
* 5 25133
* 17 25136
= 25614 1
+ 5 25482
spec 11646 25482 11647
* 5 14045
+ 23285 25618
* 17 1921
+ 9920 25620
= 25621 1
+ 5 25618
+ 17 25620
= 25624 25
= 25620 1
* 64 17
spec 24163 17 24164
* 59 17
* 69 112
= 25630 1209
refl 25629
law 25632
subst 25631 59 64 25210 25633
= 1 25630
spec 84 17 25220
subst 25635 25629 25618 25636 25633
subst 25626 25629 25627 25634 25637
subst 25626 25627 25482 25628 25638
refl 25623
law 25640
subst 25625 25618 25482 25639 25641
+ 1 25620
= 25621 25643
refl 25619
law 25645
subst 25644 23285 5 18189 25646
subst 25622 25623 25616 25642 25647
spec 23316 14045 23317
subst 25615 25619 25616 25648 25649
subst 25615 25616 25483 25617 25650
= 25117 70
refl 649
law 25653
subst 25652 648 25133 25358 25654
subst 25612 25613 25483 25651 25655
refl 650
law 25657
subst 25611 649 25483 25656 25658
subst 25576 25577 25484 25610 25659
refl 651
law 25661
subst 25575 650 25484 25660 25662
subst 25481 25485 25126 25574 25663
refl 652
law 25665
subst 25480 651 25126 25664 25666
subst 25121 25462 25399 25479 25667
subst 25121 25399 25127 25461 25668
subst 25121 25127 654 25398 25669
gen 25670
gen 25671
gen 25672
mp 658 25115 25673
intro 25674
* 20384 5
* 20996 1
s 25677
= 25676 25678
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
= 58 359
imp 25686 89
all 25687
spec 21744 193 2753
spec 229 1 2753
mp 229 25689 25690
imp 848 186
imp 9568 25692
spec 7432 17 7433
spec 25693 112 25694
+ 193 5
= 25696 17
spec 251 5 2753
+ 6 17
= 25699 1
+ 51 13
+ 168 5
= 1 25702
= 25702 1
+ 11619 5
= 25705 1
+ 51 18
= 25707 219
refl 24661
law 25709
subst 25708 8 13 23475 25710
+ 11619 1
+ 51 25
= 25712 25713
spec 25170 5 25171
spec 25714 1 25715
subst 25706 24661 25701 25711 25716
= 25702 13
refl 7
law 25719
subst 25718 6 9993 11668 25720
subst 25704 25168 25701 25717 25721
subst 25703 7 25701 25722 25720
+ 219 5
spec 25170 1 25171
spec 25169 5 25725
= 25699 42
refl 25696
law 25728
subst 25727 193 219 14081 25729
subst 25700 25724 25701 25726 25730
subst 25700 25701 7 25723 25731
subst 25700 7 17 2753 25732
mp 25697 25698 25733
intro 25734
mp 253 25695 25735
mp 10602 25736 2753
mp 278 25691 25737
* 21881 5
s 25038
= 25739 25740
imp 25741 89
all 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
* 20384 1
* 20383 20383
* 20383 25749
s 25750
= 25748 25751
imp 25752 89
all 25753
= 219 20383
imp 25755 89
all 25756
imp 25757 89
spec 598 626 2753
= 219 365
imp 25760 89
all 25761
imp 25762 89
imp 223 25763
imp 22826 25764
spec 528 168 2753
spec 25765 359 25766
mp 13365 25767 22856
mp 1451 25768 2753
mp 25758 25759 25769
* 360 902
s 25771
* 25772 5
s 25023
= 25773 25774
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
all 25779
imp 25780 89
* 357 17
* 357 21880
* 25782 25783
+ 25784 5
* 21881 25785
= 25786 25740
imp 25787 89
all 25788
imp 25789 89
* 231 20383
* 10907 25791
+ 25792 1
spec 25779 25793 2753
* 20384 25793
* 20996 25792
s 25796
= 25795 25797
spec 25788 25792 2753
= 25786 1
* 20384 25792
+ 25801 25748
* 21881 25784
+ 25803 25739
= 25804 1
+ 25801 25751
* 21880 21880
* 21880 25807
s 25808
+ 25803 25809
= 25810 1
* 751 25792
s 25812
+ 25801 25813
* 20934 25784
s 25815
+ 25803 25816
= 25817 1
+ 20384 751
* 25819 25792
s 25820
+ 21881 20934
* 25822 25784
s 25823
* 1 25784
s 25825
= 25824 25826
= 1 21025
= 21025 1
+ 231 168
* 25830 750
s 25831
+ 357 231
* 25833 757
s 25834
= 25835 1
+ 20383 751
s 25837
= 1 25822
+ 21881 1
+ 21880 1
s 25841
= 25840 25842
spec 11 20383 2753
spec 25843 751 25844
refl 25819
law 25846
subst 25839 25819 25838 25845 25847
= 25835 193
* 25833 1
+ 368 236
= 25850 25851
+ 360 5
* 25853 1
+ 22461 59
= 25854 25855
all 25856
spec 80 231 2753
spec 25857 168 25858
spec 25852 750 25859
refl 25832
law 25861
subst 25849 25831 25837 25860 25862
subst 25836 25838 25819 25848 25863
s 18268
= 21025 25865
+ 231 17
s 25867
= 1 25833
addS 231 17
law 25870
refl 25830
law 25872
subst 25869 25830 25868 25871 25873
= 360 193
+ 357 112
= 1 25876
refl 25867
law 25878
subst 25877 25867 127 2753 25879
refl 357
law 25881
subst 25875 127 25867 25880 25882
subst 23448 25868 25830 25874 25883
refl 20996
law 25885
subst 25866 357 25830 25884 25886
subst 25829 25832 25819 25864 25887
subst 25828 20996 25819 25888 25886
refl 25821
law 25890
subst 25827 25819 20996 25889 25891
+ 25801 25812
s 25893
+ 25803 25815
s 25895
= 25896 193
= 1 25823
* 25822 1
* 21881 1
* 20934 1
+ 25900 25901
= 25899 25902
+ 25772 5
* 25904 1
* 25772 1
+ 25906 59
= 25905 25907
all 25908
spec 80 20384 2753
spec 25909 751 25910
spec 25903 25792 25911
refl 25820
law 25913
subst 25898 25820 25893 25912 25914
refl 25894
law 25916
subst 25897 25893 25820 25915 25917
addS 25801 25812
law 25919
subst 25818 25894 25821 25918 25920
subst 25818 25821 25797 25892 25921
+ 25803 193
= 25810 25923
= 1 25815
= 25815 1
* 168 10907
* 750 25791
* 25927 25928
* 757 25783
* 1 25930
= 25931 25808
* 231 25782
= 1 25933
= 25933 1
* 168 5
* 231 25936
* 231 17
* 357 25938
= 25939 368
refl 25937
law 25941
subst 25940 25936 750 2753 25942
+ 25486 1921
+ 2139 25944
+ 5 25945
= 1 25939
= 25939 1
+ 5 2139
* 7714 25949
* 18485 23871
= 25951 1
+ 25949 25944
+ 23871 1
+ 17 11522
= 25954 25955
spec 23198 2139 23199
spec 25956 25944 25957
* 51 25949
* 112 25949
+ 25959 25960
* 51 23871
* 127 23871
+ 25962 25963
= 25964 1
+ 25949 25960
+ 23871 25963
= 25967 25954
= 25963 1
+ 1921 25486
= 17901 17830
spec 15 1921 2753
spec 25971 25486 25972
* 112 2139
+ 148 25974
* 127 11521
+ 146 25976
= 25977 1
+ 1921 25974
+ 17829 25976
= 25980 17901
= 25976 1
* 5 279
* 17 385
= 25984 70
refl 25983
law 25986
subst 25985 279 11521 24233 25987
* 1921 17
* 17829 1
* 17 9569
= 25990 25991
spec 25218 112 25219
spec 25992 17 25993
* 148 17
* 146 112
= 25996 1209
refl 25995
law 25998
subst 25997 148 1921 24561 25999
= 1 25996
* 146 1
* 127 70
= 26002 26003
spec 18388 5 18389
spec 26004 17 26005
subst 26001 25995 25974 26006 25999
subst 25982 25995 25989 26000 26007
subst 25982 25989 25983 25994 26008
subst 25982 25983 25486 25988 26009
refl 25979
law 26011
subst 25981 25974 25486 26010 26012
+ 1 25976
= 25977 26014
refl 25975
law 26016
subst 26015 148 1921 24561 26017
subst 25978 25979 25970 26013 26018
* 127 25
+ 146 9569
= 26020 26021
* 359 8
+ 10349 12423
= 26023 26024
all 26025
spec 74 112 2753
spec 26026 5 26027
spec 26022 2139 26028
subst 25969 25975 25970 26019 26029
subst 25969 25970 25944 25973 26030
refl 25966
law 26032
subst 25968 25960 25944 26031 26033
+ 1 25963
= 25964 26035
= 25962 1
* 51 2139
+ 452 26038
+ 7791 24606
= 26040 1
+ 5 26038
+ 17 24606
= 26043 25
spec 56 2139 2753
refl 26042
law 26046
subst 26044 26038 2139 26045 26047
+ 1 24606
= 26040 26049
refl 26039
law 26051
subst 26050 452 5 14261 26052
subst 26041 26042 25949 26048 26053
spec 24626 2139 24632
subst 26037 26039 25949 26054 26055
refl 25961
law 26057
subst 26036 25959 25949 26056 26058
subst 25965 25966 25953 26034 26059
spec 24725 25949 24726
subst 25952 25961 25953 26060 26061
subst 25952 25953 25946 25958 26062
* 7714 25936
* 18485 25938
= 26065 24723
= 25938 1
* 11619 5
* 7714 17
= 26069 1
+ 452 69
+ 7791 279
= 26072 1
+ 5 69
+ 17 279
= 26075 25
refl 26074
law 26077
subst 26076 69 2139 11515 26078
= 26072 11634
refl 26071
law 26081
subst 26080 452 5 14261 26082
subst 26073 26074 25949 26079 26083
= 24705 24708
spec 9997 17 9998
spec 26085 5 26086
subst 26070 26071 25949 26084 26087
= 25938 14045
refl 25936
law 26090
subst 26089 168 11619 18475 26091
subst 26067 26068 25949 26088 26092
refl 26064
law 26094
subst 26066 25936 25949 26093 26095
* 1 25938
= 25939 26097
subst 26098 231 7714 7749 25942
subst 25948 26064 25950 26096 26099
subst 25948 25950 25946 26063 26100
subst 25947 25937 25946 26101 25942
+ 5 1921
* 11619 26103
+ 17 17829
* 7714 26105
= 26106 1
+ 2139 25486
+ 26103 26108
+ 11521 25584
+ 26105 26110
= 26111 1
+ 1921 26108
+ 5 26113
+ 17829 26110
+ 17 26115
= 26116 25
= 26115 1
+ 2139 25970
+ 17829 25584
+ 11521 26120
= 26121 11522
refl 26119
law 26123
subst 26122 25970 25944 25973 26124
+ 17829 11522
+ 11521 17901
= 26126 26127
+ 1009 8
+ 5 17902
= 26129 26130
all 26131
spec 34 1921 2753
spec 26132 2139 26133
spec 26128 25486 26134
subst 26118 26119 25945 26125 26135
refl 26114
law 26137
subst 26117 26113 25945 26136 26138
+ 26105 1
+ 17 17901
= 26140 26141
spec 23198 1921 23199
spec 26142 26108 26143
subst 26112 26114 25946 26139 26144
* 51 26103
* 17 26103
+ 26146 26147
* 51 26105
* 112 26105
+ 26149 26150
= 26151 1
+ 26103 26147
+ 26105 26150
= 26154 26140
= 26150 1
+ 69 25620
* 112 17829
+ 279 26158
= 26159 1
+ 2139 25620
+ 11521 26158
= 26162 11522
= 26158 1
* 2139 112
spec 25253 112 25254
* 279 127
= 26167 17199
refl 25630
law 26169
subst 26168 69 2139 11515 26170
= 1 26167
spec 25528 112 25529
subst 26172 25630 25620 26173 26170
subst 26164 25630 26165 26171 26174
subst 26164 26165 25486 26166 26175
refl 26161
law 26177
subst 26163 25620 25486 26176 26178
+ 1 26158
= 26159 26180
refl 26157
law 26182
subst 26181 69 2139 11515 26183
subst 26160 26161 26108 26179 26184
* 112 25
+ 279 313
= 26186 26187
spec 9944 5 9945
spec 26188 1921 26189
subst 26156 26157 26108 26185 26190
refl 26153
law 26192
subst 26155 26147 26108 26191 26193
+ 1 26150
= 26151 26195
= 26149 1
+ 452 25290
* 51 17829
+ 7791 26199
= 26200 1
+ 5 25290
+ 17 26199
= 26203 25
spec 56 1921 2753
refl 26202
law 26206
subst 26204 25290 1921 26205 26207
+ 1 26199
= 26200 26209
refl 26198
law 26211
subst 26210 452 5 14261 26212
subst 26201 26202 26103 26208 26213
spec 24626 1921 24632
subst 26197 26198 26103 26214 26215
refl 26148
law 26217
subst 26196 26146 26103 26216 26218
subst 26152 26153 26109 26194 26219
spec 26085 26103 26086
subst 26107 26148 26109 26220 26221
subst 26107 26109 25946 26145 26222
* 11619 10907
* 7714 25782
= 26225 24705
= 25782 1
* 7714 5
* 18485 17
= 26229 1
+ 452 148
+ 7791 146
= 26232 1
+ 5 148
+ 17 146
= 26235 25
refl 26234
law 26237
subst 26236 148 1921 24561 26238
+ 1 146
= 26232 26240
refl 26231
law 26242
subst 26241 452 5 14261 26243
subst 26233 26234 26103 26239 26244
spec 24725 5 24726
subst 26230 26231 26103 26245 26246
= 25782 14045
refl 10907
law 26249
subst 26248 231 7714 7749 26250
subst 26227 26228 26103 26247 26251
refl 26224
law 26253
subst 26226 10907 26103 26252 26254
* 1 25782
= 25933 26256
refl 25927
law 26258
subst 26257 168 11619 18475 26259
subst 25935 26224 26104 26255 26260
subst 25935 26104 25946 26223 26261
subst 25935 25946 25937 26102 26262
subst 25935 25937 20383 25943 26263
subst 25934 25927 20383 26264 26259
* 21880 1
= 26266 25808
= 1 25930
= 25930 1
* 750 231
* 26270 20383
* 757 357
* 26272 21880
* 1 21880
= 26273 26274
= 6745 18268
spec 66 750 2753
spec 26276 231 26277
refl 26271
law 26279
subst 26275 26270 20383 26278 26280
= 1 26273
* 26272 1
* 757 368
= 26283 26284
* 2807 1
* 902 59
= 26286 26287
all 26288
spec 86 750 2753
spec 26289 231 26290
spec 26285 20383 26291
subst 26282 26271 25928 26292 26280
subst 26269 26271 25749 26281 26293
refl 25928
law 26295
subst 26268 25928 25749 26294 26296
refl 25750
law 26298
subst 26267 25749 25928 26297 26299
subst 25932 20383 25927 26265 26300
* 25782 1
* 20934 26302
* 25933 6745
= 26303 26304
* 20980 59
* 365 6774
= 26306 26307
all 26308
* 19023 59
* 1182 70
= 26310 26311
all 26312
all 26313
spec 605 168 2753
spec 26314 750 26315
spec 26309 10907 26316
spec 26305 25791 26317
subst 25926 25929 25750 26301 26318
refl 25812
law 26320
subst 25925 25812 25750 26319 26321
refl 25806
law 26323
subst 25924 25750 25812 26322 26324
subst 25811 25814 25797 25922 26325
+ 25803 1
= 25804 26327
refl 25802
law 26329
subst 26328 25748 25751 2753 26330
subst 25805 25806 25797 26326 26331
+ 25784 1
* 21881 26333
+ 25803 25900
= 26334 26335
* 25772 8
+ 25773 25906
= 26337 26338
all 26339
spec 74 20384 2753
spec 26340 25792 26341
spec 26336 1 26342
subst 25800 25802 25797 26332 26343
mp 25798 25799 26344
intro 26345
mp 25790 25794 26346
intro 26347
mp 25781 2753 26348
intro 26349
gen 26350
mp 25754 25770 26351
intro 26352
dne 26353
mp 25747 2753 26354
intro 26355
gen 26356
mp 25688 25738 26357
intro 26358
dne 26359
mp 25685 2753 26360
intro 26361
gen 26362
mp 335 2753 26363
intro 26364
dne 26365
intro 26366
intro 26367
intro 26368
intro 26369
gen 26370
gen 26371
gen 26372
gen 26373
mp 647 25675 26374
intro 26375
* 385 69
= 26377 1
* 112 83
* 112 69
* 127 26380
= 26381 1
* 112 24162
* 146 148
= 1 26384
spec 26004 70 26005
refl 601
law 26387
subst 26385 601 26383 26386 26388
= 26381 9569
= 26380 1
* 17 148
= 1 26392
= 26392 1
= 26392 70
refl 24162
law 26396
subst 26395 70 14045 14138 26397
subst 26394 25618 25482 25639 26398
subst 26393 24162 25482 26399 26397
* 17 64
= 25974 1
* 1 69
= 25983 59
refl 26403
law 26405
subst 26404 69 2139 11515 26406
* 14045 5
spec 25234 5 25235
* 70 5
= 25995 14045
refl 26410
law 26412
subst 26411 70 14045 14138 26413
= 1 25995
spec 25217 5 25244
subst 26415 26410 26401 26416 26413
subst 26402 26410 26408 26414 26417
subst 26402 26408 26403 26409 26418
subst 26402 26403 25482 26407 26419
= 26380 313
refl 83
law 26422
subst 26421 59 64 25210 26423
subst 26391 26401 25482 26420 26424
subst 26391 25482 24162 26400 26425
refl 26379
law 26427
subst 26390 83 24162 26426 26428
subst 26382 26383 601 26389 26429
spec 24541 59 24542
subst 26378 26379 601 26430 26431
gen 26432
gen 26433
gen 26434
gen 26435
mp 606 26376 26436
intro 26437
spec 224 1 2753
mp 223 26439 2753
* 168 1
* 17 25122
s 26442
= 26441 26443
imp 26444 89
all 26445
imp 26446 89
s 59
* 6 26448
= 26449 593
spec 26445 26448 2753
s 64
* 193 26452
* 1 1
* 1 26454
s 26455
= 26453 26456
* 6 5
s 26458
* 13231 26459
= 26460 1
+ 26454 26455
+ 26454 26462
+ 26454 26463
+ 1 26464
+ 1 26465
+ 1 26466
+ 51 26467
+ 51 26468
* 193 193
* 193 26470
s 26471
* 6 6
* 6 26473
s 26474
= 1 26475
= 26475 1
+ 26468 51
+ 591 592
+ 591 26479
+ 591 26480
+ 5 26481
+ 5 26482
+ 5 26483
+ 51 26484
+ 26485 51
= 26486 1
+ 26467 51
+ 51 26488
+ 26484 51
+ 51 26490
= 26491 219
= 26490 1
+ 51 26466
+ 1 26494
spec 24662 26466 24664
+ 26466 51
+ 1 26497
+ 26483 51
+ 5 26499
= 26500 8
= 26499 1
+ 51 26465
+ 1 26503
spec 24662 26465 24664
+ 26465 51
+ 1 26506
+ 26482 51
+ 5 26508
= 26509 8
= 26508 1
+ 51 26464
+ 1 26512
spec 24662 26464 24664
+ 26464 51
+ 1 26515
+ 26481 51
+ 5 26517
= 26518 8
= 26517 1
+ 51 26463
+ 26454 26521
+ 591 219
+ 591 1
+ 51 26524
= 26523 26525
+ 25122 8
+ 25122 1
+ 5 26528
= 26527 26529
all 26530
spec 34 26454 2753
spec 26531 51 26532
spec 26526 26463 26533
+ 26463 51
+ 26454 26535
+ 26480 51
+ 591 26537
= 26538 26524
= 26537 1
+ 51 26462
+ 26454 26541
spec 26526 26462 26533
+ 26462 51
+ 26454 26544
+ 26479 51
+ 591 26546
= 26547 26524
= 26546 1
+ 51 26455
+ 26454 26550
spec 26526 26455 26533
+ 26455 51
+ 26454 26553
+ 592 51
+ 591 26555
= 26556 26524
+ 592 1
+ 1 592
= 26558 26559
spec 15 26455 2753
spec 26560 51 26561
refl 26554
law 26563
subst 26557 26553 26550 26562 26564
+ 26479 1
+ 591 26558
= 26566 26567
+ 25122 5
+ 26569 1
= 26570 26527
all 26571
spec 23 26454 2753
spec 26572 26455 26573
spec 26568 51 26574
subst 26549 26554 26551 26565 26575
subst 26549 26551 26541 26552 26576
refl 26545
law 26578
subst 26548 26544 26541 26577 26579
+ 26480 1
+ 591 26566
= 26581 26582
spec 26572 26462 26573
spec 26583 51 26584
subst 26540 26545 26542 26580 26585
subst 26540 26542 26521 26543 26586
refl 26536
law 26588
subst 26539 26535 26521 26587 26589
+ 26481 1
+ 591 26581
= 26591 26592
spec 26572 26463 26573
spec 26593 51 26594
subst 26520 26536 26522 26590 26595
subst 26520 26522 26512 26534 26596
refl 26516
law 26598
subst 26519 26515 26512 26597 26599
+ 26482 1
+ 5 26591
= 26601 26602
spec 22 26464 23234
spec 26603 51 26604
subst 26511 26516 26513 26600 26605
subst 26511 26513 26503 26514 26606
refl 26507
law 26608
subst 26510 26506 26503 26607 26609
+ 26483 1
+ 5 26601
= 26611 26612
spec 22 26465 23234
spec 26613 51 26614
subst 26502 26507 26504 26610 26615
subst 26502 26504 26494 26505 26616
refl 26498
law 26618
subst 26501 26497 26494 26617 26619
+ 26484 1
+ 5 26611
= 26621 26622
spec 22 26466 23234
spec 26623 51 26624
subst 26493 26498 26495 26620 26625
subst 26493 26495 26468 26496 26626
refl 26489
law 26628
subst 26492 26488 26468 26627 26629
+ 26485 1
+ 51 26621
= 26631 26632
spec 25170 26467 25171
spec 26633 51 26634
subst 26487 26489 26469 26630 26635
s 26468
= 1 26486
+ 26468 0
s 26639
+ 26485 0
s 26641
= 26642 193
add0 26468
law 26644
refl 26640
law 26646
subst 26643 26639 26468 26645 26647
addS 26468 0
law 26649
subst 26487 26640 26637 26648 26650
refl 26478
law 26652
subst 26638 26478 26637 26651 26653
= 26475 193
= 26474 1
+ 1 26454
+ 1 26657
+ 51 26658
* 219 26659
+ 5 591
+ 5 26661
+ 51 26662
* 9993 26663
= 26664 1
+ 1 26463
+ 26659 26666
+ 5 26480
+ 26663 26668
= 26669 1
+ 26658 26666
+ 51 26671
+ 26662 26668
+ 51 26673
= 26674 219
= 26673 1
+ 26657 26666
+ 1 26677
+ 26661 26668
+ 5 26679
= 26680 8
= 26679 1
+ 26454 26666
+ 1 26683
+ 591 26668
+ 5 26685
= 26686 8
+ 591 8
+ 5 26524
= 26688 26689
spec 26531 1 26532
spec 26690 26463 26691
refl 26684
law 26693
subst 26687 26683 26465 26692 26694
+ 26661 1
= 26696 26689
spec 22 26454 23234
spec 26697 26666 26698
subst 26682 26684 26466 26695 26699
refl 26678
law 26701
subst 26681 26677 26466 26700 26702
+ 26662 1
+ 5 26696
= 26704 26705
spec 22 26657 23234
spec 26706 26666 26707
subst 26676 26678 26467 26703 26708
refl 26672
law 26710
subst 26675 26671 26467 26709 26711
+ 26663 1
+ 51 26704
= 26713 26714
spec 25170 26658 25171
spec 26715 26666 26716
subst 26670 26672 26468 26712 26717
* 51 26659
* 1 26659
+ 26719 26720
* 51 26663
* 5 26663
+ 26722 26723
= 26724 1
+ 26659 26720
+ 26663 26723
= 26727 26713
= 26723 1
* 1 26658
+ 52 26730
* 5 26662
+ 23285 26732
= 26733 1
+ 1 26730
+ 5 26732
= 26736 8
= 26732 1
* 1 26657
+ 26454 26739
* 5 26661
+ 591 26741
= 26742 26524
* 5 8
+ 591 59
= 26744 26745
spec 73 1 23337
spec 26746 26454 26747
refl 26740
law 26749
subst 26743 26739 26462 26748 26750
spec 26746 26657 26747
subst 26738 26740 26463 26751 26752
refl 26735
law 26754
subst 26737 26730 26463 26753 26755
+ 1 26732
= 26733 26757
refl 26731
law 26759
subst 26758 52 1 23345 26760
subst 26734 26735 26666 26756 26761
spec 23352 26658 23353
subst 26729 26731 26666 26762 26763
refl 26726
law 26765
subst 26728 26720 26666 26764 26766
+ 1 26723
= 26724 26768
= 26722 1
* 51 26658
+ 25287 26771
* 51 26662
+ 25287 26773
= 26774 1
+ 51 26771
+ 51 26773
= 26777 219
= 26773 1
* 51 26657
+ 55 26780
* 51 26661
+ 452 26782
= 26783 1
+ 1 26780
+ 5 26782
= 26786 8
= 26782 1
* 51 26454
+ 55 26789
* 51 591
+ 452 26791
= 26792 1
+ 1 26789
+ 5 26791
= 26795 8
spec 56 26454 2753
refl 26794
law 26798
subst 26796 26789 26454 26797 26799
+ 1 26791
= 26792 26801
refl 26790
law 26803
subst 26802 55 1 14074 26804
subst 26793 26794 26657 26800 26805
spec 24630 1 24631
spec 24629 26454 26807
subst 26788 26790 26657 26806 26808
refl 26785
law 26810
subst 26787 26780 26657 26809 26811
+ 1 26782
= 26783 26813
refl 26781
law 26815
subst 26814 55 1 14074 26816
subst 26784 26785 26658 26812 26817
spec 24629 26657 26807
subst 26779 26781 26658 26818 26819
refl 26776
law 26821
subst 26778 26771 26658 26820 26822
+ 1 26773
= 26774 26824
refl 26772
law 26826
subst 26825 25287 51 25302 26827
subst 26775 26776 26659 26823 26828
spec 25309 26658 25310
subst 26770 26772 26659 26829 26830
refl 26721
law 26832
subst 26769 26719 26659 26831 26833
subst 26725 26726 26667 26767 26834
spec 9997 1 9998
spec 9996 26659 26836
subst 26665 26721 26667 26835 26837
subst 26665 26667 26468 26718 26838
* 219 26470
* 9993 26473
= 26841 9994
= 26473 1
* 219 219
* 9993 9993
= 26845 1
+ 219 26657
spec 25169 26657 25725
* 1 219
+ 25307 26849
* 51 9993
* 5 9993
+ 26851 26852
= 26853 1
+ 219 26849
+ 9993 26852
= 26856 25168
= 26852 1
+ 52 26454
+ 23285 591
+ 1 591
= 26860 26861
refl 26859
law 26863
subst 26862 52 1 23345 26864
spec 23352 1 23353
subst 26858 26859 26657 26865 26866
refl 26855
law 26868
subst 26857 26849 26657 26867 26869
+ 1 26852
= 26853 26871
= 26851 1
+ 25287 452
= 26874 1
+ 51 55
+ 51 452
= 26877 219
refl 26876
law 26879
subst 26878 55 1 14074 26880
+ 1 452
= 26874 26882
refl 25308
law 26884
subst 26883 25287 51 25302 26885
subst 26875 26876 219 26881 26886
spec 25309 1 25310
subst 26873 25308 219 26887 26888
refl 26850
law 26890
subst 26872 25307 219 26889 26891
subst 26854 26855 26847 26870 26892
spec 9996 219 26836
subst 26846 26850 26847 26893 26894
subst 26846 26847 26659 26848 26895
* 219 193
* 9993 6
= 26898 9994
refl 26897
law 26900
subst 26899 193 219 14081 26901
* 1 6
= 26473 26903
refl 26470
law 26905
subst 26904 193 219 14081 26906
subst 26843 26897 26844 26902 26907
subst 26843 26844 26659 26896 26908
refl 26840
law 26910
subst 26842 26470 26659 26909 26911
* 1 26473
= 26474 26913
refl 26471
law 26915
subst 26914 193 219 14081 26916
subst 26656 26840 26660 26912 26917
subst 26656 26660 26468 26839 26918
refl 26472
law 26920
subst 26655 26471 26468 26919 26921
subst 26477 26637 26478 26654 26922
subst 26477 26478 26469 26636 26923
subst 26476 26472 26469 26924 26921
+ 51 219
+ 51 26657
* 26926 26927
+ 51 9993
+ 51 26661
* 26929 26930
= 26931 1
+ 1 26666
+ 51 26933
+ 26927 26934
+ 5 26668
+ 51 26936
+ 26930 26937
= 26938 1
+ 26657 26934
+ 51 26940
+ 26661 26937
+ 51 26942
= 26943 219
= 26942 1
+ 26454 26934
+ 1 26946
+ 591 26937
+ 5 26948
= 26949 8
= 26948 1
+ 26454 26933
+ 51 26952
+ 591 26936
+ 51 26954
= 26955 219
= 26954 1
spec 26690 26666 26691
subst 26957 26684 26466 26695 26958
refl 26953
law 26960
subst 26956 26952 26466 26959 26961
spec 26526 26933 26533
subst 26951 26953 26494 26962 26963
refl 26947
law 26965
subst 26950 26946 26494 26964 26966
spec 26697 26934 26698
subst 26945 26947 26495 26967 26968
subst 26945 26495 26468 26496 26969
refl 26941
law 26971
subst 26944 26940 26468 26970 26972
+ 26930 1
+ 51 26696
= 26974 26975
spec 25170 26657 25171
spec 26976 26934 26977
subst 26939 26941 26469 26973 26978
* 51 26927
* 219 26927
+ 26980 26981
* 51 26930
* 9993 26930
+ 26983 26984
= 26985 1
+ 26927 26981
+ 26930 26984
= 26988 26974
= 26984 1
+ 1 26462
+ 26927 26991
+ 5 26479
+ 26930 26993
= 26994 1
+ 26657 26991
+ 51 26996
+ 26661 26993
+ 51 26998
= 26999 219
= 26998 1
+ 26454 26991
+ 1 27002
+ 591 26993
+ 5 27004
= 27005 8
spec 26690 26462 26691
refl 27003
law 27008
subst 27006 27002 26666 27007 27009
spec 26697 26991 26698
subst 27001 27003 26933 27010 27011
refl 26997
law 27013
subst 27000 26996 26933 27012 27014
spec 26976 26991 26977
subst 26995 26997 26934 27015 27016
* 1 26927
+ 26980 27018
* 5 26930
+ 26983 27020
= 27021 1
+ 26927 27018
+ 26930 27020
= 27024 26974
= 27020 1
+ 52 26739
+ 23285 26741
= 27028 1
+ 1 26739
+ 5 26741
= 27031 8
refl 27030
law 27033
subst 27032 26739 26462 26748 27034
+ 1 26741
= 27028 27036
refl 27027
law 27038
subst 27037 52 1 23345 27039
subst 27029 27030 26991 27035 27040
spec 23352 26657 23353
subst 27026 27027 26991 27041 27042
refl 27023
law 27044
subst 27025 27018 26991 27043 27045
+ 1 27020
= 27021 27047
= 26983 1
+ 25287 26780
+ 25287 26782
= 27051 1
+ 51 26780
+ 51 26782
= 27054 219
refl 27053
law 27056
subst 27055 26780 26657 26809 27057
= 27051 26813
refl 27050
law 27060
subst 27059 25287 51 25302 27061
subst 27052 27053 26927 27058 27062
spec 25309 26657 25310
subst 27049 27050 26927 27063 27064
refl 27019
law 27066
subst 27048 26980 26927 27065 27067
subst 27022 27023 26992 27046 27068
spec 9996 26927 26836
subst 26990 27019 26992 27069 27070
subst 26990 26992 26934 27017 27071
refl 26987
law 27073
subst 26989 26981 26934 27072 27074
+ 1 26984
= 26985 27076
refl 26982
law 27078
subst 27077 26980 26927 27065 27079
subst 26986 26987 26935 27075 27080
* 26929 1
+ 55 9994
= 27082 27083
spec 9997 219 9998
spec 27084 26927 27085
subst 26932 26982 26935 27081 27086
subst 26932 26935 26469 26979 27087
* 193 1
s 27089
* 26926 27090
* 26929 26459
= 27092 27082
= 26459 1
+ 26657 51
+ 26661 51
= 27096 1
+ 51 26454
+ 1 27098
spec 24662 26454 24664
+ 26454 51
+ 1 27101
+ 591 51
+ 5 27103
= 27104 8
= 26524 26861
spec 15 26454 2753
spec 27106 51 27107
refl 27102
law 27109
subst 27105 27101 27098 27108 27110
spec 26697 51 26698
subst 27097 27102 27099 27111 27112
subst 27097 27099 26927 27100 27113
s 26657
= 1 27096
+ 26657 0
s 27117
+ 26661 0
s 27119
= 27120 193
add0 26657
law 27122
refl 27118
law 27124
subst 27121 27117 26657 27123 27125
addS 26657 0
law 27127
subst 27097 27118 27115 27126 27128
refl 27095
law 27130
subst 27116 27095 27115 27129 27131
= 26459 193
= 26458 1
* 219 1
* 9993 5
= 27136 1
+ 55 26454
+ 452 591
= 27139 26861
refl 27138
law 27141
subst 27140 55 1 14074 27142
spec 9996 1 26836
subst 27137 27138 26657 27143 27144
= 26458 64
refl 27089
law 27147
subst 27146 193 219 14081 27148
subst 27134 27135 26657 27145 27149
refl 27090
law 27151
subst 27133 27089 26657 27150 27152
subst 27094 27115 27095 27132 27153
subst 27094 27095 26927 27114 27154
refl 27091
law 27156
subst 27093 27090 26927 27155 27157
* 1 26459
= 26460 27159
s 193
= 13231 1
+ 219 51
+ 9993 51
= 27164 1
+ 51 12997
+ 51 11645
= 27167 219
refl 27166
law 27169
subst 27168 12997 219 14057 27170
spec 25169 51 25725
subst 27165 27166 26926 27171 27172
s 219
= 1 27164
+ 219 0
s 27176
+ 9993 0
s 27178
= 27179 193
add0 219
law 27181
refl 27177
law 27183
subst 27180 27176 219 27182 27184
addS 219 0
law 27186
subst 27165 27177 27174 27185 27187
refl 27163
law 27189
subst 27175 27163 27174 27188 27190
= 13231 193
refl 27161
law 27193
subst 27192 193 219 14081 27194
subst 27162 27174 27163 27191 27195
subst 27162 27163 26926 27173 27196
* 27161 27090
refl 27198
law 27199
subst 27160 27161 26926 27197 27200
subst 26461 27091 26928 27158 27201
subst 26461 26928 26469 27088 27202
subst 26461 26469 26472 26925 27203
subst 26457 193 5 13080 27204
mp 26450 26451 27205
intro 27206
mp 26447 2753 27207
intro 27208
gen 27209
mp 196 26440 27210
intro 27211
dne 27212
intro 27213
gen 27214
mp 599 26438 27215
intro 27216
imp 579 89
all 27218
= 22260 17
imp 27220 89
all 27221
imp 27222 89
imp 27223 89
imp 829 27224
imp 27225 89
imp 27226 89
all 27227
imp 27228 89
* 193 5
spec 248 27230 2753
spec 27229 17 27231
imp 837 89
all 27233
imp 27234 89
spec 27233 1 2753
imp 22267 837
* 627 1
+ 27238 5
= 27239 750
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
imp 20116 27244
imp 27245 89
imp 27246 20125
all 27247
= 572 757
imp 27249 89
all 27250
imp 27251 89
imp 27252 89
imp 476 27253
imp 27254 89
= 757 478
imp 27256 89
all 27257
imp 27258 89
imp 27259 89
imp 476 27260
imp 27261 89
imp 27255 27262
all 27263
all 27264
spec 583 112 2753
spec 27265 17 27266
spec 27248 5 27267
spec 27237 1 27268
mp 579 27269 2753
mp 485 27236 27270
intro 27271
mp 27235 2753 27272
intro 27273
gen 27274
mp 27219 27232 27275
intro 27276
dne 27277
gen 27278
gen 27279
gen 27280
mp 590 27217 27281
intro 27282
mp 578 2753 22406
intro 27284
dne 27285
mp 476 2753 27286
mp 576 2753 2753
intro 27288
intro 27289
mp 578 2753 27290
intro 27291
dne 27292
spec 706 1 2753
= 1 22419
subst 27295 572 127 2753 22427
subst 7106 572 478 22428 27296
mp 479 27294 27297
intro 27298
mp 708 2753 27299
intro 27300
gen 27301
mp 575 27293 27302
intro 27303
dne 27304
mp 482 27287 27305
intro 27306
intro 27307
gen 27308
gen 27309
gen 27310
gen 27311
mp 584 27283 27312
intro 27313
imp 2095 556
imp 223 27315
all 27316
imp 27317 560
imp 27318 89
imp 27319 89
imp 223 27320
imp 27321 89
imp 27322 89
all 27323
imp 27324 89
imp 568 27325
all 27326
imp 2138 556
imp 223 27328
all 27329
imp 27330 200
imp 27331 89
imp 27332 89
imp 223 27333
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
ind 568
= 59 168
imp 27340 89
all 27341
imp 27342 89
imp 2138 27343
imp 223 27344
all 27345
imp 102 89
imp 27346 27347
imp 27348 89
imp 27349 89
imp 229 27350
imp 27351 89
spec 27336 193 2753
mp 229 2753 25690
spec 11212 0 11927
mp 223 27355 2753
mp 2138 27356 2753
mp 2134 13207 27357
intro 27358
dne 27359
intro 27360
intro 27361
gen 27362
mp 27346 2753 27363
mp 102 27364 22242
intro 27365
mp 27349 27354 27366
intro 27367
mp 27352 27353 27368
intro 27369
mp 27338 27339 27370
imp 13371 556
imp 223 27372
all 27373
imp 27374 13107
imp 27375 89
imp 27376 89
imp 223 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
* 5 168
= 219 27383
imp 27384 89
all 27385
imp 27386 89
* 17 231
= 59 27388
imp 27389 89
all 27390
imp 27391 89
imp 2095 27392
imp 223 27393
all 27394
= 113 27383
imp 27396 89
all 27397
imp 27398 89
imp 27399 89
imp 27395 27400
imp 27401 89
imp 27402 89
imp 27387 27403
imp 27404 89
spec 27380 26903 2753
spec 527 6 17242
mp 223 27407 2753
mp 2091 27408 13405
mp 27387 2753 27409
= 1 168
imp 27411 89
= 70 112
imp 27413 89
all 27414
imp 27415 89
= 70 148
imp 27417 89
all 27418
imp 27419 89
imp 27416 27420
spec 540 1 2753
spec 539 5 27422
spec 27421 168 27423
imp 614 662
imp 223 27425
spec 27426 1 2753
mp 223 27427 2753
spec 216 17 25004
spec 209 168 25002
mp 2095 27430 2753
mp 27412 27431 2753
mp 235 27429 27432
mp 552 27428 27433
mp 556 27424 27434
mp 27392 2753 27435
intro 27436
= 64 27383
spec 27390 5 2753
= 14045 27388
subst 1748 1 168 2753 7034
* 1 231
= 236 27442
spec 66 168 2753
spec 27443 5 27444
subst 27440 168 1 27441 27445
mp 27438 27439 27446
intro 27447
mp 27392 2753 27448
intro 27449
mp 27412 27437 27450
intro 27451
dne 27452
intro 27453
intro 27454
gen 27455
mp 27395 2753 27456
= 8 27383
imp 27458 89
all 27459
imp 27460 89
spec 10477 1 10478
spec 11047 26903 27462
mp 121 27463 2753
spec 547 1 2753
spec 546 6 27465
mp 2091 27466 13405
mp 27461 27464 27467
mp 27399 27457 27468
intro 27469
mp 27402 27410 27470
intro 27471
mp 27405 27406 27472
intro 27473
intro 27474
mp 121 2753 2753
intro 27476
intro 27477
mp 561 2753 27478
intro 27479
dne 27480
mp 121 27475 27481
intro 27482
mp 559 2753 2753
intro 27484
intro 27485
mp 561 2753 27486
intro 27487
dne 27488
mp 559 27483 27489
intro 27490
mp 562 2753 2753
intro 27492
intro 27493
mp 564 2753 27494
intro 27495
dne 27496
mp 562 27491 27497
intro 27498
mp 564 2753 21578
intro 27500
dne 27501
mp 223 27499 27502
intro 27503
mp 565 27504 2753
mp 27382 2753 27505
intro 27506
gen 27507
mp 567 2753 27508
intro 27509
dne 27510
intro 27511
gen 27512
mp 27327 27371 27513
gen 27514
mp 570 27314 27515
intro 27516
+ 9920 1
= 27518 69
imp 27519 89
all 27520
imp 27521 89
= 25 9920
imp 27523 89
all 27524
imp 27525 89
= 113 9922
imp 27527 89
all 27528
imp 27529 89
= 10400 5
imp 27531 89
all 27532
imp 27533 89
imp 27534 121
imp 27530 27535
spec 11048 23285 11049
spec 27536 59 27537
= 5 23285
imp 402 121
spec 110 5 2753
spec 27540 23285 27541
= 1 9920
refl 23285
law 27544
subst 27543 23285 5 18189 27545
mp 27539 27542 27546
mp 27526 27538 27547
= 10400 148
imp 27549 89
all 27550
imp 27551 89
imp 223 27552
imp 11316 27553
all 11322
= 2244 112
imp 27556 89
all 27557
imp 27558 89
= 9725 148
imp 27560 89
all 27561
imp 27562 89
imp 108 27563
imp 27559 27564
all 27565
all 27566
spec 157 5 2753
spec 27567 5 27568
spec 27555 51 27569
spec 27554 1 27570
mp 21609 27571 21611
mp 223 27572 2753
mp 27522 27548 27573
intro 27574
gen 27575
gen 27576
mp 548 27517 27577
intro 27578
= 9569 279
imp 27580 89
all 27581
imp 27582 89
* 112 64
= 27584 69
spec 27581 64 2753
* 127 2139
= 27587 1
* 313 5
* 395 17
= 27590 14045
refl 27589
law 27592
subst 27591 313 17 2753 27593
= 1 27590
spec 17857 5 18390
subst 27595 27589 27584 27596 27593
subst 27588 27589 69 27594 27597
mp 27585 27586 27598
intro 27599
mp 27583 2753 27600
intro 27601
gen 27602
mp 532 2753 27603
intro 27604
dne 27605
intro 27606
gen 27607
gen 27608
gen 27609
mp 541 27579 27610
intro 27611
+ 25287 1
= 27613 69
imp 27614 89
all 27615
imp 27616 89
= 219 25287
imp 27618 89
all 27619
imp 27620 89
= 27613 5
imp 27622 89
all 27623
imp 27624 89
imp 27625 223
imp 27621 27626
spec 11213 25287 11214
spec 27627 59 27628
= 51 25287
= 51 1
imp 27631 223
spec 110 51 2753
spec 27632 25287 27633
= 1 25287
refl 25287
law 27636
subst 27635 25287 51 25302 27637
mp 27630 27634 27638
mp 27621 27629 27639
= 27613 148
imp 27641 89
all 27642
imp 27643 89
imp 223 27644
imp 274 27645
= 8425 395
imp 27647 89
all 27648
imp 27649 89
imp 108 27650
imp 610 27651
all 27652
spec 22851 5 22852
spec 27653 51 27654
spec 27646 1 27655
mp 301 27656 2753
mp 223 27657 2753
mp 27617 27640 27658
intro 27659
intro 27660
gen 27661
gen 27662
mp 529 27612 27663
intro 27664
= 51 459
imp 27666 89
all 27667
imp 27668 89
imp 27669 89
imp 457 27670
imp 27671 89
= 51 478
imp 27673 89
all 27674
imp 27675 89
imp 27676 89
imp 476 27677
imp 27678 89
s 1969
+ 27680 1
= 27681 491
imp 27682 89
all 27683
imp 27684 89
+ 496 1969
= 51 27686
imp 27687 89
all 27688
imp 27689 89
imp 27690 89
imp 27685 27691
imp 27692 89
imp 27679 27693
imp 470 27694
all 27695
all 27696
imp 27672 89
imp 27697 27698
imp 27699 89
imp 27700 89
imp 27672 27701
imp 27702 89
imp 27703 89
all 27704
imp 27705 89
spec 518 51 2753
s 25287
= 451 27708
imp 27709 89
all 27710
imp 27711 89
* 1 27708
+ 27713 51
= 51 27714
imp 27715 89
all 27716
imp 27717 89
imp 27718 89
imp 27712 27719
imp 27720 89
* 168 51
s 27722
= 7 27723
imp 27724 89
all 27725
imp 27726 89
* 1 27723
+ 27728 5
= 51 27729
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
imp 27727 27734
imp 27735 89
s 1921
+ 27737 1
* 489 51
s 27739
= 27738 27740
imp 27741 89
all 27742
imp 27743 89
* 1 27740
+ 27745 1921
= 51 27746
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
imp 27744 27751
imp 27752 89
imp 27736 27753
imp 470 27754
all 27755
all 27756
imp 27721 89
imp 27757 27758
imp 27759 89
imp 27760 89
imp 27721 27761
imp 27762 89
spec 27704 51 2753
+ 450 0
= 27765 27708
spec 27710 0 2753
= 27765 1
= 1 27708
= 27708 1
= 27708 193
refl 27708
law 27772
subst 27771 25287 51 25302 27773
subst 27770 450 9916 9965 27774
subst 27769 27708 9916 27775 27773
+ 9916 0
add0 9916
law 27778
= 27765 8646
refl 27765
law 27781
subst 27780 450 9916 9965 27782
subst 27768 27777 9916 27779 27783
subst 27768 9916 27708 27776 27784
mp 27766 27767 27785
intro 27786
mp 27712 2753 27787
* 0 27708
+ 27789 51
= 51 27790
spec 27716 0 2753
= 1 27790
= 27790 1
= 27790 12997
= 27789 1
* 0 9916
spec 49 9916 2753
= 27789 48
refl 27789
law 27800
subst 27799 27708 9916 27775 27801
subst 27796 27797 0 27798 27802
refl 27790
law 27804
subst 27795 27789 0 27803 27805
subst 27794 12995 51 12996 27806
subst 27793 27790 51 27807 27805
mp 27791 27792 27808
intro 27809
mp 27718 27788 27810
intro 27811
mp 27721 2753 27812
mp 27757 2753 21673
mp 27721 27814 27812
intro 27815
mp 27760 27813 27816
intro 27817
mp 27763 27764 27818
intro 27819
mp 27706 27707 27820
intro 27821
gen 27822
mp 521 27665 27823
intro 27824
imp 325 89
all 27826
imp 269 7476
= 337 359
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
imp 336 27833
imp 27834 89
imp 301 27835
imp 27836 89
imp 27828 27837
imp 27838 89
imp 27839 89
all 27840
imp 27841 89
spec 352 17 2753
spec 27842 5 27843
spec 282 1 2753
imp 1328 7476
= 9582 359
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
imp 278 27851
imp 27852 89
imp 610 27853
imp 27854 89
imp 27846 27855
imp 27856 89
imp 27857 281
imp 1518 27858
= 9725 750
imp 27860 89
imp 9016 27861
imp 27862 89
imp 27863 89
all 27864
imp 27865 89
imp 2230 27866
imp 27867 89
imp 2585 27868
imp 27869 89
imp 1446 2690
= 17348 750
imp 27872 89
all 27873
imp 27874 89
imp 27875 89
imp 394 27876
imp 27877 89
imp 2230 27878
imp 27879 89
imp 27871 27880
imp 27881 89
imp 27882 397
imp 27870 27883
all 27884
= 280 757
imp 27886 89
imp 278 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 274 27892
imp 27893 89
imp 270 27894
imp 27895 89
imp 268 2685
= 314 757
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
imp 253 27902
imp 27903 89
imp 274 27904
imp 27905 89
imp 27897 27906
imp 27907 89
imp 27908 11357
imp 27896 27909
all 27910
all 27911
spec 425 112 2753
spec 27912 17 27913
spec 27885 5 27914
spec 27859 1 27915
mp 291 27916 2753
mp 325 27917 2753
mp 255 27845 27918
intro 27919
mp 11279 2753 27920
intro 27921
gen 27922
mp 27827 27844 27923
intro 27924
dne 27925
intro 27926
gen 27927
gen 27928
gen 27929
mp 449 27825 27930
intro 27931
+ 25782 1
= 27933 148
imp 27934 89
all 27935
imp 27936 89
= 432 25782
imp 27938 89
all 27939
imp 27940 89
= 1291 21282
imp 27942 89
all 27943
imp 27944 89
+ 21282 1
= 27946 5
imp 27947 89
all 27948
imp 27949 89
= 1291 5
imp 27951 89
all 27952
imp 27953 89
imp 27950 27954
imp 27945 27955
= 18291 17
imp 27957 89
all 27958
imp 27959 89
= 18291 5
imp 27961 89
all 27962
imp 27963 89
imp 108 27964
imp 27960 27965
all 27966
spec 125 25116 2753
spec 27967 10907 27968
spec 27956 70 27969
+ 146 51
+ 27971 1
= 27972 25782
imp 27973 89
all 27974
imp 27975 89
= 432 27971
imp 27977 89
all 27978
imp 27979 89
+ 1289 51
= 1291 27981
imp 27982 89
all 27983
imp 27984 89
+ 27981 1
= 27986 5
imp 27987 89
all 27988
imp 27989 89
imp 27990 27954
imp 27985 27991
+ 148 51
spec 27967 27993 27968
spec 27992 10907 27994
= 25116 27993
= 431 1
imp 27997 27954
spec 110 25116 2753
spec 27998 27993 27999
= 1 27971
= 27971 1
spec 25971 51 25972
= 27971 12997
refl 27993
law 28005
subst 28004 148 1921 24561 28006
subst 28002 25334 25136 28003 28007
subst 28001 27993 25136 28008 28006
+ 17829 51
= 1 28010
= 28010 1
+ 17829 0
s 28013
= 28014 193
add0 1921
law 28016
refl 25340
law 28018
subst 28015 25339 1921 28017 28019
addS 1921 0
law 28021
subst 28012 25340 27737 28020 28022
refl 25334
law 28024
subst 28011 25334 27737 28023 28025
= 431 193
refl 25116
law 28028
subst 28027 148 1921 24561 28029
subst 27997 27737 25334 28026 28030
subst 27997 25334 25136 28003 28031
subst 27997 25136 27993 28009 28032
mp 27996 28000 28033
mp 27980 27995 28034
+ 146 17
+ 28036 1
= 28037 25782
imp 28038 89
all 28039
imp 28040 89
= 27972 28036
imp 28042 89
all 28043
imp 28044 89
+ 1289 112
= 27986 28046
imp 28047 89
all 28048
imp 28049 89
+ 28046 1
= 28051 5
imp 28052 89
all 28053
imp 28054 89
imp 28055 27990
imp 28050 28056
+ 16978 51
+ 28058 1
= 28059 17
imp 28060 89
all 28061
imp 28062 89
= 28059 5
imp 28064 89
all 28065
imp 28066 89
imp 108 28067
imp 28063 28068
all 28069
+ 148 5
spec 125 27993 2753
spec 28070 28071 28072
spec 28057 10907 28073
= 147 146
imp 28075 89
all 28076
imp 28077 89
= 11298 1289
imp 28079 89
all 28080
imp 28081 89
= 27986 17786
imp 28083 89
all 28084
imp 28085 89
imp 223 28086
imp 28082 28087
+ 16978 1
= 28089 16978
imp 28090 89
all 28091
imp 28092 89
+ 16978 17
+ 28094 1
+ 16978 5
= 28095 28096
imp 28097 89
all 28098
imp 28099 89
imp 108 28100
imp 28093 28101
all 28102
= 4762 112
imp 28104 89
all 28105
imp 28106 89
+ 4761 17
+ 28108 1
= 28109 135
imp 28110 89
all 28111
imp 28112 89
imp 108 28113
imp 28107 28114
all 28115
all 28116
spec 144 148 2753
spec 28117 148 28118
spec 28103 51 28119
spec 28088 5 28120
spec 92 148 2753
mp 28078 28121 28122
mp 301 28123 2753
mp 28045 28074 28124
= 28071 10907
= 28036 1
imp 28127 28055
spec 110 28071 2753
spec 28128 10907 28129
= 1 25782
subst 28131 10907 26103 26252 26250
+ 1921 5
spec 25971 5 25972
= 28036 42
refl 28071
law 28136
subst 28135 148 1921 24561 28137
subst 28127 28133 26103 28134 28138
subst 28127 26103 10907 28132 28139
mp 28126 28130 28140
mp 28041 28125 28141
mp 27976 28035 28142
mp 27941 27970 28143
= 27946 395
imp 28145 89
all 28146
imp 28147 89
imp 121 28148
imp 11774 28149
* 1001 17
+ 28151 1
= 28152 10349
imp 28153 89
all 28154
imp 28155 89
imp 108 28156
imp 11784 28157
all 28158
* 3524 17
+ 28160 1
= 28161 148
imp 28162 89
all 28163
imp 28164 89
imp 108 28165
imp 11797 28166
all 28167
all 28168
spec 157 231 2753
spec 28169 17 28170
spec 28159 5 28171
spec 28150 1 28172
mp 430 28173 2753
mp 108 28174 2753
mp 27937 28144 28175
intro 28176
intro 28177
intro 28178
gen 28179
gen 28180
gen 28181
gen 28182
mp 443 27932 28183
intro 28184
imp 27857 284
imp 1518 28186
imp 610 28187
imp 27882 400
imp 27870 28189
imp 2230 28190
all 28191
imp 27908 11360
imp 27896 28193
imp 274 28194
all 28195
all 28196
spec 419 112 2753
spec 28197 17 28198
spec 28192 5 28199
spec 28188 1 28200
mp 274 28201 19618
mp 291 28202 2753
mp 325 28203 2753
mp 257 28204 11682
intro 28205
dne 28206
mp 255 2753 28207
intro 28208
spec 3 1 2753
= 279 1
spec 49 5 2753
= 279 14045
refl 69
law 28214
subst 28213 17 0 2753 28215
subst 28211 3556 0 28212 28216
subst 11527 69 0 28217 11529
subst 11509 2 1 28210 28218
subst 11509 1 112 19950 28219
mp 255 2753 28220
intro 28221
mp 19599 28209 28222
intro 28223
dne 28224
intro 28225
intro 28226
gen 28227
gen 28228
gen 28229
gen 28230
mp 426 28185 28231
intro 28232
mp 274 19605 2753
= 687 127
imp 28235 89
imp 9568 28236
imp 28237 89
= 9017 750
imp 28239 89
imp 9016 28240
imp 28241 89
imp 8948 89
imp 1766 28243
imp 16970 19852
imp 19635 28245
spec 19663 1 19713
spec 28246 17 28247
mp 19626 28248 2753
mp 19805 28249 2753
mp 8948 2753 2753
intro 28251
intro 28252
mp 28244 28250 28253
intro 28254
dne 28255
subst 28242 5 17 28256 2753
intro 28257
mp 19805 28258 19869
mp 390 2753 28259
intro 28260
gen 28261
mp 19799 2753 28262
intro 28263
dne 28264
intro 28265
mp 19800 28266 19883
intro 28267
mp 9568 28268 19891
intro 28269
mp 610 19903 2753
mp 19803 28270 28271
intro 28272
mp 281 28273 19742
intro 28274
mp 278 28275 19750
intro 28276
mp 284 28277 2753
mp 28238 2753 28278
intro 28279
gen 28280
mp 286 28234 28281
intro 28282
dne 28283
intro 28284
intro 28285
intro 28286
gen 28287
gen 28288
gen 28289
gen 28290
mp 420 28233 28291
intro 28292
= 359 193
imp 28294 89
all 28295
spec 224 127 2753
imp 2325 223
imp 22826 28298
spec 11213 168 11214
spec 28299 127 28300
imp 97 229
spec 175 0 2753
spec 28302 17 28303
mp 19611 28304 19613
mp 13365 28301 28305
intro 19867
intro 28307
mp 389 2753 28308
intro 28309
dne 28310
mp 384 28306 28311
mp 2230 28297 28312
= 127 17
imp 401 89
imp 28314 28315
imp 28316 89
* 193 127
+ 28318 112
= 28319 750
imp 28320 89
imp 3391 28321
imp 28322 89
* 193 17
+ 28324 5
= 28325 750
imp 28326 89
imp 173 28327
imp 28328 89
spec 7108 17 7109
= 380 168
imp 28331 89
all 28332
imp 28333 89
+ 24780 17
= 28335 757
+ 58 127
= 28337 757
imp 28338 614
imp 28336 28339
imp 28334 28340
= 358 231
imp 28342 89
all 28343
imp 28344 89
+ 25936 112
= 28346 902
+ 26441 359
= 28348 902
imp 28349 204
imp 28347 28350
imp 28345 28351
all 28352
= 1589 357
imp 28354 89
all 28355
imp 28356 89
+ 10907 127
= 28358 935
= 800 935
imp 28360 204
imp 28359 28361
imp 28357 28362
all 28363
all 28364
= 366 1469
= 369 1469
imp 28367 204
imp 28366 28368
imp 364 28369
all 28370
all 28371
all 28372
all 28373
spec 378 750 2753
spec 28374 1 28375
spec 22530 5 28376
spec 28365 112 28377
spec 28353 17 28378
spec 28341 127 28379
mp 173 28380 2753
mp 28326 28381 2753
mp 28320 28382 2753
mp 27559 28330 28383
= 1589 168
imp 28385 89
all 28386
imp 28387 89
+ 22672 127
= 28389 757
+ 58 17
= 28391 757
imp 28392 7105
imp 28390 28393
imp 28388 28394
= 1477 231
imp 28396 89
all 28397
imp 28398 89
+ 25936 359
= 28400 902
+ 26441 112
= 28402 902
imp 28403 204
imp 28401 28404
imp 28399 28405
all 28406
= 3525 357
imp 28408 89
all 28409
imp 28410 89
+ 10907 750
= 28412 935
imp 28413 28361
imp 28411 28414
all 28415
all 28416
spec 22530 112 28376
spec 28417 5 28418
spec 28407 127 28419
spec 28395 17 28420
mp 3391 28421 2753
mp 28320 28422 2753
mp 28326 28423 2753
mp 10421 28384 28424
mp 28314 2753 28425
+ 28318 5
= 28319 28427
= 7718 42
imp 28429 28314
spec 22455 5 22456
spec 28430 28318 28431
= 28389 1
= 28335 28391
subst 2690 127 17 28425 10522
refl 28325
law 28436
subst 28434 17 127 28435 28437
= 1 28335
subst 28439 28325 750 2753 28437
subst 7272 28325 28427 28438 28440
subst 28433 750 28427 28441 2753
mp 28428 28432 28442
mp 401 28426 28443
intro 28444
intro 28445
mp 28326 2753 2753
intro 28447
intro 28448
mp 28328 2753 28449
intro 28450
dne 28451
mp 28326 28446 28452
intro 28453
mp 173 2753 2753
intro 28455
intro 28456
mp 28328 2753 28457
intro 28458
dne 28459
mp 173 28454 28460
intro 28461
+ 1209 17
= 28463 757
imp 28464 89
imp 7429 28465
imp 28466 89
subst 28467 359 193 2753 2753
mp 28329 28462 28468
intro 28469
mp 28320 2753 2753
intro 28471
intro 28472
mp 28322 2753 28473
intro 28474
dne 28475
mp 28320 28470 28476
intro 28477
mp 3391 2753 2753
intro 28479
intro 28480
mp 28322 2753 28481
intro 28482
dne 28483
mp 3391 28478 28484
intro 28485
+ 11979 127
= 28487 757
imp 28488 89
imp 7664 28489
imp 28490 89
subst 28491 359 193 2753 2753
mp 28323 28486 28492
mp 28317 2753 28493
intro 28494
gen 28495
mp 28296 28313 28496
intro 28497
dne 28498
intro 28499
intro 28500
gen 28501
gen 28502
gen 28503
gen 28504
gen 28505
gen 28506
mp 413 28293 28507
intro 28508
s 22459
+ 28510 1
= 28511 22459
imp 28512 89
all 28513
imp 28514 89
spec 181 366 2753
+ 22474 1
= 28517 22459
imp 28518 89
all 28519
imp 28520 89
= 28511 22474
imp 28522 89
all 28523
imp 28524 89
+ 19372 359
s 28526
+ 28527 1
+ 28151 127
= 28528 28529
imp 28530 89
all 28531
imp 28532 89
+ 28529 1
= 28534 5
imp 28535 89
all 28536
imp 28537 89
= 28528 5
imp 28539 89
all 28540
imp 28541 89
imp 28538 28542
imp 28533 28543
* 3524 127
+ 28545 750
s 28546
+ 28547 1
= 28548 17
imp 28549 89
all 28550
imp 28551 89
= 28548 5
imp 28553 89
all 28554
imp 28555 89
imp 108 28556
imp 28552 28557
all 28558
s 366
spec 125 28560 2753
spec 28559 369 28561
spec 28544 366 28562
+ 19023 360
+ 28564 1
= 28565 22474
imp 28566 89
all 28567
imp 28568 89
= 28511 28564
imp 28570 89
all 28571
imp 28572 89
+ 19372 1001
= 28528 28574
imp 28575 89
all 28576
imp 28577 89
+ 28574 1
= 28579 5
imp 28580 89
all 28581
imp 28582 89
imp 28583 28542
imp 28578 28584
+ 365 357
spec 28559 28586 28561
spec 28585 369 28587
+ 19023 357
+ 28589 1
= 28590 28564
imp 28591 89
all 28592
imp 28593 89
= 28511 28589
imp 28595 89
all 28596
imp 28597 89
+ 19372 360
= 28528 28599
imp 28600 89
all 28601
imp 28602 89
+ 28599 1
= 28604 5
imp 28605 89
all 28606
imp 28607 89
imp 28608 28542
imp 28603 28609
+ 365 231
spec 28559 28611 28561
spec 28610 28586 28612
= 28560 28611
= 28510 1
imp 28615 28542
spec 110 28560 2753
spec 28616 28611 28617
= 1 28589
addS 365 112
law 28620
refl 28611
law 28622
subst 28619 28611 28560 28621 28623
mp 28614 28618 28624
mp 28598 28613 28625
+ 19023 1
= 28627 19023
imp 28628 89
all 28629
imp 28630 89
+ 19372 1
= 28632 19372
imp 28633 89
all 28634
imp 28635 89
+ 19372 5
= 28604 28637
imp 28638 89
all 28639
imp 28640 89
imp 7664 28641
imp 28636 28642
+ 28545 1
= 28644 28545
imp 28645 89
all 28646
imp 28647 89
+ 28545 17
+ 28649 1
+ 28545 5
= 28650 28651
imp 28652 89
all 28653
imp 28654 89
imp 108 28655
imp 28648 28656
all 28657
+ 20774 1
= 28659 112
imp 28660 89
all 28661
imp 28662 89
+ 20774 17
+ 28664 1
= 28665 135
imp 28666 89
all 28667
imp 28668 89
imp 108 28669
imp 28663 28670
all 28671
all 28672
spec 144 365 2753
spec 28673 365 28674
spec 28658 231 28675
spec 28643 357 28676
spec 92 365 2753
mp 28631 28677 28678
mp 364 28679 2753
mp 28594 28626 28680
mp 28573 28588 28681
+ 1182 1
= 28683 22474
imp 28684 89
all 28685
imp 28686 89
= 28565 1182
imp 28688 89
all 28689
imp 28690 89
= 28579 28151
imp 28692 89
all 28693
imp 28694 89
= 28152 5
imp 28696 89
all 28697
imp 28698 89
imp 28699 28583
imp 28695 28700
+ 28545 3524
+ 28702 1
= 28703 17
imp 28704 89
all 28705
imp 28706 89
= 28703 5
imp 28708 89
all 28709
imp 28710 89
imp 108 28711
imp 28707 28712
all 28713
spec 125 28586 2753
spec 28714 368 28715
spec 28701 369 28716
* 360 168
+ 28718 1
= 28719 1182
imp 28720 89
all 28721
imp 28722 89
= 28565 28718
imp 28724 89
all 28725
imp 28726 89
* 1001 231
= 28579 28728
imp 28729 89
all 28730
imp 28731 89
+ 28728 1
= 28733 5
imp 28734 89
all 28735
imp 28736 89
imp 28737 28583
imp 28732 28738
* 357 6
spec 28714 28740 28715
spec 28739 368 28741
= 28586 28740
= 28564 1
imp 28744 28583
spec 110 28586 2753
spec 28745 28740 28746
= 1 28718
mulS 357 5
law 28749
refl 28740
law 28751
subst 28748 28740 28586 28750 28752
mp 28743 28747 28753
mp 28727 28742 28754
= 28733 1590
imp 28756 89
all 28757
imp 28758 89
imp 7429 28759
imp 19371 28760
= 3525 3524
imp 28762 89
all 28763
imp 28764 89
= 28161 8829
imp 28766 89
all 28767
imp 28768 89
imp 108 28769
imp 28765 28770
all 28771
= 1415 112
imp 28773 89
all 28774
imp 28775 89
* 1414 17
+ 28777 1
= 28778 148
imp 28779 89
all 28780
imp 28781 89
imp 108 28782
imp 28776 28783
all 28784
all 28785
spec 157 357 2753
spec 28786 357 28787
spec 28772 6 28788
spec 28761 1 28789
mp 10094 28790 19405
mp 186 28791 2753
mp 28723 28755 28792
mp 28691 28717 28793
= 369 369
spec 28685 17 2753
mp 28795 28796 22588
intro 28797
mp 28687 28794 28798
mp 28569 28682 28799
mp 28525 28563 28800
= 369 366
= 22474 1
imp 28803 28538
spec 110 369 2753
spec 28804 366 28805
= 1 22459
refl 366
law 28808
subst 28807 366 359 2753 28809
subst 28803 359 366 28810 2753
mp 28802 28806 28811
mp 28521 28801 28812
mp 28515 28516 28813
intro 28814
mp 186 28815 11452
intro 28816
dne 28817
intro 28818
intro 28819
intro 28820
gen 28821
gen 28822
gen 28823
gen 28824
gen 28825
gen 28826
mp 379 28509 28827
intro 28828
imp 1748 89
spec 209 5 25002
imp 560 552
spec 206 5 2753
spec 28832 1 28833
mp 200 28834 2753
mp 204 28831 28835
spec 27540 1 27541
subst 1748 1 5 2753 7034
mp 104 28837 28838
mp 108 2753 28839
intro 28840
mp 28830 28836 28841
intro 28842
gen 28843
gen 28844
mp 356 28829 28845
intro 28846
imp 7465 89
all 28848
imp 28849 89
imp 223 28850
spec 266 5 2753
spec 28851 1 28852
mp 223 28853 12858
imp 27827 89
imp 27857 89
all 28856
imp 28857 89
spec 28856 1 2753
imp 284 27857
imp 400 27882
all 28861
imp 11360 27908
all 28863
all 28864
spec 329 112 2753
spec 28865 17 28866
spec 28862 5 28867
spec 28860 1 28868
mp 258 28869 2753
mp 325 28859 28870
intro 28871
mp 28858 2753 28872
intro 28873
gen 28874
mp 260 2753 28875
intro 28876
dne 28877
mp 28855 2753 28878
intro 28879
gen 28880
mp 263 28854 28881
intro 28882
dne 28883
mp 351 2753 28884
intro 28885
= 5 5
imp 191 28887
+ 59 17
= 28889 17
imp 28890 89
all 28891
imp 28892 89
imp 28893 89
imp 186 28894
imp 28895 89
imp 223 28896
imp 28897 89
imp 28888 28898
imp 28899 89
spec 349 5 2753
intro 6777
mp 28888 2753 28902
mp 223 12390 2753
mp 2531 28904 12397
intro 28905
dne 28906
intro 28907
mp 28897 28903 28908
intro 28909
mp 28900 28901 28910
intro 28911
mp 351 2753 28912
intro 28913
mp 192 28886 28914
intro 28915
dne 28916
gen 28917
gen 28918
mp 353 28847 28919
intro 28920
spec 6825 17 6826
imp 186 223
imp 2091 28923
spec 11213 193 11214
spec 28924 17 28925
spec 28302 1 28303
mp 97 28927 7437
mp 229 28926 28928
mp 253 28929 11693
mp 274 28922 28930
mp 19606 28931 6749
intro 28932
dne 28933
intro 28934
mp 312 2753 28935
mp 253 2753 11693
spec 316 5 2753
mp 255 28938 11685
intro 28939
mp 318 28937 28940
intro 28941
intro 28942
mp 322 28936 28943
intro 28944
intro 28945
gen 28946
gen 28947
gen 28948
gen 28949
mp 330 28921 28950
intro 28951
imp 1081 89
all 28953
imp 28954 89
imp 11353 89
all 28956
imp 28957 89
spec 28956 5 2753
imp 284 1518
imp 400 27870
all 28961
imp 11360 27896
all 28963
all 28964
spec 295 112 2753
spec 28965 17 28966
spec 28962 5 28967
spec 28960 1 28968
mp 258 28969 2753
mp 291 28959 28970
intro 28971
mp 28958 2753 28972
intro 28973
gen 28974
mp 260 2753 28975
intro 28976
dne 28977
mp 28955 2753 28978
intro 28979
gen 28980
mp 263 28854 28981
intro 28982
dne 28983
mp 308 2753 28984
intro 28985
+ 9496 1
= 28987 17
imp 28988 89
imp 336 28989
imp 28990 89
imp 28991 89
all 28992
imp 28993 89
imp 223 28994
imp 28995 89
imp 1902 28996
imp 28997 89
spec 306 0 2753
mp 28995 13179 28908
intro 29000
mp 28998 28999 29001
intro 29002
mp 308 2753 29003
intro 29004
mp 192 28986 29005
intro 29006
dne 29007
gen 29008
gen 29009
mp 310 28952 29010
intro 29011
mp 270 2753 28935
spec 285 1 2753
mp 258 29014 2753
intro 29015
intro 29016
mp 288 29013 29017
intro 29018
intro 29019
gen 29020
gen 29021
gen 29022
gen 29023
mp 296 29012 29024
intro 29025
imp 1077 89
all 29027
imp 29028 89
imp 9630 89
all 29030
imp 29031 89
+ 26441 5
= 29033 127
imp 29034 89
all 29035
imp 29036 89
imp 29037 89
imp 7405 29038
imp 29039 89
imp 29040 89
all 29041
spec 248 1 2753
spec 247 17 29043
+ 10907 1
= 29045 359
imp 29046 89
imp 24803 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
+ 365 1
= 29056 750
imp 29057 89
imp 24885 29058
imp 29059 89
imp 29060 89
all 29061
imp 29062 89
imp 29063 89
all 29064
imp 29065 89
spec 29064 1 2753
imp 799 29035
imp 29068 89
spec 29050 5 2753
mp 29034 22632 2753
intro 29071
mp 29069 29070 29072
intro 29073
mp 29052 29067 29074
intro 29075
mp 29066 2753 29076
intro 29077
gen 29078
mp 29036 2753 29079
intro 29080
dne 29081
intro 29082
mp 29037 2753 2753
intro 29084
intro 29085
mp 29039 2753 29086
intro 29087
dne 29088
mp 29037 29083 29089
intro 29090
mp 7405 2753 2753
intro 29092
intro 29093
mp 29039 2753 29094
intro 29095
dne 29096
mp 7405 29091 29097
intro 29098
mp 29040 29099 2753
mp 29055 2753 29100
intro 29101
gen 29102
mp 29042 29044 29103
intro 29104
dne 29105
subst 29032 193 5 13080 29106
mp 29029 2753 29107
intro 29108
gen 29109
mp 196 26440 29110
intro 29111
dne 29112
intro 29113
gen 29114
gen 29115
mp 267 29026 29116
intro 29117
= 237 168
imp 29119 89
all 29120
imp 29121 89
imp 29122 89
imp 235 29123
imp 29124 89
imp 29125 89
all 29126
imp 29127 89
imp 247 29128
all 29129
= 29033 0
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
imp 7405 29135
imp 29136 89
imp 29137 89
all 29138
imp 29139 89
ind 247
+ 58 0
= 29142 0
imp 29143 89
all 29144
imp 29145 89
imp 29146 89
imp 229 29147
imp 29148 89
spec 29138 0 2753
* 193 0
+ 29151 0
= 29152 0
spec 29144 0 2753
* 6 0
+ 29155 0
= 29156 1
mul0 193
law 29158
add0 29151
law 29160
subst 29157 29151 0 29159 29161
mp 29153 29154 29162
intro 29163
mp 29146 27354 29164
intro 29165
mp 29149 29150 29166
intro 29167
mp 29140 29141 29168
+ 368 5
= 29170 231
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
imp 24803 29175
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
mp 241 2753 2753
intro 29181
intro 29182
mp 243 2753 29183
intro 29184
dne 29185
+ 22461 5
= 29187 357
imp 29188 89
all 29189
imp 29190 89
imp 29191 89
imp 24885 29192
imp 29193 89
imp 29194 89
all 29195
imp 29196 89
= 6 231
imp 29198 89
= 20327 357
imp 29200 89
all 29201
imp 29202 89
+ 368 168
= 29204 231
imp 29205 89
all 29206
imp 29207 89
imp 29208 89
imp 29203 29209
imp 29210 89
spec 29195 6 2753
imp 11644 89
= 2097 5
imp 29214 89
all 29215
imp 29216 89
imp 29213 29217
imp 7429 29218
spec 210 6 2753
spec 29219 231 29220
mp 21617 29221 2753
mp 29199 29222 2753
mp 29203 2753 29223
+ 236 6
= 29225 168
spec 29206 1 2753
+ 365 168
= 29228 1
s 237
s 22449
= 29231 193
refl 29230
law 29233
subst 29232 237 17 2753 29234
addS 236 5
law 29236
subst 29229 29230 168 29235 29237
mp 29226 29227 29238
intro 29239
mp 29208 29224 29240
intro 29241
mp 29211 29212 29242
intro 29243
mp 29197 2753 29244
intro 29245
+ 368 0
= 29247 231
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
imp 22826 29252
imp 29253 89
spec 29195 0 2753
spec 229 112 2753
mp 22826 2753 29256
* 231 193
+ 29258 0
= 29259 168
spec 29249 193 2753
+ 28740 0
= 29262 1
+ 236 231
= 28586 1
+ 64 1
+ 64 168
= 29266 29267
= 1 357
refl 6
law 29270
subst 27411 6 231 2753 29271
subst 29269 231 6 29272 11537
+ 58 6
refl 29274
law 29275
subst 29268 6 231 29273 29276
subst 29265 29225 168 29238 29277
mulS 231 1
law 29279
add0 29258
law 29281
subst 29263 29258 29264 29280 29282
subst 29263 29264 168 29278 29283
mp 29260 29261 29284
intro 29285
mp 29251 29257 29286
intro 29287
mp 29254 29255 29288
intro 29289
mp 29197 2753 29290
intro 29291
mp 29199 29246 29292
intro 29293
dne 29294
mp 29197 2753 29295
intro 29296
gen 29297
mp 240 29186 29298
intro 29299
dne 29300
intro 29301
mp 243 2753 22616
intro 29303
dne 29304
mp 235 29302 29305
mp 29180 2753 29306
intro 29307
gen 29308
mp 246 2753 29309
intro 29310
dne 29311
intro 29312
gen 29313
mp 29130 29169 29314
gen 29315
mp 249 29118 29316
intro 29317
gen 28928
mp 230 29318 29319
intro 29320
mp 192 13022 28906
intro 29322
gen 29323
mp 225 29321 29324
intro 29325
+ 11649 1
= 29327 11645
imp 29328 89
all 29329
imp 29330 89
= 18508 18
imp 29332 89
all 29333
imp 29334 89
imp 29335 11045
all 29336
spec 166 5 2753
spec 29337 1 29338
spec 164 51 29339
= 169 11645
imp 29341 89
all 29342
imp 29343 89
= 29327 168
imp 29345 89
all 29346
imp 29347 89
+ 7717 1
= 29349 231
imp 29350 89
all 29351
imp 29352 89
= 29349 5
imp 29354 89
all 29355
imp 29356 89
imp 7429 29357
imp 29353 29358
+ 7722 1
= 29360 17
imp 29361 89
all 29362
imp 29363 89
= 29360 5
imp 29365 89
all 29366
imp 29367 89
imp 108 29368
imp 29364 29369
all 29370
spec 125 11645 2753
spec 29371 6 29372
spec 29359 12997 29373
= 11645 6
imp 11651 29357
spec 110 11645 2753
spec 29376 6 29377
subst 27411 6 9993 11668 29271
subst 11651 9993 6 29379 11648
mp 29375 29378 29380
mp 29348 29374 29381
= 7 11645
imp 29383 89
all 29384
imp 29385 89
imp 186 7429
imp 28334 29387
spec 19218 193 19219
spec 29388 12997 29389
mp 173 29390 2753
= 193 12997
spec 14051 12997 14052
subst 14058 12997 219 14057 14071
subst 14050 219 12997 29394 14081
mp 29392 29393 29395
mp 29386 29391 29396
mp 29344 29382 29397
mp 29331 29340 29398
intro 29399
gen 29400
gen 29401
mp 218 29326 29402
intro 29403
spec 19218 1 19219
spec 7431 5 29405
spec 20604 1 20605
mp 108 29407 2753
mp 187 29408 2753
mp 186 29406 29409
mp 204 29410 2753
mp 21654 21655 29411
intro 29412
dne 29413
intro 29414
intro 29415
gen 29416
gen 29417
mp 215 29404 29418
intro 29419
spec 428 1 2753
+ 357 5
= 29422 1
= 1 133
refl 135
law 29425
subst 29424 135 17 2753 29426
subst 311 17 135 29427 6748
= 29422 128
+ 51 11623
+ 112 193
+ 127 6
= 1 29432
= 29432 1
+ 127 9993
= 29435 1
+ 51 11585
= 29437 219
spec 7719 1 7720
refl 18488
law 29440
subst 29438 113 11623 29439 29441
+ 127 219
+ 51 128
= 29443 29444
spec 23672 51 23673
spec 29445 1 29446
subst 29436 18488 29430 29442 29447
= 29432 128
refl 29431
law 29450
subst 29449 193 219 14081 29451
subst 29434 18487 29430 29448 29452
subst 29433 29431 29430 29453 29451
+ 7714 1
+ 18485 5
= 29456 1
+ 18485 1
= 29458 29444
spec 25170 112 25171
spec 29459 1 29460
subst 29457 18488 29430 29442 29461
= 29422 13
refl 380
law 29464
subst 29463 231 7714 7749 29465
subst 29423 29455 29430 29462 29466
subst 29423 29430 29431 29454 29467
subst 29429 193 5 13080 29468
subst 29423 135 17 29428 29469
mp 2318 29421 29470
intro 29471
mp 430 2753 29472
intro 29473
gen 29474
mp 196 13023 29475
intro 29476
dne 29477
mp 2321 2753 29478
intro 29479
= 112 113
subst 29481 0 1 12397 18226
subst 1766 25 5 2753 29482
mp 37 2753 29483
intro 29484
dne 29485
mp 2321 2753 29486
intro 29487
mp 192 29480 29488
intro 29489
dne 29490
mp 2321 2753 29491
intro 29492
gen 29493
mp 107 2753 29494
intro 29495
dne 29496
intro 29497
intro 29498
gen 29499
gen 29500
mp 211 29420 29501
intro 29502
= 8 168
imp 29504 89
all 29505
imp 29506 89
imp 1997 29507
all 29508
imp 206 29509
all 29510
imp 97 89
imp 29512 2138
all 29513
ind 206
mp 97 2753 7437
intro 29516
dne 29517
intro 29518
gen 29519
mp 29514 29515 29520
= 25 231
imp 29522 89
all 29523
imp 29524 89
spec 175 1 2753
spec 174 17 29526
imp 13107 614
spec 29528 1 2753
imp 848 3391
spec 175 17 2753
spec 29530 1 29531
mp 121 29532 2753
subst 2325 193 5 13080 29533
mp 2321 2753 29534
intro 29535
mp 560 29529 29536
mp 552 29527 29537
subst 13371 193 5 13080 29538
mp 29525 2753 29539
intro 29540
gen 29541
mp 196 13023 29542
intro 29543
dne 29544
mp 29507 2753 29545
intro 29546
spec 97 6 2753
subst 2095 0 1 12397 29548
mp 29507 2753 29549
intro 29550
mp 192 29547 29551
intro 29552
dne 29553
intro 29554
gen 29555
intro 29556
gen 29557
mp 29511 29521 29558
mp 207 29503 29559
intro 29560
= 193 0
imp 29562 89
= 6 193
imp 29564 89
all 29565
imp 29566 89
imp 29563 29567
imp 198 29568
all 29569
imp 1900 89
= 0 193
imp 29572 89
all 29573
imp 29574 89
imp 29571 29575
ind 198
mp 1900 2753 3840
intro 29578
dne 29579
intro 29580
mp 29576 29577 29581
= 193 193
spec 29565 1 2753
refl 193
law 29585
mp 29583 29584 29586
intro 29587
intro 29588
intro 29589
gen 29590
mp 29570 29582 29591
mp 199 29561 29592
intro 29593
mp 186 29406 2753
spec 110 1 2753
spec 109 5 29596
subst 331 5 1 2753 6777
mp 1748 29597 29598
mp 204 29595 29599
mp 21654 21655 29600
intro 29601
intro 29602
gen 29603
gen 29604
mp 190 29594 29605
intro 29606
nz 1
law 29608
+ 5 193
= 29610 11652
+ 1 6
= 29612 8646
imp 29613 2086
= 17516 13
= 168 5
imp 29615 29616
all 29617
spec 46 193 2753
spec 29618 0 29619
spec 29614 5 29620
+ 17 6
= 29622 1
= 1 11654
refl 11652
law 29625
subst 29624 11652 5 11658 29626
subst 25704 5 11652 29627 2753
+ 17 9993
= 29629 1
+ 17 219
= 29631 25713
spec 23516 51 23517
spec 29632 1 29633
subst 29630 24661 25701 25711 29634
= 29622 25
refl 29610
law 29637
subst 29636 193 219 14081 29638
subst 29623 24660 25701 29635 29639
subst 29623 25701 7 25723 29640
subst 29623 7 11652 29628 29641
mp 29611 29621 29642
mp 29562 29609 29643
mp 89 2753 29644
intro 29645
gen 29646
mp 179 2753 29647
intro 29648
dne 29649
intro 29650
gen 29651
mp 182 29607 29652
intro 29653
spec 28332 1 2753
= 11751 193
= 1 135
refl 25
law 29658
subst 29657 25 5 2753 29659
subst 331 5 25 29660 6777
= 11751 1
+ 51 42
s 25
= 1 11752
= 11752 1
+ 42 51
+ 5 112
+ 29668 51
= 29669 1
+ 1 11619
spec 24662 17 24664
+ 1 11649
+ 5 7717
= 29674 8
refl 29673
law 29676
subst 29675 11649 11619 18462 29677
+ 29668 1
= 29679 23514
spec 22 17 23234
spec 29680 51 29681
subst 29670 29673 29671 29678 29682
subst 29670 29671 29663 29672 29683
s 42
= 1 29669
+ 42 0
s 29687
+ 29668 0
s 29689
= 29690 193
add0 42
law 29692
refl 29688
law 29694
subst 29691 29687 42 29693 29695
addS 42 0
law 29697
subst 29670 29688 29685 29696 29698
refl 29667
law 29700
subst 29686 29667 29685 29699 29701
= 11752 193
spec 11624 1 11625
refl 29664
law 29705
subst 29703 25 42 29704 29706
subst 29666 29685 29667 29702 29707
subst 29666 29667 29663 29684 29708
subst 29665 29664 29663 29709 29706
+ 7714 5
= 29711 1
+ 51 135
= 29713 219
refl 25713
law 29715
subst 29714 25 42 29704 29716
= 29455 18488
spec 25170 17 25171
spec 29718 1 29719
subst 29712 25713 29663 29717 29720
= 11751 13
refl 169
law 29723
subst 29722 168 11619 18475 29724
subst 29662 25712 29663 29721 29725
subst 29662 29663 29664 29710 29726
subst 29656 25 5 29661 29727
mp 170 29655 29728
intro 29729
mp 28334 2753 29730
intro 29731
gen 29732
mp 107 2753 29733
intro 29734
dne 29735
intro 29736
gen 29737
gen 29738
mp 176 29654 29739
intro 29740
spec 130 1 2753
+ 113 5
= 29743 18
= 18508 113
= 11585 112
imp 29745 29746
= 21142 8
= 21141 5
imp 29748 29749
all 29750
spec 40 113 2753
spec 29751 17 29752
spec 29747 5 29753
+ 11585 17
= 29755 1
+ 1 29668
+ 133 5
= 1 29758
= 29758 1
+ 18431 5
= 29761 1
+ 5 11623
spec 32 112 23532
+ 17 11585
= 29765 25
refl 23514
law 29767
subst 29766 113 11623 29439 29768
+ 18431 1
+ 17 128
= 29770 29771
spec 23198 112 23199
spec 29772 1 29773
subst 29762 23514 29763 29769 29774
subst 29762 29763 29757 29764 29775
= 29758 13
spec 7719 5 7720
refl 159
law 29779
subst 29777 135 29668 29778 29780
subst 29760 29679 29757 29776 29781
subst 29759 159 29757 29782 29780
+ 11623 5
+ 5 127
+ 29785 17
= 29786 1
+ 1 135
+ 5 133
= 29789 8
refl 29788
law 29791
subst 29790 135 29668 29778 29792
+ 29785 1
= 29794 18491
spec 22 112 23234
spec 29795 5 29796
subst 29787 29788 29757 29793 29797
= 29755 42
refl 29743
law 29800
subst 29799 113 11623 29439 29801
subst 29756 29784 29757 29798 29802
subst 29756 29757 159 29783 29803
subst 29756 159 18 2753 29804
mp 29744 29754 29805
mp 114 29742 29806
intro 29807
mp 132 2753 29808
intro 29809
gen 29810
mp 162 2753 29811
intro 29812
dne 29813
intro 29814
gen 29815
gen 29816
gen 29817
mp 167 29741 29818
intro 29819
= 11298 146
imp 29821 89
all 29822
imp 29823 89
= 28089 1289
imp 29825 89
all 29826
imp 29827 89
+ 1921 9569
+ 1289 29829
= 29830 146
spec 29826 29829 2753
+ 17829 64
+ 16978 29833
= 29834 1209
= 1 23092
refl 717
law 29837
subst 29836 717 127 2753 29838
subst 2690 127 717 29839 10522
* 23092 5
+ 17829 29841
+ 16978 29842
* 23092 1
= 29843 29844
= 1 11585
refl 113
law 29847
subst 29846 113 17 2753 29848
subst 311 17 113 29849 6748
= 29843 1
+ 1921 1009
+ 11979 29852
+ 64 29853
* 717 113
* 23092 11585
= 1 29856
= 29856 1
+ 5 359
* 29859 11623
+ 17 750
* 29861 29785
= 29862 1
+ 64 1921
+ 11979 1009
+ 29864 29865
+ 2139 17829
+ 1088 20059
+ 29867 29868
= 29869 1
+ 1921 29865
+ 64 29871
+ 17829 29868
+ 2139 29873
= 29874 11520
+ 17829 11962
+ 1088 17901
= 29876 29877
spec 26132 11979 26133
spec 29878 1009 29879
refl 29872
law 29881
subst 29875 29871 29853 29880 29882
+ 29867 1
+ 2139 17901
= 29884 29885
spec 24010 1921 24011
spec 29886 29865 29887
subst 29870 29872 29854 29883 29888
* 5 11623
* 359 11623
+ 29890 29891
* 17 29785
* 750 29785
+ 29893 29894
= 29895 1
+ 29864 29891
+ 29867 29894
= 29898 29884
= 29894 1
+ 12423 1289
+ 17017 16978
= 29902 1
+ 11979 1289
+ 1088 16978
= 29905 11962
spec 17520 112 17521
refl 29904
law 29908
subst 29906 1289 1009 29907 29909
+ 1 16978
= 29902 29911
refl 29901
law 29913
subst 29912 12423 11979 17522 29914
subst 29903 29904 29865 29910 29915
spec 17895 112 17896
subst 29900 29901 29865 29916 29917
refl 29897
law 29919
subst 29899 29891 29865 29918 29920
+ 1 29894
= 29895 29922
= 29893 1
+ 59 1921
+ 69 17829
= 29926 17830
refl 29925
law 29928
subst 29927 59 64 25210 29929
spec 23301 1 23302
spec 72 112 29931
subst 29924 29925 29864 29930 29932
refl 29892
law 29934
subst 29923 29890 29864 29933 29935
subst 29896 29897 29866 29921 29936
* 29861 1
+ 70 17518
= 29938 29939
* 135 1
+ 313 59
= 29941 29942
all 29943
spec 80 5 2753
spec 29944 359 29945
spec 29940 11623 29946
subst 29863 29892 29866 29937 29947
subst 29863 29866 29854 29889 29948
* 29859 113
* 29861 11585
= 29951 29938
refl 29950
law 29953
subst 29952 113 11623 29439 29954
* 1 11585
= 29856 29956
spec 17689 5 17690
refl 29855
law 29959
subst 29957 717 29859 29958 29960
subst 29858 29950 29860 29955 29961
subst 29858 29860 29854 29949 29962
subst 29857 29855 29854 29963 29960
+ 11979 1921
+ 64 29965
+ 1009 29966
+ 1088 17829
+ 2139 29968
+ 20059 29969
= 29970 1
+ 1009 29965
+ 64 29972
+ 20059 29968
+ 2139 29974
= 29975 11520
= 29974 1
+ 1009 1921
+ 11979 29978
+ 20059 17829
+ 1088 29980
= 29981 11962
+ 20059 1
+ 1 20059
= 29983 29984
spec 15 1009 2753
spec 29985 1921 29986
refl 29979
law 29988
subst 29982 29978 29852 29987 29989
+ 20059 11962
+ 1088 29983
= 29991 29992
+ 20086 8
+ 20086 1
+ 5 29995
= 29994 29996
all 29997
spec 34 1009 2753
spec 29998 11979 29999
spec 29993 1921 30000
subst 29977 29979 29853 29990 30001
refl 29973
law 30003
subst 29976 29972 29853 30002 30004
+ 20059 11520
+ 2139 29983
= 30006 30007
spec 29998 64 29999
spec 30008 29965 30009
subst 29971 29973 29854 30005 30010
* 717 1
+ 1921 30012
+ 1009 30013
+ 20059 29842
= 30015 29983
= 29842 1
+ 64 11979
+ 1921 30018
+ 2139 1088
+ 17829 30020
= 30021 1
+ 1921 11979
+ 64 30023
+ 17829 1088
+ 2139 30025
= 30026 11520
spec 25971 11979 25972
refl 30024
law 30029
subst 30027 30023 29965 30028 30030
+ 17829 11520
= 30032 29885
spec 26132 64 26133
spec 30033 11979 30034
subst 30022 30024 29966 30031 30035
= 29842 17901
= 29841 1
* 29859 1
* 29861 5
= 30040 1
+ 59 12423
+ 69 17017
= 30043 1
+ 64 12423
+ 2139 17017
= 30046 11520
refl 30045
law 30048
subst 30047 12423 11979 17522 30049
= 30043 17702
refl 30042
law 30052
subst 30051 59 64 25210 30053
subst 30044 30045 30018 30050 30054
spec 29940 1 29946
subst 30041 30042 30018 30055 30056
= 29841 64
refl 30012
law 30059
subst 30058 717 29859 29958 30060
subst 30038 30039 30018 30057 30061
refl 30013
law 30063
subst 30037 30012 30018 30062 30064
subst 30017 30019 29966 30036 30065
refl 30014
law 30067
subst 30016 30013 29966 30066 30068
+ 1 29842
= 29843 30070
+ 1289 30013
refl 30072
law 30073
subst 30071 1289 1009 29907 30074
subst 29851 30014 29967 30069 30075
subst 29851 29967 29854 30011 30076
subst 29851 29854 29855 29964 30077
subst 29845 113 17 29850 30078
subst 29835 717 127 29840 30079
mp 29831 29832 30080
intro 30081
mp 29828 2753 30082
intro 30083
gen 30084
mp 116 2753 30085
intro 30086
dne 30087
mp 29824 2753 30088
intro 30089
gen 30090
mp 131 2753 30091
intro 30092
dne 30093
intro 30094
intro 30095
gen 30096
gen 30097
gen 30098
gen 30099
mp 158 29820 30100
intro 30101
+ 11720 1
= 30103 133
imp 30104 89
all 30105
imp 30106 89
+ 1292 1
= 30108 11720
imp 30109 89
all 30110
imp 30111 89
+ 11720 8
= 30113 133
spec 30110 8 2753
+ 1292 18
= 30116 11623
+ 23092 1
= 30116 30118
= 30116 1
+ 5 18482
+ 1 30121
+ 717 113
+ 23092 11585
= 1 30124
= 30124 1
+ 29859 11623
+ 29861 29785
= 30128 1
+ 1 18482
+ 5 30130
spec 32 18482 23532
+ 359 11623
+ 5 30133
+ 750 29785
+ 17 30135
= 30136 25
= 30135 1
+ 1 11720
+ 5 1292
= 30140 8
spec 17689 112 17690
refl 30139
law 30143
subst 30141 11720 18482 30142 30144
+ 757 8
+ 5 2537
= 30146 30147
all 30148
spec 34 359 2753
spec 30149 1 30150
spec 18454 112 30151
subst 30138 30139 30130 30145 30152
refl 30134
law 30154
subst 30137 30133 30130 30153 30155
+ 29861 1
+ 17 2542
= 30157 30158
spec 23198 359 23199
spec 30159 11623 30160
subst 30129 30134 30131 30156 30161
subst 30129 30131 30122 30132 30162
+ 29859 113
+ 29861 11585
= 30165 30157
refl 30164
law 30167
subst 30166 113 11623 29439 30168
+ 1 11585
= 30124 30170
refl 30123
law 30172
subst 30171 717 29859 29958 30173
subst 30126 30164 30127 30169 30174
subst 30126 30127 30122 30163 30175
subst 30125 30123 30122 30176 30173
+ 18482 13
+ 127 750
+ 30179 23243
= 30180 1
+ 1 29859
+ 112 30182
+ 5 29861
+ 127 30184
= 30185 1
+ 112 29859
+ 1 30187
+ 127 29861
+ 5 30189
= 30190 8
+ 127 25
= 30192 29771
spec 23672 5 23673
spec 30193 359 30194
refl 30188
law 30196
subst 30191 30187 30121 30195 30197
spec 18492 29859 23680
subst 30186 30188 30122 30198 30199
+ 359 13
+ 112 30201
+ 750 23243
+ 127 30203
= 30204 128
= 30203 1
+ 1 717
+ 5 23092
= 30208 8
refl 30207
law 30210
subst 30209 717 29859 29958 30211
spec 18454 5 30151
subst 30206 30207 30182 30212 30213
refl 30202
law 30215
subst 30205 30201 30182 30214 30216
+ 30179 1
+ 127 2542
= 30218 30219
+ 717 1
= 30221 23669
all 30222
spec 23 112 2753
spec 30223 359 30224
spec 30220 13 30225
subst 30181 30202 30183 30217 30226
subst 30181 30183 30122 30200 30227
+ 18482 8
+ 30179 18
= 30230 30218
refl 30229
law 30232
subst 30231 8 13 23475 30233
+ 1 18
= 30116 30235
refl 30113
law 30237
subst 30236 11720 18482 30142 30238
subst 30120 30229 30178 30234 30239
subst 30120 30178 30122 30228 30240
subst 30120 30122 30123 30177 30241
subst 30119 113 17 29850 30242
subst 30117 717 127 29840 30243
mp 30114 30115 30244
intro 30245
mp 30112 2753 30246
intro 30247
gen 30248
mp 116 2753 30249
intro 30250
dne 30251
mp 30107 2753 30252
intro 30253
gen 30254
mp 131 2753 30255
intro 30256
dne 30257
intro 30258
intro 30259
gen 30260
gen 30261
gen 30262
gen 30263
mp 145 30102 30264
intro 30265
= 18490 17
spec 27557 8 2753
+ 359 18
= 30269 1
= 30269 13
= 1 21141
subst 30272 11585 112 2753 21263
subst 7476 112 11585 30273 7882
+ 1 29785
+ 21141 5
= 1 30276
= 30276 1
+ 21427 5
= 30279 1
+ 5 7718
spec 32 127 23532
+ 17 717
= 30283 25
spec 18443 1 18444
refl 18491
law 30286
subst 30284 128 7718 30285 30287
+ 21427 1
+ 17 2244
= 30289 30290
spec 23198 127 23199
spec 30291 1 30292
subst 30280 18491 30281 30288 30293
subst 30280 30281 30275 30282 30294
= 30276 13
spec 18443 5 18444
refl 18508
law 30298
subst 30296 11585 29785 30297 30299
subst 30278 29794 30275 30295 30300
subst 30277 18508 30275 30301 30299
+ 127 13
+ 359 23243
= 30304 1
+ 5 21141
= 30306 8
refl 30170
law 30308
subst 30307 11585 29785 30297 30309
spec 18455 1 18456
spec 23671 5 30311
subst 30305 30170 30275 30310 30312
= 30269 2244
refl 18490
law 30315
subst 30314 8 13 23475 30316
subst 30270 30303 30275 30313 30317
subst 30270 30275 18508 30302 30318
subst 30271 11585 112 30274 30319
subst 30270 113 17 29850 30320
mp 30267 30268 30321
intro 30322
mp 27559 2753 30323
intro 30324
gen 30325
mp 116 2753 30326
intro 30327
dne 30328
mp 11045 2753 30329
intro 30330
gen 30331
mp 116 2753 30332
intro 30333
dne 30334
intro 30335
intro 30336
gen 30337
gen 30338
gen 30339
mp 126 30266 30340
intro 30341
= 11652 1
spec 106 0 2753
= 11654 1
subst 30345 5 1 2753 11658
mp 30343 30344 30346
intro 30347
intro 30348
gen 30349
gen 30350
mp 111 30342 30351
intro 30352
= 12997 193
spec 100 51 2753
= 1 6
subst 30356 193 219 14081 29586
subst 14059 219 193 30357 14057
mp 30354 30355 30358
intro 30359
gen 30360
mp 103 30353 30361
intro 30362
spec 95 1 2753
mp 3 30364 28210
intro 30365
gen 30366
mp 98 30363 30367
intro 30368
= 8646 1
spec 90 0 2753
mp 30370 30371 14063
intro 30372
gen 30373
mp 93 30369 30374
intro 30375
* 69 193
* 5 193
* 17 30378
= 30377 30379
imp 84 30380
all 30381
* 59 0
* 5 13003
= 30383 30384
ind 84
* 69 0
= 30387 1
= 9447 70
= 1 9496
mul0 1
law 30391
refl 13003
law 30393
subst 30390 13003 0 30392 30394
refl 9496
law 30396
subst 30389 0 13003 30395 30397
= 1 9447
subst 30399 9496 0 9511 30397
subst 2531 9496 30384 30398 30400
mul0 59
law 30402
subst 30388 0 30384 30401 30403
mp 30385 30386 30404
* 279 6
= 30406 1
+ 82 69
* 279 5
+ 30409 279
= 30410 1
+ 83 69
+ 26380 279
= 30413 1
+ 59 5
* 17 30415
+ 69 17
* 112 30417
= 30418 313
= 1 2363
mulS 5 1
law 30421
refl 30378
law 30423
subst 30420 30378 30415 30422 30424
refl 30416
law 30426
subst 30419 30415 30378 30425 30427
= 1 30418
* 112 254
+ 26380 313
= 30430 30431
spec 9944 59 9945
spec 30432 5 30433
subst 30429 30416 30412 30434 30427
subst 30414 30416 30379 30428 30435
= 30410 11634
refl 30408
law 30438
subst 30437 82 83 2753 30439
subst 30411 30412 30379 30436 30440
mulS 69 1
law 30442
subst 30407 30408 30379 30441 30443
intro 30444
gen 30445
mp 30382 30405 30446
gen 30447
gen 30448
mp 87 30376 30449
intro 30450
* 11592 5
= 30452 1
* 1 18
* 5 11592
= 30455 1
+ 14045 64
+ 1921 2139
= 30458 1
+ 70 64
+ 148 2139
= 30461 1070
spec 66 1 2753
spec 65 5 30463
refl 30460
law 30465
subst 30462 64 59 30464 30466
= 30458 11510
spec 65 17 30463
refl 30457
law 30470
subst 30468 14045 70 30469 30471
subst 30459 30460 77 30467 30472
* 5 113
+ 1921 59
= 30474 30475
spec 73 17 23337
spec 30476 5 30477
subst 30456 30457 77 30473 30478
* 11592 1
* 1 11592
= 30480 30481
spec 66 18 2753
spec 30482 1 30483
subst 30453 30454 77 30479 30484
gen 30485
gen 30486
gen 30487
mp 81 30451 30488
intro 30489
* 17 29610
* 17 193
+ 69 30492
= 30491 30493
imp 72 30494
all 30495
* 5 8646
+ 59 9496
= 30497 30498
ind 72
* 17 11652
= 30501 1
= 69 1
+ 59 0
+ 69 0
= 30505 254
refl 30504
law 30507
subst 30506 0 9496 30400 30508
= 1 30505
add0 59
law 30511
subst 30510 30504 59 30512 30508
subst 30503 30504 30498 30509 30513
= 30501 70
refl 30497
law 30516
subst 30515 8646 1 14063 30517
subst 30502 59 30498 30514 30518
mp 30499 30500 30519
* 112 29622
= 30521 1
* 17 9
s 18
* 112 30524
= 30525 1
+ 68 17
* 112 18
+ 30528 112
= 30529 1
+ 71 17
+ 279 148
+ 30532 112
= 30533 1
+ 70 17
+ 69 30535
+ 148 112
+ 279 30537
= 30538 280
* 112 6
= 1 30540
mulS 17 1
law 30542
refl 30492
law 30544
subst 30541 30492 30535 30543 30545
refl 30536
law 30547
subst 30539 30535 30492 30546 30548
+ 30532 1
+ 279 1070
= 30550 30551
+ 19622 1
+ 385 8
= 30553 30554
all 30555
spec 23 69 2753
spec 30556 70 30557
spec 30552 17 30558
subst 30534 30536 30493 30549 30559
= 30529 11623
refl 30527
law 30562
subst 30561 68 71 2753 30563
subst 30530 30531 30493 30560 30564
mulS 17 8
law 30566
subst 30526 30527 30493 30565 30567
= 30521 313
addS 5 1
law 30570
refl 30491
law 30572
subst 30569 29610 9 30571 30573
subst 30522 30523 30493 30568 30574
intro 30575
gen 30576
mp 30496 30520 30577
gen 30578
gen 30579
mp 75 30490 30580
intro 30581
= 30378 27230
imp 65 30583
all 30584
= 13003 48
ind 65
= 9496 1
spec 49 1 2753
refl 48
law 30590
subst 3557 48 0 30589 30591
subst 30588 0 48 30592 30392
mp 30586 30587 30593
= 2363 1
= 30417 1
+ 64 5
* 6 17
= 1 30598
spec 62 1 2753
spec 61 5 30600
refl 27230
law 30602
subst 30599 27230 30597 30601 30603
= 30417 42
refl 30415
law 30606
subst 30605 59 64 2753 30607
subst 30596 30597 27230 30604 30608
subst 30595 30415 27230 30609 30422
intro 30610
gen 30611
mp 30585 30594 30612
gen 30613
mp 67 30582 30614
intro 30615
* 6 193
+ 30378 193
= 30617 30618
imp 61 30619
all 30620
+ 13003 0
= 29151 30622
ind 61
= 29155 1
= 1 9497
add0 13003
law 30627
refl 30622
law 30629
subst 30626 30622 13003 30628 30630
subst 2531 13003 30622 30631 30395
subst 30625 0 30622 30632 29159
mp 30623 30624 30633
* 168 6
= 30635 1
+ 25936 168
= 30637 1
+ 60 6
+ 69 5
+ 30640 168
= 30641 1
+ 60 5
s 30643
+ 30640 17
s 30645
= 30646 1
+ 30415 1
s 30648
+ 30417 5
s 30650
= 30651 1
+ 30415 193
+ 30417 6
= 30654 29612
refl 30653
law 30656
subst 30655 30415 30378 30425 30657
= 1 30654
addS 30415 1
law 30660
subst 30659 30653 30649 30661 30657
subst 30652 30653 30618 30658 30662
= 30646 193
+ 30640 1
+ 254 5
= 30665 30666
+ 687 1
+ 280 5
= 30668 30669
all 30670
spec 29 59 2753
spec 30671 1 30672
spec 30667 5 30673
refl 30644
law 30675
subst 30664 30643 30648 30674 30676
subst 30647 30649 30618 30663 30677
addS 60 5
law 30679
subst 30642 30644 30618 30678 30680
= 30637 17516
subst 30682 58 60 2753 29276
subst 30638 30639 30618 30681 30683
mulS 6 1
law 30685
subst 30636 29274 30618 30684 30686
intro 30687
gen 30688
mp 30621 30634 30689
gen 30690
mp 63 30616 30691
intro 30692
* 51 193
= 30694 193
imp 56 30695
all 30696
* 51 0
= 30698 0
ind 56
mul0 51
law 30701
mp 30699 30700 30702
* 51 6
= 30704 1
+ 55 51
+ 452 51
= 30707 1
+ 55 0
s 30709
+ 452 0
s 30711
= 30712 1
subst 14073 55 1 2753 14076
= 30712 193
add0 55
law 30716
refl 30710
law 30718
subst 30715 30709 55 30717 30719
subst 30713 14046 193 30714 30720
addS 55 0
law 30722
subst 30708 30710 193 30721 30723
mulS 51 1
law 30725
subst 30705 30706 193 30724 30726
intro 30727
gen 30728
mp 30697 30703 30729
mp 57 30693 30730
intro 30731
= 23285 1
+ 13003 1
+ 9496 5
= 30735 1
= 30735 13
refl 30734
law 30738
subst 30737 13003 0 30392 30739
subst 30736 2 1 28210 30740
mulS 1 0
law 30742
subst 30733 30734 1 30741 30743
gen 30744
mp 54 30732 30745
intro 30746
* 0 193
= 30748 0
imp 49 30749
all 30750
* 0 0
= 30752 0
ind 49
mul0 0
law 30755
mp 30753 30754 30756
* 0 6
= 30758 1
+ 48 0
+ 3556 0
= 30761 1
add0 48
law 30763
subst 30762 48 0 2753 30764
mulS 0 1
law 30766
subst 30759 30760 0 30765 30767
intro 30768
gen 30769
mp 30751 30757 30770
mp 50 30747 30771
intro 30772
= 113 25
imp 30774 7475
= 128 8
imp 30776 2796
all 30777
spec 40 17 2753
spec 30778 5 30779
spec 30775 1 30780
= 135 1
= 29668 1
spec 14 5 14056
subst 30783 13 8 30784 2753
subst 30782 42 8 30785 29704
mp 36 30781 30786
intro 30787
gen 30788
gen 30789
gen 30790
mp 47 30773 30791
intro 30792
+ 17 193
= 30794 29610
imp 30795 37
imp 38 30796
all 30797
= 11652 8646
imp 30799 104
ind 38
subst 30345 8646 1 14063 2753
subst 402 11652 1 30802 29627
intro 30803
mp 30800 30801 30804
= 29664 9
inj 25 8
law 30807
+ 112 6
= 30809 1
subst 30810 29610 9 30571 2753
= 1 30809
addS 17 1
law 30813
refl 30794
law 30815
subst 30812 30794 29664 30814 30816
subst 29666 30794 9 30811 30817
mp 30806 30808 30818
mp 36 2753 30819
intro 30820
intro 30821
gen 30822
mp 30798 30805 30823
gen 30824
gen 30825
mp 41 30793 30826
intro 30827
+ 112 18
= 30829 1
+ 11592 5
= 30831 1
+ 23243 1
+ 17 112
+ 30834 1
= 30835 23930
spec 23198 17 23199
spec 30836 1 30837
= 30831 13
spec 11624 5 11625
refl 19
law 30841
subst 30839 18 23243 30840 30842
subst 30832 30833 31 30838 30843
= 1 30831
+ 11592 1
= 30846 23929
spec 18510 5 18511
spec 30847 1 30848
subst 30845 19 20 30849 30842
subst 30830 19 31 30844 30850
gen 30851
gen 30852
gen 30853
mp 35 30828 30854
intro 30855
+ 17 13
+ 135 17
= 1 30858
spec 18510 1 18511
spec 23197 5 30860
refl 26
law 30862
subst 30859 26 30857 30861 30863
= 30829 113
refl 20
law 30866
subst 30865 8 13 23475 30867
subst 30830 30857 26 30864 30868
subst 30832 20 26 30869 30849
gen 30870
gen 30871
gen 30872
mp 30 30856 30873
intro 30874
+ 18 193
+ 17 29610
= 30876 30877
imp 21 30878
all 30879
+ 8 0
+ 5 8646
= 30881 30882
ind 21
+ 18 0
= 30885 1
= 18 25
= 1 11652
refl 8646
law 30889
subst 30888 8646 1 14063 30890
refl 8
law 30892
subst 30887 1 8646 30891 30893
add0 8
law 30895
subst 30886 8 30882 30894 30896
mp 30883 30884 30897
+ 11592 6
= 30899 1
s 19
s 30831
= 30902 1
s 20
s 30829
= 30905 1
+ 17 9
+ 112 30524
= 30908 113
= 1 29622
subst 30910 29610 9 30571 29638
refl 30907
law 30912
subst 30909 9 29610 30911 30913
= 1 30908
addS 17 8
law 30916
subst 30915 30907 30904 30917 30913
subst 30906 30907 30877 30914 30918
= 30902 193
refl 30901
law 30921
subst 30920 19 20 2753 30922
subst 30903 30904 30877 30919 30923
addS 18 1
law 30925
subst 30900 30901 30877 30924 30926
intro 30927
gen 30928
mp 30880 30898 30929
gen 30930
gen 30931
mp 24 30875 30932
intro 30933
= 29610 25696
imp 14 30935
all 30936
= 8646 2
ind 14
+ 0 5
= 1 30940
refl 2
law 30942
subst 30941 2 1 28210 30943
subst 30343 1 2 30944 14063
mp 30938 30939 30945
= 30524 1
s 13
= 1 25699
spec 11 1 2753
spec 10 5 30950
subst 30949 25696 30948 30951 25729
= 30524 193
refl 9
law 30954
subst 30953 8 13 2753 30955
subst 30947 30948 25696 30952 30956
subst 29623 9 25696 30957 30571
intro 30958
gen 30959
mp 30937 30946 30960
gen 30961
mp 16 30934 30962
intro 30963
+ 6 193
s 29610
= 30965 30966
imp 10 30967
all 30968
+ 193 0
= 30970 14060
ind 10
+ 6 0
= 30973 1
subst 29564 1 8646 30891 29586
add0 193
law 30976
subst 30974 193 14060 30975 30977
mp 30971 30972 30978
+ 168 6
= 30980 1
s 7
s 25702
= 30983 1
s 9
s 30524
= 30986 193
refl 30985
law 30988
subst 30987 9 29610 30911 30989
= 30983 193
refl 30982
law 30992
subst 30991 7 9 2753 30993
subst 30984 30985 30966 30990 30994
addS 6 1
law 30996
subst 30981 30982 30966 30995 30997
intro 30998
gen 30999
mp 30969 30979 31000
gen 31001
mp 12 30964 31002
intro 31003
+ 0 193
= 31005 193
imp 3 31006
all 31007
= 9506 0
ind 3
mp 31009 31010 9508
+ 0 6
= 31012 1
s 2
s 30940
= 31015 193
refl 31014
law 31017
subst 31016 2 1 2753 31018
addS 0 1
law 31020
subst 31013 31014 193 31019 31021
intro 31022
gen 31023
mp 31008 31011 31024
mp 4 31004 31025"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = (0 * n13))) → (((((n10 = 0) → (n14 = (0 * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = (0 * n13))) → (((((n10 = 0) → (n14 = (0 * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = (0 * n13))) → (((((n10 = 0) → (n14 = (0 * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = (0 * n13))) → (((((n10 = 0) → (n14 = (0 * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n5 = n6)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n1))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = (0 * n13))) ∧ (((n10 = 0) → (n14 = (0 * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n1))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = (0 * n13))) ∧ (((n10 = 0) → (n14 = (0 * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n3))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = (0 * n13))) ∧ (((n10 = 0) → (n14 = (0 * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n4))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = (0 * n13))) ∧ (((n10 = 0) → (n14 = (0 * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = 0))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → (n5 = n6)))))))))))) :=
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
