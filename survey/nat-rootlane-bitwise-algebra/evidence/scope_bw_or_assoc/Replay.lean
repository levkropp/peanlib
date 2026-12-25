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
= 3 6
imp 107 227
* 1 13
= 3 229
imp 134 230
imp 107 9
imp 134 9
= 13 0
= 5 0
= 3 0
imp 235 236
imp 234 237
imp 233 238
imp 232 239
= 5 1
= 3 1
imp 241 242
imp 234 243
imp 233 244
imp 232 245
= 13 1
imp 235 242
imp 247 248
imp 233 249
imp 232 250
imp 247 243
imp 233 252
imp 232 253
imp 254 9
imp 251 255
imp 256 9
imp 257 9
imp 246 258
imp 259 9
imp 260 9
imp 240 261
imp 262 9
imp 263 9
imp 231 264
imp 265 9
imp 266 9
imp 228 267
imp 268 9
imp 226 269
imp 208 270
imp 190 271
imp 164 272
imp 149 273
imp 133 274
imp 103 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
all 283
= 121 138
imp 285 9
imp 119 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 114 291
imp 292 9
imp 108 293
imp 294 9
v n13
= 137 296
imp 297 9
imp 119 298
imp 299 9
imp 300 9
all 301
imp 302 9
imp 114 303
imp 304 9
imp 135 305
imp 306 9
v n11
= 153 308
imp 309 9
imp 119 310
imp 311 9
imp 312 9
all 313
imp 314 9
imp 114 315
imp 316 9
imp 151 317
imp 318 9
imp 319 272
imp 307 320
imp 295 321
imp 103 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
= 121 25
imp 332 9
imp 119 333
imp 334 9
imp 335 9
all 336
imp 337 9
imp 114 338
imp 339 9
imp 108 340
imp 341 9
= 153 75
imp 343 9
imp 119 344
imp 345 9
imp 346 9
all 347
imp 348 9
imp 114 349
imp 350 9
imp 151 351
imp 352 9
imp 353 272
imp 307 354
imp 342 355
imp 103 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
= 137 308
imp 366 9
imp 119 367
imp 368 9
imp 369 9
all 370
imp 371 9
imp 114 372
imp 373 9
imp 135 374
imp 375 9
= 153 72
imp 377 9
imp 119 378
imp 379 9
imp 380 9
all 381
imp 382 9
imp 114 383
imp 384 9
imp 151 385
imp 386 9
imp 387 272
imp 376 388
imp 133 389
imp 103 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
= 5 3
imp 399 400
imp 365 401
imp 331 402
imp 284 403
all 404
all 405
all 406
all 407
all 408
all 409
all 410"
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
= 112 51
imp 2550 2551
imp 2547 2552
= 750 51
imp 1445 2551
imp 2554 2555
imp 2554 2552
imp 2557 89
imp 2556 2558
imp 2559 89
imp 2560 89
imp 2553 2561
imp 2562 89
imp 2563 89
imp 2549 2564
imp 2565 89
imp 1446 268
imp 1445 2567
= 127 51
= 17 51
imp 2569 2570
imp 1445 2571
imp 1446 2570
imp 2550 2573
imp 2550 2571
imp 2575 89
imp 2574 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2568 2582
imp 2583 89
imp 1446 269
imp 1328 2585
= 5 51
imp 2569 2587
imp 1328 2588
imp 1446 2587
imp 2551 2590
imp 2551 2588
imp 2592 89
imp 2591 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
imp 2598 89
imp 2586 2599
imp 2600 89
imp 2547 1069
imp 2570 1131
imp 2547 2603
imp 268 1131
imp 2554 2605
imp 2554 2603
imp 2607 89
imp 2606 2608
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
imp 2587 2680
imp 268 2681
imp 2674 2682
imp 2673 2683
= 1 750
imp 269 2685
imp 2570 2686
imp 2674 2687
imp 2673 2688
= 1 359
imp 2587 2690
imp 2570 2691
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
= 1416 51
imp 1131 2941
imp 1446 2942
imp 191 2941
imp 2569 2944
imp 2569 2942
imp 2946 89
imp 2945 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2940 2953
imp 2954 89
= 1648 0
imp 268 2956
imp 269 2957
= 1648 51
imp 2570 2959
imp 269 2960
imp 268 2959
imp 2587 2962
imp 2587 2960
imp 2964 89
imp 2963 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2958 2971
imp 2972 89
imp 1328 1069
imp 1328 2603
imp 2551 2605
imp 2551 2603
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
imp 2551 2587
imp 1446 2988
imp 1328 2587
imp 2569 2990
imp 2569 2988
imp 2992 89
imp 2991 2993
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
= 3002 51
imp 2551 3006
imp 268 3007
imp 1328 3006
imp 2570 3009
imp 2570 3007
imp 3011 89
imp 3010 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
imp 3017 89
imp 3005 3018
imp 3019 89
imp 1445 297
imp 2587 1131
imp 1445 3022
imp 269 1131
imp 2550 3024
imp 2550 3022
imp 3026 89
imp 3025 3027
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
imp 2554 2569
imp 2797 3051
= 757 51
imp 2547 2569
imp 3053 3054
imp 3053 3051
imp 3056 89
imp 3055 3057
imp 3058 89
imp 3059 89
imp 3052 3060
imp 3061 89
imp 3062 89
imp 3050 3063
imp 3064 89
imp 1445 268
imp 2547 3066
imp 2550 2570
imp 2547 3068
imp 1445 2570
imp 2554 3070
imp 2554 3068
imp 3072 89
imp 3071 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3067 3079
imp 3080 89
imp 1445 269
imp 1446 3082
imp 2550 2587
imp 1446 3084
imp 1445 2587
imp 2569 3086
imp 2569 3084
imp 3088 89
imp 3087 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
imp 3094 89
imp 3083 3095
imp 3096 89
imp 2797 1069
imp 2797 2603
imp 3053 2605
imp 3053 2603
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
imp 3053 2551
imp 2631 3127
= 902 51
imp 2797 2551
imp 3129 3130
imp 3129 3127
imp 3132 89
imp 3131 3133
imp 3134 89
imp 3135 89
imp 3128 3136
imp 3137 89
imp 3138 89
imp 3126 3139
imp 3140 89
imp 2547 268
imp 2797 3142
imp 2554 2570
imp 2797 3144
imp 2547 2570
imp 3053 3146
imp 3053 3144
imp 3148 89
imp 3147 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
imp 3154 89
imp 3143 3155
imp 3156 89
imp 2547 269
imp 1328 3158
imp 2554 2587
imp 1328 3160
imp 2547 2587
imp 2551 3162
imp 2551 3160
imp 3164 89
imp 3163 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
imp 3170 89
imp 3159 3171
imp 3172 89
imp 2631 1069
imp 2631 2603
imp 3129 2605
imp 3129 2603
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
imp 3129 2551
imp 2850 3204
= 935 51
imp 2631 2551
imp 3206 3207
imp 3206 3204
imp 3209 89
imp 3208 3210
imp 3211 89
imp 3212 89
imp 3205 3213
imp 3214 89
imp 3215 89
imp 3203 3216
imp 3217 89
imp 2631 2567
imp 2631 2571
imp 3129 2573
imp 3129 2571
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
imp 3206 2605
imp 3206 2603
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
imp 2877 2552
imp 2941 2555
imp 2941 2552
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
imp 2941 2605
imp 2941 2603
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
* 51 112
= 5 3422
imp 2850 3423
* 51 127
= 5 3425
imp 2631 3426
imp 2850 89
imp 2631 89
imp 3429 2987
imp 3428 3430
imp 3429 2989
imp 3428 3432
imp 3429 2991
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
* 51 359
= 1 3475
imp 2850 3476
imp 2877 89
imp 1446 191
imp 1445 3479
imp 3428 3480
imp 3478 3481
imp 2569 1131
imp 1445 3483
imp 3428 3484
imp 3478 3485
imp 1446 1131
imp 2550 3487
imp 3428 3488
imp 3478 3489
imp 2550 3483
imp 3428 3491
imp 3478 3492
imp 3493 89
imp 3490 3494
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
imp 3488 3509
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
= 1 452
imp 3555 3556
* 51 750
= 1 3558
imp 2877 3559
imp 3555 89
imp 2547 297
imp 3478 3562
imp 3561 3563
imp 2547 3022
imp 3478 3565
imp 3561 3566
imp 2554 3024
imp 3478 3568
imp 3561 3569
imp 2554 3022
imp 3478 3571
imp 3561 3572
imp 3573 89
imp 3570 3574
imp 3575 89
imp 3576 89
imp 3567 3577
imp 3578 89
imp 3579 89
imp 3564 3580
imp 3581 89
imp 3582 89
imp 3560 3583
imp 3584 89
imp 3585 89
imp 3557 3586
imp 3587 89
imp 3571 89
imp 3568 3589
imp 3590 89
imp 3591 89
imp 3565 3592
imp 3593 89
imp 3594 89
imp 3562 3595
imp 3596 89
imp 3588 3597
imp 3554 3598
imp 3541 3599
imp 1900 3600
all 3601
= 17 1390
imp 1689 3603
= 2638 1648
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 2637 3609
imp 3610 89
imp 1695 3611
imp 3612 89
imp 3604 3613
imp 3614 89
= 5 1469
imp 1689 3616
= 2655 1390
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 2654 3622
imp 3623 89
imp 1695 3624
imp 3625 89
imp 3617 3626
imp 3627 89
= 1390 0
imp 3629 3556
* 51 17
= 1 3631
imp 3555 3632
imp 3629 89
imp 268 297
imp 3561 3635
imp 3634 3636
imp 268 3022
imp 3561 3638
imp 3634 3639
imp 2570 3024
imp 3561 3641
imp 3634 3642
imp 2570 3022
imp 3561 3644
imp 3634 3645
imp 3646 89
imp 3643 3647
imp 3648 89
imp 3649 89
imp 3640 3650
imp 3651 89
imp 3652 89
imp 3637 3653
imp 3654 89
imp 3655 89
imp 3633 3656
imp 3657 89
imp 3658 89
imp 3630 3659
imp 3660 89
imp 3644 89
imp 3641 3662
imp 3663 89
imp 3664 89
imp 3638 3665
imp 3666 89
imp 3667 89
imp 3635 3668
imp 3669 89
imp 3661 3670
imp 3628 3671
imp 3615 3672
imp 1900 3673
all 3674
all 3675
= 17 1648
imp 1689 3677
= 2638 3002
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 2637 3683
imp 3684 89
imp 1695 3685
imp 3686 89
imp 3678 3687
imp 3688 89
imp 2956 3556
imp 1328 3632
imp 2956 89
imp 2674 3635
imp 3692 3693
imp 2674 3638
imp 3692 3695
imp 2674 3641
imp 3692 3697
imp 2674 3644
imp 3692 3699
imp 3700 89
imp 3698 3701
imp 3702 89
imp 3703 89
imp 3696 3704
imp 3705 89
imp 3706 89
imp 3694 3707
imp 3708 89
imp 3709 89
imp 3691 3710
imp 3711 89
imp 3712 89
imp 3690 3713
imp 3714 89
imp 3715 3670
imp 2666 3716
imp 3689 3717
imp 1900 3718
all 3719
all 3720
all 3721
imp 1446 3556
imp 2673 3693
imp 2673 3695
imp 2673 3697
imp 2673 3699
imp 3727 89
imp 3726 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
imp 3724 3734
imp 3735 89
imp 3736 89
imp 3691 3737
imp 3738 89
imp 3739 89
imp 3723 3740
imp 3741 89
imp 3742 3670
imp 2666 3743
imp 2649 3744
imp 1900 3745
all 3746
all 3747
all 3748
all 3749
imp 3726 2695
imp 3751 89
imp 3752 89
imp 3725 3753
imp 3754 89
imp 3755 89
imp 3724 3756
imp 3757 89
imp 3758 89
imp 3691 3759
imp 3760 89
imp 3761 89
imp 3723 3762
imp 3763 89
imp 3641 2710
imp 3765 89
imp 3766 89
imp 3638 3767
imp 3768 89
imp 3769 89
imp 3635 3770
imp 3771 89
imp 3764 3772
imp 2666 3773
imp 2649 3774
imp 1900 3775
all 3776
all 3777
all 3778
all 3779
all 3780
imp 3725 2698
imp 3782 89
imp 3783 89
imp 3724 3784
imp 3785 89
imp 3786 89
imp 2672 3787
imp 3788 89
imp 3789 89
imp 3723 3790
imp 3791 89
imp 3638 2713
imp 3793 89
imp 3794 89
imp 3635 3795
imp 3796 89
imp 3792 3797
imp 2666 3798
imp 2649 3799
imp 1900 3800
all 3801
all 3802
all 3803
all 3804
all 3805
all 3806
imp 3724 2701
imp 3808 89
imp 3809 89
imp 2672 3810
imp 3811 89
imp 3812 89
imp 2669 3813
imp 3814 89
imp 3635 2716
imp 3816 89
imp 3815 3817
imp 2666 3818
imp 2649 3819
imp 1900 3820
all 3821
all 3822
all 3823
all 3824
all 3825
all 3826
all 3827
spec 2730 0 2753
spec 3828 51 3829
spec 3807 51 3830
spec 3781 51 3831
spec 3750 935 3832
spec 3722 902 3833
spec 3676 127 3834
spec 3602 112 3835
spec 3521 5 3836
refl 0
law 3838
mp 1900 3837 3839
mp 3454 3840 2753
mp 3453 3841 2753
= 5 750
imp 1689 3843
= 2655 757
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 2654 3849
imp 3850 89
imp 1695 3851
imp 3852 89
imp 3844 3853
imp 3854 89
= 1639 0
imp 3856 2547
= 219 2779
imp 3858 89
all 3859
imp 3860 89
v n17
= 7 3862
imp 3863 89
all 3864
imp 3865 89
* 2779 757
+ 3867 1
v n21
= 3868 3869
imp 3870 89
imp 3866 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3861 3876
imp 3877 89
imp 3857 3878
imp 3879 89
imp 3856 2631
* 2779 935
+ 3882 1
v n23
= 3883 3884
imp 3885 89
imp 3866 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3861 3891
imp 3892 89
imp 3881 3893
imp 3894 89
imp 3856 2850
* 2779 1416
+ 3897 1
v n24
= 3898 3899
imp 3900 89
imp 3866 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3861 3906
imp 3907 89
imp 3896 3908
imp 3909 89
= 169 3869
imp 3911 89
all 3912
imp 3913 89
imp 3914 1410
all 3915
all 3916
v n18
s 3918
+ 3919 1
v n19
s 3921
* 3922 5
s 3923
= 3920 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 3918
= 17 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
imp 3937 89
imp 3917 3938
imp 3939 89
imp 3940 89
imp 466 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
v n22
= 169 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 1410
all 3955
all 3956
+ 3922 1
v n20
s 3959
* 3960 5
s 3961
= 3958 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 3921
= 17 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
imp 3975 89
imp 3957 3976
imp 3977 89
imp 3978 89
imp 466 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
= 2779 0
imp 3988 2877
= 219 3862
imp 3990 89
all 3991
imp 3992 89
= 7 3918
imp 3994 89
all 3995
imp 3996 89
* 3862 1469
+ 3998 1
v n25
= 3999 4000
imp 4001 89
imp 3997 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3993 4007
imp 4008 89
imp 3989 4009
imp 4010 89
imp 3988 2850
* 3862 1416
+ 4013 1
= 4014 3899
imp 4015 89
imp 3997 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 3993 4021
imp 4022 89
imp 4012 4023
imp 4024 89
imp 3988 2797
* 3862 902
+ 4027 1
= 4028 3950
imp 4029 89
imp 3997 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 3993 4035
imp 4036 89
imp 4026 4037
imp 4038 89
imp 1689 2680
= 1754 902
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 1753 4045
imp 4046 89
imp 1695 4047
imp 4048 89
imp 4040 4049
imp 4050 89
imp 4051 3508
imp 3454 4052
imp 3472 4053
imp 4039 4054
imp 4025 4055
imp 4011 4056
imp 3987 4057
= 169 3884
imp 4059 89
all 4060
imp 4061 89
imp 4062 1410
all 4063
all 4064
+ 3960 1
s 3869
* 4067 5
s 4068
= 4066 4069
imp 4070 89
all 4071
imp 4072 89
* 1 4069
+ 4074 3959
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4073 4080
imp 4081 89
imp 4082 89
imp 4065 4083
imp 4084 89
imp 4085 89
imp 466 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
= 3862 0
imp 4095 3555
= 219 3918
imp 4097 89
all 4098
imp 4099 89
= 7 3921
imp 4101 89
all 4102
imp 4103 89
* 3918 1390
+ 4105 1
v n26
= 4106 4107
imp 4108 89
imp 4104 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4100 4114
imp 4115 89
imp 4096 4116
imp 4117 89
imp 4095 2877
* 3918 1469
+ 4120 1
= 4121 4000
imp 4122 89
imp 4104 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4100 4128
imp 4129 89
imp 4119 4130
imp 4131 89
imp 4095 2631
* 3918 935
+ 4134 1
= 4135 3884
imp 4136 89
imp 4104 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4100 4142
imp 4143 89
imp 4133 4144
imp 4145 89
imp 1689 2675
= 1754 935
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 1753 4152
imp 4153 89
imp 1695 4154
imp 4155 89
imp 4147 4156
imp 4157 89
imp 4158 3588
imp 3554 4159
imp 3541 4160
imp 4146 4161
imp 4132 4162
imp 4118 4163
imp 4094 4164
all 4165
= 169 3899
imp 4167 89
all 4168
imp 4169 89
imp 4170 1410
all 4171
all 4172
+ 4067 1
s 3950
* 4175 5
s 4176
= 4174 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 3869
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
imp 4190 89
imp 4173 4191
imp 4192 89
imp 4193 89
imp 466 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 3918 0
imp 4203 3629
= 219 3921
imp 4205 89
all 4206
imp 4207 89
= 7 3959
imp 4209 89
all 4210
imp 4211 89
* 3921 1648
+ 4213 1
v n27
= 4214 4215
imp 4216 89
imp 4212 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4208 4222
imp 4223 89
imp 4204 4224
imp 4225 89
imp 4203 3555
* 3921 1390
+ 4228 1
= 4229 4107
imp 4230 89
imp 4212 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4208 4236
imp 4237 89
imp 4227 4238
imp 4239 89
imp 4203 2850
* 3921 1416
+ 4242 1
= 4243 3899
imp 4244 89
imp 4212 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4208 4250
imp 4251 89
imp 4241 4252
imp 4253 89
= 1 935
imp 1689 4255
= 1754 1416
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 1753 4261
imp 4262 89
imp 1695 4263
imp 4264 89
imp 4256 4265
imp 4266 89
imp 4267 3661
imp 3628 4268
imp 3615 4269
imp 4254 4270
imp 4240 4271
imp 4226 4272
imp 4202 4273
all 4274
all 4275
= 169 4000
imp 4277 89
all 4278
imp 4279 89
imp 4280 1410
all 4281
all 4282
+ 4175 1
s 3884
* 4285 5
s 4286
= 4284 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 3950
= 17 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
imp 4300 89
imp 4283 4301
imp 4302 89
imp 4303 89
imp 466 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
= 3921 0
imp 4313 2956
= 219 3959
imp 4315 89
all 4316
imp 4317 89
= 7 3869
imp 4319 89
all 4320
imp 4321 89
* 3959 3002
+ 4323 1
v n28
= 4324 4325
imp 4326 89
imp 4322 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4318 4332
imp 4333 89
imp 4314 4334
imp 4335 89
imp 4313 3629
* 3959 1648
+ 4338 1
= 4339 4215
imp 4340 89
imp 4322 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4318 4346
imp 4347 89
imp 4337 4348
imp 4349 89
imp 4313 1328
* 3959 127
+ 4352 1
= 4353 4000
imp 4354 89
imp 4322 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4318 4360
imp 4361 89
imp 4351 4362
imp 4363 89
= 5 1390
imp 1689 4365
= 2655 1648
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 2654 4371
imp 4372 89
imp 1695 4373
imp 4374 89
imp 4366 4375
imp 4376 89
imp 1689 311
= 1754 127
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 1753 4383
imp 4384 89
imp 1695 4385
imp 4386 89
imp 4378 4387
imp 4388 89
imp 3629 3632
imp 3634 3635
imp 3692 4391
imp 3634 3638
imp 3692 4393
imp 3634 3641
imp 3692 4395
imp 3634 3644
imp 3692 4397
imp 4398 89
imp 4396 4399
imp 4400 89
imp 4401 89
imp 4394 4402
imp 4403 89
imp 4404 89
imp 4392 4405
imp 4406 89
imp 4407 89
imp 4390 4408
imp 4409 89
imp 4410 89
imp 3690 4411
imp 4412 89
imp 4389 4413
imp 4377 4414
imp 3689 4415
imp 4364 4416
imp 4350 4417
imp 4336 4418
imp 4312 4419
all 4420
all 4421
all 4422
= 169 4107
imp 4424 89
all 4425
imp 4426 89
imp 4427 1410
all 4428
all 4429
+ 4285 1
s 3899
* 4432 5
s 4433
= 4431 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 3884
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
imp 4447 89
imp 4430 4448
imp 4449 89
imp 4450 89
imp 466 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 3959 0
imp 4460 3003
= 219 3869
imp 4462 89
all 4463
imp 4464 89
= 7 3950
imp 4466 89
all 4467
imp 4468 89
* 3869 1639
+ 4470 1
v n29
= 4471 4472
imp 4473 89
imp 4469 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4465 4479
imp 4480 89
imp 4461 4481
imp 4482 89
imp 4460 1446
* 3869 359
+ 4485 1
= 4486 4325
imp 4487 89
imp 4469 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4465 4493
imp 4494 89
imp 4484 4495
imp 4496 89
imp 4460 1328
* 3869 127
+ 4499 1
= 4500 4107
imp 4501 89
imp 4469 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4465 4507
imp 4508 89
imp 4498 4509
imp 4510 89
= 17 3002
imp 1689 4512
= 2638 1639
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 2637 4518
imp 4519 89
imp 1695 4520
imp 4521 89
imp 4513 4522
imp 4523 89
= 5 127
imp 1689 4525
= 2655 359
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 2654 4531
imp 4532 89
imp 1695 4533
imp 4534 89
imp 4526 4535
imp 4536 89
imp 3003 3556
imp 1446 3632
imp 3003 89
imp 2673 3635
imp 4540 4541
imp 2673 3638
imp 4540 4543
imp 2673 3641
imp 4540 4545
imp 2673 3644
imp 4540 4547
imp 4548 89
imp 4546 4549
imp 4550 89
imp 4551 89
imp 4544 4552
imp 4553 89
imp 4554 89
imp 4542 4555
imp 4556 89
imp 4557 89
imp 4539 4558
imp 4559 89
imp 4560 89
imp 4538 4561
imp 4562 89
imp 4389 4563
imp 4537 4564
imp 4524 4565
imp 4511 4566
imp 4497 4567
imp 4483 4568
imp 4459 4569
all 4570
all 4571
all 4572
all 4573
= 169 4215
imp 4575 89
all 4576
imp 4577 89
imp 4578 1410
all 4579
all 4580
+ 4432 1
s 4000
* 4583 5
s 4584
= 4582 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 3899
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
imp 4598 89
imp 4581 4599
imp 4600 89
imp 4601 89
imp 466 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
= 3869 0
imp 4611 1445
= 219 3950
imp 4613 89
all 4614
imp 4615 89
= 7 3884
imp 4617 89
all 4618
imp 4619 89
* 3950 750
+ 4621 1
v n30
= 4622 4623
imp 4624 89
imp 4620 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4616 4630
imp 4631 89
imp 4612 4632
imp 4633 89
imp 4611 1446
* 3950 359
+ 4636 1
= 4637 4472
imp 4638 89
imp 4620 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4616 4644
imp 4645 89
imp 4635 4646
imp 4647 89
imp 4611 1328
* 3950 127
+ 4650 1
= 4651 4215
imp 4652 89
imp 4620 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4616 4658
imp 4659 89
imp 4649 4660
imp 4661 89
= 17 359
imp 1689 4663
= 2638 750
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 2637 4669
imp 4670 89
imp 1695 4671
imp 4672 89
imp 4664 4673
imp 4674 89
imp 1445 3556
imp 1445 89
imp 4677 4541
imp 4677 4543
imp 4677 4545
imp 4677 4547
imp 4681 89
imp 4680 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
imp 4687 89
imp 4678 4688
imp 4689 89
imp 4690 89
imp 4539 4691
imp 4692 89
imp 4693 89
imp 4676 4694
imp 4695 89
imp 4389 4696
imp 4537 4697
imp 4675 4698
imp 4662 4699
imp 4648 4700
imp 4634 4701
imp 4610 4702
all 4703
all 4704
all 4705
all 4706
all 4707
= 169 4325
imp 4709 89
all 4710
imp 4711 89
imp 4712 1410
all 4713
all 4714
+ 1478 1
s 4107
* 4717 5
s 4718
= 4716 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 935
= 17 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
imp 4732 89
imp 4715 4733
imp 4734 89
imp 4735 89
imp 466 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 2547 1445
* 757 750
+ 4746 1
v n31
= 4747 4748
imp 4749 89
imp 2764 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 2760 4755
imp 4756 89
imp 4745 4757
imp 4758 89
* 757 359
+ 4760 1
= 4761 4623
imp 4762 89
imp 2764 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 2760 4768
imp 4769 89
imp 3049 4770
imp 4771 89
imp 2547 1328
* 757 127
+ 4774 1
= 4775 4325
imp 4776 89
imp 2764 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 2760 4782
imp 4783 89
imp 4773 4784
imp 4785 89
imp 4786 4699
imp 4772 4787
imp 4759 4788
imp 4744 4789
all 4790
all 4791
all 4792
all 4793
all 4794
all 4795
= 4716 1419
imp 4797 89
all 4798
imp 4799 89
+ 1424 935
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4800 4806
imp 4807 89
imp 4808 89
imp 1413 4809
imp 4810 89
imp 4811 89
imp 466 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
v n32
= 4747 4821
imp 4822 89
imp 2764 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 2760 4828
imp 4829 89
imp 4745 4830
imp 4831 89
= 4761 4748
imp 4833 89
imp 2764 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 2760 4839
imp 4840 89
imp 3049 4841
imp 4842 89
= 4775 4472
imp 4844 89
imp 2764 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 2760 4850
imp 4851 89
imp 4773 4852
imp 4853 89
imp 4854 4699
imp 4843 4855
imp 4832 4856
imp 4820 4857
all 4858
all 4859
all 4860
all 4861
all 4862
all 4863
all 4864
spec 4865 2779 2753
spec 4796 1639 4866
spec 4708 935 4867
spec 4574 902 4868
spec 4423 750 4869
spec 4276 127 4870
spec 4166 112 4871
spec 4058 5 4872
mp 3949 4873 2753
mp 3910 4874 2753
mp 3895 4875 2753
mp 3880 4876 2753
mp 3454 4877 2753
mp 3453 4878 2753
mp 3855 4879 2753
mp 3452 3842 4880
mp 3001 3421 4881
imp 2631 3632
= 1 3422
imp 2797 4884
imp 2797 89
imp 4886 2974
imp 3429 4887
imp 4886 2975
imp 3429 4889
imp 4886 2976
imp 3429 4891
imp 4886 2977
imp 3429 4893
imp 4894 89
imp 4892 4895
imp 4896 89
imp 4897 89
imp 4890 4898
imp 4899 89
imp 4900 89
imp 4888 4901
imp 4902 89
imp 4903 89
imp 4885 4904
imp 4905 89
imp 4906 89
imp 4883 4907
imp 4908 89
imp 3406 89
imp 2850 4884
imp 2631 3473
imp 1328 191
imp 1446 4913
imp 3429 4914
imp 3428 4915
imp 2551 1131
imp 1446 4917
imp 3429 4918
imp 3428 4919
imp 1328 1131
imp 2569 4921
imp 3429 4922
imp 3428 4923
imp 2569 4917
imp 3429 4925
imp 3428 4926
imp 4927 89
imp 4924 4928
imp 4929 89
imp 4930 89
imp 4920 4931
imp 4932 89
imp 4933 89
imp 4916 4934
imp 4935 89
imp 4936 89
imp 4912 4937
imp 4938 89
imp 4939 89
imp 4911 4940
imp 4941 89
imp 4925 89
imp 4922 4943
imp 4944 89
imp 4945 89
imp 4918 4946
imp 4947 89
imp 4948 89
imp 4914 4949
imp 4950 89
imp 4942 4951
imp 3453 4952
imp 3454 4953
imp 1900 4954
= 5 935
imp 1689 4956
= 2655 1416
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 2654 4962
imp 4963 89
imp 1695 4964
imp 4965 89
imp 4957 4966
imp 4967 89
imp 2877 3556
imp 3428 3021
imp 3478 4970
imp 3428 3023
imp 3478 4972
imp 3428 3025
imp 3478 4974
imp 3428 3026
imp 3478 4976
imp 4977 89
imp 4975 4978
imp 4979 89
imp 4980 89
imp 4973 4981
imp 4982 89
imp 4983 89
imp 4971 4984
imp 4985 89
imp 4986 89
imp 3477 4987
imp 4988 89
imp 4989 89
imp 4969 4990
imp 4991 89
imp 4992 3035
imp 4968 4993
imp 3472 4994
imp 1900 4995
all 4996
= 17 1469
imp 1689 4998
= 2638 1390
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 2637 5004
imp 5005 89
imp 1695 5006
imp 5007 89
imp 4999 5008
imp 5009 89
imp 2877 3632
imp 3478 3635
imp 3561 5012
imp 3478 3638
imp 3561 5014
imp 3478 3641
imp 3561 5016
imp 3478 3644
imp 3561 5018
imp 5019 89
imp 5017 5020
imp 5021 89
imp 5022 89
imp 5015 5023
imp 5024 89
imp 5025 89
imp 5013 5026
imp 5027 89
imp 5028 89
imp 5011 5029
imp 5030 89
imp 5031 89
imp 3557 5032
imp 5033 89
imp 5034 3670
imp 3554 5035
imp 5010 5036
imp 1900 5037
all 5038
all 5039
imp 3634 3693
imp 3634 3695
imp 3634 3697
imp 3634 3699
imp 5044 89
imp 5043 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
imp 5050 89
imp 5041 5051
imp 5052 89
imp 5053 89
imp 3691 5054
imp 5055 89
imp 5056 89
imp 3630 5057
imp 5058 89
imp 5059 3670
imp 2666 5060
imp 3615 5061
imp 1900 5062
all 5063
all 5064
all 5065
spec 3750 902 3832
spec 5066 757 5067
spec 5040 112 5068
spec 4997 17 5069
spec 4955 1 5070
mp 1900 5071 3839
mp 3453 5072 2753
mp 4910 5073 2753
imp 3856 1445
* 2779 750
+ 5076 1
= 5077 3959
imp 5078 89
imp 3866 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 3861 5084
imp 5085 89
imp 5075 5086
imp 5087 89
imp 3856 2797
* 2779 902
+ 5090 1
= 5091 3950
imp 5092 89
imp 3866 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 3861 5098
imp 5099 89
imp 5089 5100
imp 5101 89
imp 3988 2631
* 3862 935
+ 5104 1
= 5105 3884
imp 5106 89
imp 3997 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 3993 5112
imp 5113 89
imp 5103 5114
imp 5115 89
imp 3988 2547
* 3862 757
+ 5118 1
= 5119 3869
imp 5120 89
imp 3997 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 3993 5126
imp 5127 89
imp 5117 5128
imp 5129 89
imp 1689 2685
= 1754 757
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 1753 5136
imp 5137 89
imp 1695 5138
imp 5139 89
imp 5131 5140
imp 5141 89
imp 5142 4942
imp 3453 5143
imp 3454 5144
imp 5130 5145
imp 5116 5146
imp 4025 5147
imp 3987 5148
imp 4095 2850
* 3918 1416
+ 5151 1
= 5152 3899
imp 5153 89
imp 4104 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 4100 5159
imp 5160 89
imp 5150 5161
imp 5162 89
imp 4095 2797
* 3918 902
+ 5165 1
= 5166 3950
imp 5167 89
imp 4104 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 4100 5173
imp 5174 89
imp 5164 5175
imp 5176 89
imp 4051 4992
imp 4968 5178
imp 3472 5179
imp 5177 5180
imp 5163 5181
imp 4132 5182
imp 4094 5183
all 5184
imp 4203 2877
* 3921 1469
+ 5187 1
= 5188 4000
imp 5189 89
imp 4212 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 4208 5195
imp 5196 89
imp 5186 5197
imp 5198 89
imp 4203 2631
* 3921 935
+ 5201 1
= 5202 3884
imp 5203 89
imp 4212 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 4208 5209
imp 5210 89
imp 5200 5211
imp 5212 89
imp 4158 5034
imp 3554 5214
imp 5010 5215
imp 5213 5216
imp 5199 5217
imp 4240 5218
imp 4202 5219
all 5220
all 5221
imp 4313 3555
* 3959 1390
+ 5224 1
= 5225 4107
imp 5226 89
imp 4322 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 4318 5232
imp 5233 89
imp 5223 5234
imp 5235 89
= 4353 3899
imp 5237 89
imp 4322 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 4318 5243
imp 5244 89
imp 4351 5245
imp 5246 89
imp 4389 3661
imp 3628 5248
imp 3615 5249
imp 5247 5250
imp 5236 5251
imp 4350 5252
imp 4312 5253
all 5254
all 5255
all 5256
imp 4460 2956
* 3869 3002
+ 5259 1
= 5260 4325
imp 5261 89
imp 4469 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 4465 5267
imp 5268 89
imp 5258 5269
imp 5270 89
= 4486 4215
imp 5272 89
imp 4469 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 4465 5278
imp 5279 89
imp 4484 5280
imp 5281 89
= 4500 4000
imp 5283 89
imp 4469 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 4465 5289
imp 5290 89
imp 4498 5291
imp 5292 89
imp 3692 4541
imp 3692 4543
imp 3692 4545
imp 3692 4547
imp 5297 89
imp 5296 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 89
imp 5294 5304
imp 5305 89
imp 5306 89
imp 4539 5307
imp 5308 89
imp 5309 89
imp 3690 5310
imp 5311 89
imp 4389 5312
imp 4537 5313
imp 3689 5314
imp 5293 5315
imp 5282 5316
imp 5271 5317
imp 4459 5318
all 5319
all 5320
all 5321
all 5322
= 4622 4472
imp 5324 89
imp 4620 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 4616 5330
imp 5331 89
imp 4612 5332
imp 5333 89
= 4637 4325
imp 5335 89
imp 4620 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 4616 5341
imp 5342 89
imp 4635 5343
imp 5344 89
= 4651 4107
imp 5346 89
imp 4620 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 4616 5352
imp 5353 89
imp 4649 5354
imp 5355 89
imp 5356 4699
imp 5345 5357
imp 5334 5358
imp 4610 5359
all 5360
all 5361
all 5362
all 5363
all 5364
= 4747 4623
imp 5366 89
imp 2764 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 2760 5372
imp 5373 89
imp 4745 5374
imp 5375 89
= 4761 4472
imp 5377 89
imp 2764 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 2760 5383
imp 5384 89
imp 3049 5385
imp 5386 89
= 4775 4215
imp 5388 89
imp 2764 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 2760 5394
imp 5395 89
imp 4773 5396
imp 5397 89
imp 5398 4699
imp 5387 5399
imp 5376 5400
imp 4744 5401
all 5402
all 5403
all 5404
all 5405
all 5406
all 5407
imp 4820 4789
all 5409
all 5410
all 5411
all 5412
all 5413
all 5414
all 5415
spec 5416 2779 2753
spec 5408 1639 5417
spec 5365 902 5418
spec 5323 757 5419
spec 5257 359 5420
spec 5222 112 5421
spec 5185 17 5422
spec 5149 1 5423
mp 3949 5424 2753
mp 3895 5425 2753
mp 5102 5426 2753
mp 5088 5427 2753
mp 3453 5428 2753
mp 4910 5429 2753
mp 2915 5430 2753
mp 4909 5074 5431
mp 2986 4882 5432
= 1648 3631
imp 2547 5434
= 1648 452
imp 2797 5436
imp 2547 89
imp 4886 2958
imp 5438 5439
imp 4886 2961
imp 5438 5441
imp 4886 2963
imp 5438 5443
imp 4886 2964
imp 5438 5445
imp 5446 89
imp 5444 5447
imp 5448 89
imp 5449 89
imp 5442 5450
imp 5451 89
imp 5452 89
imp 5440 5453
imp 5454 89
imp 5455 89
imp 5437 5456
imp 5457 89
imp 5458 89
imp 5435 5459
imp 5460 89
imp 268 4913
imp 3429 5462
imp 4886 5463
imp 268 4917
imp 3429 5465
imp 4886 5466
imp 2570 4921
imp 3429 5468
imp 4886 5469
imp 2570 4917
imp 3429 5471
imp 4886 5472
imp 5473 89
imp 5470 5474
imp 5475 89
imp 5476 89
imp 5467 5477
imp 5478 89
imp 5479 89
imp 5464 5480
imp 5481 89
imp 5482 89
imp 4883 5483
imp 5484 89
imp 5485 89
imp 4885 5486
imp 5487 89
imp 5471 89
imp 5468 5489
imp 5490 89
imp 5491 89
imp 5465 5492
imp 5493 89
imp 5494 89
imp 5462 5495
imp 5496 89
imp 5488 5497
imp 3453 5498
imp 4910 5499
imp 1900 5500
imp 2631 3556
imp 1328 297
imp 3428 5503
imp 3429 5504
imp 1328 3022
imp 3428 5506
imp 3429 5507
imp 2551 3024
imp 3428 5509
imp 3429 5510
imp 2551 3022
imp 3428 5512
imp 3429 5513
imp 5514 89
imp 5511 5515
imp 5516 89
imp 5517 89
imp 5508 5518
imp 5519 89
imp 5520 89
imp 5505 5521
imp 5522 89
imp 5523 89
imp 4911 5524
imp 5525 89
imp 5526 89
imp 5502 5527
imp 5528 89
imp 5512 89
imp 5509 5530
imp 5531 89
imp 5532 89
imp 5506 5533
imp 5534 89
imp 5535 89
imp 5503 5536
imp 5537 89
imp 5529 5538
imp 4968 5539
imp 3453 5540
imp 1900 5541
all 5542
= 17 935
imp 1689 5544
= 2638 1416
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 2637 5550
imp 5551 89
imp 1695 5552
imp 5553 89
imp 5545 5554
imp 5555 89
imp 2850 3556
imp 3428 5012
imp 3428 5014
imp 3428 5016
imp 3428 5018
imp 5561 89
imp 5560 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 89
imp 5558 5568
imp 5569 89
imp 5570 89
imp 5011 5571
imp 5572 89
imp 5573 89
imp 5557 5574
imp 5575 89
imp 5576 3670
imp 3554 5577
imp 5556 5578
imp 1900 5579
all 5580
all 5581
= 17 1416
imp 1689 5583
= 2638 1469
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 2637 5589
imp 5590 89
imp 1695 5591
imp 5592 89
imp 5584 5593
imp 5594 89
imp 3478 3693
imp 3478 3695
imp 3478 3697
imp 3478 3699
imp 5599 89
imp 5598 5600
imp 5601 89
imp 5602 89
imp 5597 5603
imp 5604 89
imp 5605 89
imp 5596 5606
imp 5607 89
imp 5608 89
imp 3691 5609
imp 5610 89
imp 5611 89
imp 4969 5612
imp 5613 89
imp 5614 3670
imp 2666 5615
imp 5595 5616
imp 1900 5617
all 5618
all 5619
all 5620
spec 3750 750 3832
spec 5621 757 5622
spec 5582 5 5623
spec 5543 17 5624
spec 5501 1648 5625
mp 1900 5626 3839
mp 3855 5627 2753
mp 4910 5628 2753
= 1648 3002
imp 1689 5630
s 3002
+ 5632 1
= 5633 450
imp 5634 89
all 5635
imp 5636 89
+ 1700 3002
= 5638 1639
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5637 5643
imp 5644 89
imp 1695 5645
imp 5646 89
imp 5631 5647
imp 5648 89
imp 3856 3003
* 2779 1639
+ 5651 1
= 5652 3921
imp 5653 89
imp 3866 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 3861 5659
imp 5660 89
imp 5650 5661
imp 5662 89
imp 3988 3856
* 3862 2779
+ 5665 1
= 5666 3959
imp 5667 89
imp 3997 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 3993 5673
imp 5674 89
imp 5664 5675
imp 5676 89
= 1 1639
imp 1689 5678
= 1754 2779
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 1753 5684
imp 5685 89
imp 1695 5686
imp 5687 89
imp 5679 5688
imp 5689 89
imp 5690 5488
imp 3453 5691
imp 4910 5692
imp 5677 5693
imp 5116 5694
imp 4039 5695
imp 3987 5696
imp 4095 3988
* 3918 3862
+ 5699 1
= 5700 3869
imp 5701 89
imp 4104 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 4100 5707
imp 5708 89
imp 5698 5709
imp 5710 89
= 1 2779
imp 1689 5712
= 1754 3862
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 1753 5718
imp 5719 89
imp 1695 5720
imp 5721 89
imp 5713 5722
imp 5723 89
imp 5724 5529
imp 4968 5725
imp 3453 5726
imp 5711 5727
imp 5163 5728
imp 4146 5729
imp 4094 5730
all 5731
imp 4203 4095
* 3921 3918
+ 5734 1
= 5735 3950
imp 5736 89
imp 4212 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 4208 5742
imp 5743 89
imp 5733 5744
imp 5745 89
= 1 3862
imp 1689 5747
= 1754 3918
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 1753 5753
imp 5754 89
imp 1695 5755
imp 5756 89
imp 5748 5757
imp 5758 89
imp 5759 5576
imp 3554 5760
imp 5556 5761
imp 5746 5762
imp 5199 5763
imp 4254 5764
imp 4202 5765
all 5766
all 5767
imp 4313 2877
* 3959 1469
+ 5770 1
= 5771 4000
imp 5772 89
imp 4322 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 4318 5778
imp 5779 89
imp 5769 5780
imp 5781 89
= 4353 3884
imp 5783 89
imp 4322 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 4318 5789
imp 5790 89
imp 4351 5791
imp 5792 89
imp 3478 3636
imp 3478 3639
imp 3478 3642
imp 3478 3645
imp 5797 89
imp 5796 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 5794 5804
imp 5805 89
imp 5806 89
imp 3633 5807
imp 5808 89
imp 5809 89
imp 4969 5810
imp 5811 89
imp 4389 5812
imp 3628 5813
imp 5595 5814
imp 5793 5815
imp 5236 5816
imp 5782 5817
imp 4312 5818
all 5819
all 5820
all 5821
imp 4460 3555
* 3869 1390
+ 5824 1
= 5825 4107
imp 5826 89
imp 4469 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 4465 5832
imp 5833 89
imp 5823 5834
imp 5835 89
= 4500 3899
imp 5837 89
imp 4469 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 4465 5843
imp 5844 89
imp 4498 5845
imp 5846 89
imp 3561 4541
imp 3561 4543
imp 3561 4545
imp 3561 4547
imp 5851 89
imp 5850 5852
imp 5853 89
imp 5854 89
imp 5849 5855
imp 5856 89
imp 5857 89
imp 5848 5858
imp 5859 89
imp 5860 89
imp 4539 5861
imp 5862 89
imp 5863 89
imp 3557 5864
imp 5865 89
imp 4389 5866
imp 4537 5867
imp 5010 5868
imp 5847 5869
imp 5282 5870
imp 5836 5871
imp 4459 5872
all 5873
all 5874
all 5875
all 5876
= 4622 4215
imp 5878 89
imp 4620 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 4616 5884
imp 5885 89
imp 4612 5886
imp 5887 89
= 4651 4000
imp 5889 89
imp 4620 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 4616 5895
imp 5896 89
imp 4649 5897
imp 5898 89
imp 5899 4699
imp 5345 5900
imp 5888 5901
imp 4610 5902
all 5903
all 5904
all 5905
all 5906
all 5907
= 4747 4325
imp 5909 89
imp 2764 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 2760 5915
imp 5916 89
imp 4745 5917
imp 5918 89
= 4775 4107
imp 5920 89
imp 2764 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 2760 5926
imp 5927 89
imp 4773 5928
imp 5929 89
imp 5930 4699
imp 5387 5931
imp 5919 5932
imp 4744 5933
all 5934
all 5935
all 5936
all 5937
all 5938
all 5939
= 4747 4472
imp 5941 89
imp 2764 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 2760 5947
imp 5948 89
imp 4745 5949
imp 5950 89
imp 4772 5399
imp 5951 5952
imp 4820 5953
all 5954
all 5955
all 5956
all 5957
all 5958
all 5959
all 5960
spec 5961 2779 2753
spec 5940 1639 5962
spec 5908 750 5963
spec 5877 757 5964
spec 5822 3002 5965
spec 5768 5 5966
spec 5732 17 5967
spec 5697 1648 5968
mp 3949 5969 2753
mp 3880 5970 2753
mp 5102 5971 2753
mp 5663 5972 2753
mp 3855 5973 2753
mp 4910 5974 2753
mp 5649 5975 2753
mp 5461 5629 5976
mp 2973 5433 5977
= 1416 55
imp 2850 5979
= 1416 3425
imp 1445 5981
imp 4677 2940
imp 3428 5983
imp 4677 2943
imp 3428 5985
imp 4677 2945
imp 3428 5987
imp 4677 2946
imp 3428 5989
imp 5990 89
imp 5988 5991
imp 5992 89
imp 5993 89
imp 5986 5994
imp 5995 89
imp 5996 89
imp 5984 5997
imp 5998 89
imp 5999 89
imp 5982 6000
imp 6001 89
imp 6002 89
imp 5980 6003
imp 6004 89
imp 2547 3476
imp 5438 3021
imp 3478 6007
imp 5438 3023
imp 3478 6009
imp 5438 3025
imp 3478 6011
imp 5438 3026
imp 3478 6013
imp 6014 89
imp 6012 6015
imp 6016 89
imp 6017 89
imp 6010 6018
imp 6019 89
imp 6020 89
imp 6008 6021
imp 6022 89
imp 6023 89
imp 6006 6024
imp 6025 89
imp 6026 89
imp 4969 6027
imp 6028 89
imp 6029 3035
imp 3855 6030
imp 3472 6031
imp 1900 6032
= 5 757
imp 1689 6034
= 2655 902
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 2654 6040
imp 6041 89
imp 1695 6042
imp 6043 89
imp 6035 6044
imp 6045 89
imp 2797 3559
imp 4886 3562
imp 3561 6048
imp 4886 3565
imp 3561 6050
imp 4886 3568
imp 3561 6052
imp 4886 3571
imp 3561 6054
imp 6055 89
imp 6053 6056
imp 6057 89
imp 6058 89
imp 6051 6059
imp 6060 89
imp 6061 89
imp 6049 6062
imp 6063 89
imp 6064 89
imp 6047 6065
imp 6066 89
imp 6067 89
imp 3557 6068
imp 6069 89
imp 6070 3597
imp 6046 6071
imp 3541 6072
imp 1900 6073
all 6074
= 5 902
imp 1689 6076
= 2655 935
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 2654 6082
imp 6083 89
imp 1695 6084
imp 6085 89
imp 6077 6086
imp 6087 89
imp 3429 3635
imp 3634 6089
imp 3429 3638
imp 3634 6091
imp 3429 3641
imp 3634 6093
imp 3429 3644
imp 3634 6095
imp 6096 89
imp 6094 6097
imp 6098 89
imp 6099 89
imp 6092 6100
imp 6101 89
imp 6102 89
imp 6090 6103
imp 6104 89
imp 6105 89
imp 4883 6106
imp 6107 89
imp 6108 89
imp 3630 6109
imp 6110 89
imp 6111 3670
imp 6088 6112
imp 3615 6113
imp 1900 6114
all 6115
all 6116
spec 3722 359 3833
spec 6117 127 6118
spec 6075 1 6119
spec 6033 1416 6120
mp 1900 6121 3839
mp 3454 6122 2753
mp 2915 6123 2753
= 1416 1469
imp 1689 6125
s 1469
+ 6127 1
= 6128 450
imp 6129 89
all 6130
imp 6131 89
+ 1700 1469
= 6133 1390
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 1695 6140
imp 6141 89
imp 6126 6142
imp 6143 89
imp 3856 3555
* 2779 1390
+ 6146 1
= 6147 3918
imp 6148 89
imp 3866 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 3861 6154
imp 6155 89
imp 6145 6156
imp 6157 89
imp 3988 3629
* 3862 1648
+ 6160 1
= 6161 3921
imp 6162 89
imp 3997 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 3993 6168
imp 6169 89
imp 6159 6170
imp 6171 89
= 1 1390
imp 1689 6173
= 1754 1648
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 1753 6179
imp 6180 89
imp 1695 6181
imp 6182 89
imp 6174 6183
imp 6184 89
imp 6185 6029
imp 3855 6186
imp 3472 6187
imp 6172 6188
imp 5130 6189
imp 4011 6190
imp 3987 6191
imp 4095 2956
* 3918 3002
+ 6194 1
= 6195 3959
imp 6196 89
imp 4104 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 4100 6202
imp 6203 89
imp 6193 6204
imp 6205 89
= 1 1648
imp 1689 6207
= 1754 3002
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 1753 6213
imp 6214 89
imp 1695 6215
imp 6216 89
imp 6208 6217
imp 6218 89
imp 6219 6070
imp 6046 6220
imp 3541 6221
imp 6206 6222
imp 5177 6223
imp 4118 6224
imp 4094 6225
all 6226
imp 4203 3003
* 3921 1639
+ 6229 1
= 6230 3869
imp 6231 89
imp 4212 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 4208 6237
imp 6238 89
imp 6228 6239
imp 6240 89
= 1 3002
imp 1689 6242
= 1754 1639
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 1753 6248
imp 6249 89
imp 1695 6250
imp 6251 89
imp 6243 6252
imp 6253 89
imp 6254 6111
imp 6088 6255
imp 3615 6256
imp 6241 6257
imp 5213 6258
imp 4226 6259
imp 4202 6260
all 6261
all 6262
imp 4313 2850
* 3959 1416
+ 6265 1
= 6266 3899
imp 6267 89
imp 4322 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 4318 6273
imp 6274 89
imp 6264 6275
imp 6276 89
= 4353 3950
imp 6278 89
imp 4322 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 4318 6284
imp 6285 89
imp 4351 6286
imp 6287 89
imp 2850 3632
imp 3428 3635
imp 3692 6290
imp 3428 3638
imp 3692 6292
imp 3428 3641
imp 3692 6294
imp 3428 3644
imp 3692 6296
imp 6297 89
imp 6295 6298
imp 6299 89
imp 6300 89
imp 6293 6301
imp 6302 89
imp 6303 89
imp 6291 6304
imp 6305 89
imp 6306 89
imp 6289 6307
imp 6308 89
imp 6309 89
imp 3690 6310
imp 6311 89
imp 4389 6312
imp 4968 6313
imp 3689 6314
imp 6288 6315
imp 6277 6316
imp 4336 6317
imp 4312 6318
all 6319
all 6320
all 6321
= 4486 4000
imp 6323 89
imp 4469 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 4465 6329
imp 6330 89
imp 4484 6331
imp 6332 89
= 4500 3884
imp 6334 89
imp 4469 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 4465 6340
imp 6341 89
imp 4498 6342
imp 6343 89
imp 6344 4566
imp 6333 6345
imp 4483 6346
imp 4459 6347
all 6348
all 6349
all 6350
all 6351
= 4637 4107
imp 6353 89
imp 4620 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 4616 6359
imp 6360 89
imp 4635 6361
imp 6362 89
= 4651 3899
imp 6364 89
imp 4620 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 4616 6370
imp 6371 89
imp 4649 6372
imp 6373 89
imp 6374 4699
imp 6363 6375
imp 4634 6376
imp 4610 6377
all 6378
all 6379
all 6380
all 6381
all 6382
= 4761 4215
imp 6384 89
imp 2764 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 2760 6390
imp 6391 89
imp 3049 6392
imp 6393 89
= 4775 4000
imp 6395 89
imp 2764 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 2760 6401
imp 6402 89
imp 4773 6403
imp 6404 89
imp 6405 4699
imp 6394 6406
imp 4759 6407
imp 4744 6408
all 6409
all 6410
all 6411
all 6412
all 6413
all 6414
= 4761 4325
imp 6416 89
imp 2764 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 2760 6422
imp 6423 89
imp 3049 6424
imp 6425 89
imp 6426 5931
imp 4832 6427
imp 4820 6428
all 6429
all 6430
all 6431
all 6432
all 6433
all 6434
all 6435
spec 6436 2779 2753
spec 6415 1639 6437
spec 6383 935 6438
spec 6352 359 6439
spec 6322 1469 6440
spec 6263 127 6441
spec 6227 1 6442
spec 6192 1416 6443
mp 3949 6444 2753
mp 3910 6445 2753
mp 5088 6446 2753
imp 191 3629
* 5 1648
+ 6449 1
= 6450 3921
imp 6451 89
imp 336 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 223 6457
imp 6458 89
imp 6448 6459
imp 6460 89
s 1639
+ 6462 1
= 6463 3924
imp 6464 89
all 6465
imp 6466 89
+ 3929 1639
= 17 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 89
imp 3917 6476
imp 6477 89
imp 6478 89
imp 466 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
s 2779
+ 6488 1
= 6489 3962
imp 6490 89
all 6491
imp 6492 89
+ 3967 2779
= 17 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
imp 6501 89
imp 3957 6502
imp 6503 89
imp 6504 89
imp 466 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
= 380 3962
imp 6514 89
all 6515
imp 6516 89
+ 3967 112
= 17 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6517 6523
imp 6524 89
imp 6525 89
imp 3957 6526
imp 6527 89
imp 6528 89
imp 466 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
= 1648 1
imp 6537 6538
imp 6513 6539
= 358 4069
imp 6541 89
all 6542
imp 6543 89
+ 4074 127
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 4065 6553
imp 6554 89
imp 6555 89
imp 466 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
= 380 4069
imp 6565 89
all 6566
imp 6567 89
+ 4074 112
= 17 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6576 89
imp 4065 6577
imp 6578 89
imp 6579 89
imp 466 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 104
imp 6564 6589
all 6590
imp 1162 1410
all 6592
all 6593
imp 6594 1233
imp 6595 89
imp 6596 89
imp 466 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6594 1197
imp 6606 89
imp 6607 89
imp 466 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 104
imp 6605 6617
all 6618
all 6619
spec 1249 450 2753
spec 6620 2779 6621
spec 6591 1390 6622
spec 6540 1639 6623
mp 6487 6624 2753
mp 3949 6625 2753
subst 6461 1390 1639 6626 2753
mp 6158 6447 6627
mp 3454 6628 2753
mp 2915 6629 2753
mp 6144 6630 2753
mp 6005 6124 6631
mp 2955 5978 6632
mp 2938 2753 6633
intro 6634
gen 6635
mp 2917 2933 6636
intro 6637
dne 6638
mp 2937 2753 6639
intro 6640
gen 6641
mp 2917 2933 6642
intro 6643
dne 6644
mp 2936 2753 6645
intro 6646
gen 6647
mp 2917 2933 6648
intro 6649
dne 6650
mp 2935 2753 6651
intro 6652
gen 6653
mp 2917 2933 6654
intro 6655
dne 6656
mp 2934 2753 6657
intro 6658
gen 6659
mp 2917 2933 6660
intro 6661
dne 6662
mp 2903 2753 6663
intro 6664
gen 6665
mp 2901 2902 6666
intro 6667
dne 6668
mp 2876 2753 6669
intro 6670
gen 6671
mp 2874 2875 6672
intro 6673
dne 6674
mp 2849 2753 6675
intro 6676
gen 6677
mp 2847 2848 6678
intro 6679
dne 6680
mp 2823 2753 6681
intro 6682
gen 6683
mp 2821 2822 6684
intro 6685
dne 6686
mp 2796 2753 6687
intro 6688
gen 6689
mp 2778 2795 6690
intro 6691
dne 6692
intro 6693
intro 6694
intro 6695
intro 6696
intro 6697
intro 6698
gen 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
gen 6705
mp 1850 2755 6706
intro 6707
intro 6708
intro 6709
intro 6710
gen 6711
gen 6712
gen 6713
gen 6714
gen 6715
gen 6716
gen 6717
intro 6718
mp 2706 2753 2753
intro 6720
intro 6721
mp 2708 2753 6722
intro 6723
dne 6724
mp 2703 2753 2753
intro 6726
intro 6727
mp 2705 6725 6728
intro 6729
dne 6730
mp 2679 2753 2753
intro 6732
intro 6733
mp 2702 6731 6734
intro 6735
dne 6736
mp 2673 6737 2753
mp 2674 6738 2753
mp 268 6739 2753
mp 269 6740 2753
mp 2675 2753 6741
intro 6742
* 757 1
= 6744 935
refl 17
law 6746
subst 311 17 0 2753 6747
* 757 0
= 6749 1
refl 902
law 6751
subst 4255 902 0 2753 6752
mul0 750
law 6754
subst 6750 0 902 6753 6755
subst 6745 0 17 6748 6756
mp 2672 2753 2753
intro 6758
intro 6759
mp 2705 6725 6760
intro 6761
dne 6762
mp 1328 6763 2753
subst 104 2670 902 6757 6764
mp 2675 2753 6765
intro 6766
mp 2674 6743 6767
intro 6768
dne 6769
mp 2675 2753 6770
intro 6771
* 902 1
= 6773 935
refl 5
law 6775
subst 331 5 0 2753 6776
* 902 0
= 6778 1
mul0 757
law 6780
subst 6779 0 902 6753 6781
subst 6774 0 5 6777 6782
mp 2669 2753 2753
intro 6784
intro 6785
mp 2708 2753 6786
intro 6787
dne 6788
mp 1446 6789 2753
subst 104 2667 902 6783 6790
mp 2675 2753 6791
intro 6792
mp 2673 6772 6793
intro 6794
dne 6795
intro 6796
intro 6797
mp 2677 2753 6798
mp 2700 2753 2753
intro 6800
intro 6801
mp 2702 6731 6802
intro 6803
dne 6804
mp 2684 2753 2753
intro 6806
intro 6807
mp 2699 6805 6808
intro 6809
dne 6810
mp 2673 6811 2753
mp 2674 6812 2753
mp 268 6813 2753
mp 2587 6814 2753
mp 2680 2753 6815
intro 6816
= 0 51
= 219 51
imp 6819 89
all 6820
imp 6821 89
imp 2531 89
imp 223 6823
spec 189 0 2753
spec 6824 51 6825
spec 229 0 2753
mp 6822 6826 6827
imp 1689 269
= 2655 0
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 2654 6834
imp 6835 89
imp 1695 6836
imp 6837 89
imp 6829 6838
imp 6839 89
imp 1689 191
= 1754 0
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 1753 6846
imp 6847 89
imp 1695 6848
imp 6849 89
imp 6841 6850
imp 6851 89
imp 6852 191
spec 2495 450 2753
spec 6853 5 6854
imp 1689 402
= 2638 5
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 2637 6861
imp 6862 89
imp 1695 6863
imp 6864 89
imp 6856 6865
imp 6866 89
subst 6867 112 0 2753 2753
mp 6840 6855 6868
subst 331 5 0 6869 6776
subst 2531 5 51 2753 6870
mp 6818 6828 6871
intro 6872
dne 6873
mp 2680 2753 6874
intro 6875
mp 2674 6817 6876
intro 6877
dne 6878
mp 2680 2753 6879
intro 6880
= 6773 902
subst 331 5 51 2753 6776
spec 53 757 2753
subst 6882 51 5 6883 6884
subst 104 2667 757 6885 6790
mp 2680 2753 6886
intro 6887
mp 2673 6881 6888
intro 6889
dne 6890
intro 6891
intro 6892
mp 2682 2753 6893
mp 2697 2753 2753
intro 6895
intro 6896
mp 2699 6805 6897
intro 6898
dne 6899
mp 2689 2753 2753
intro 6901
intro 6902
mp 2696 6900 6903
intro 6904
dne 6905
mp 2673 6906 2753
mp 2674 6907 2753
mp 2570 6908 2753
mp 269 6909 2753
mp 2685 2753 6910
intro 6911
= 6744 757
subst 311 17 51 2753 6747
spec 53 750 2753
subst 6913 51 17 6914 6915
subst 104 2670 750 6916 6764
mp 2685 2753 6917
intro 6918
mp 2674 6912 6919
intro 6920
dne 6921
mp 2685 2753 6922
intro 6923
imp 1689 268
= 2638 0
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 2637 6930
imp 6931 89
imp 1695 6932
imp 6933 89
imp 6925 6934
imp 6935 89
spec 6853 17 6854
imp 1689 1766
= 1701 5
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 1699 6943
imp 6944 89
imp 1695 6945
imp 6946 89
imp 6938 6947
imp 6948 89
subst 6949 127 0 2753 2753
mp 6936 6937 6950
subst 311 17 0 6951 6747
subst 2531 17 51 2753 6952
mp 6818 6828 6953
intro 6954
dne 6955
mp 2685 2753 6956
intro 6957
mp 2673 6924 6958
intro 6959
dne 6960
intro 6961
intro 6962
mp 2687 2753 6963
mp 2694 2753 2753
intro 6965
intro 6966
mp 2696 6900 6967
intro 6968
dne 6969
mp 2673 6970 2753
mp 2674 6971 2753
mp 2570 6972 2753
mp 2587 6973 2753
mp 2690 2753 6974
intro 6975
mp 2690 2753 6874
intro 6977
mp 2674 6976 6978
intro 6979
dne 6980
mp 2690 2753 6981
intro 6982
mp 2690 2753 6956
intro 6984
mp 2673 6983 6985
intro 6986
dne 6987
intro 6988
intro 6989
mp 2692 6964 6990
intro 6991
mp 2712 6894 6992
intro 6993
mp 2715 6799 6994
intro 6995
intro 6996
intro 6997
intro 6998
intro 6999
gen 7000
gen 7001
gen 7002
gen 7003
gen 7004
gen 7005
gen 7006
gen 7007
gen 7008
mp 2731 6719 7009
intro 7010
mp 2613 2753 2753
intro 7012
intro 7013
mp 2615 2753 7014
intro 7015
dne 7016
mp 2610 2753 2753
intro 7018
intro 7019
mp 2612 7017 7020
intro 7021
dne 7022
mp 2607 2753 2753
intro 7024
intro 7025
mp 2609 7023 7026
intro 7027
dne 7028
mp 2554 7029 2753
mp 2570 7030 2753
refl 1
law 7032
subst 1748 1 51 7031 7033
mp 2598 2753 2753
intro 7035
intro 7036
mp 2600 2753 7037
intro 7038
dne 7039
mp 2595 2753 2753
intro 7041
intro 7042
mp 2597 7040 7043
intro 7044
dne 7045
mp 2592 2753 2753
intro 7047
intro 7048
mp 2594 7046 7049
intro 7050
dne 7051
mp 2551 7052 2753
mp 2569 7053 2753
subst 402 51 1 7034 7054
intro 7055
mp 2581 2753 2753
intro 7057
intro 7058
mp 2583 2753 7059
intro 7060
dne 7061
mp 2578 2753 2753
intro 7063
intro 7064
mp 2580 7062 7065
intro 7066
dne 7067
mp 2575 2753 2753
intro 7069
intro 7070
mp 2577 7068 7071
intro 7072
dne 7073
mp 2550 7074 2753
mp 2569 7075 2753
mp 2570 7056 7076
intro 7077
mp 2563 2753 2753
intro 7079
intro 7080
mp 2565 2753 7081
intro 7082
dne 7083
mp 2560 2753 2753
intro 7085
intro 7086
mp 2562 7084 7087
intro 7088
dne 7089
mp 2557 2753 2753
intro 7091
intro 7092
mp 2559 7090 7093
intro 7094
dne 7095
mp 2554 7096 2753
mp 2550 7097 2753
mp 2551 7078 7098
intro 7099
= 8 750
imp 7101 89
all 7102
imp 7103 89
= 359 1
imp 7104 7105
imp 3317 7106
spec 214 127 2753
spec 7107 51 7108
mp 2248 7109 2753
= 0 127
imp 7111 89
= 2 359
imp 7113 89
all 7114
imp 7115 89
imp 6823 223
imp 97 7117
spec 210 0 2753
spec 7118 127 7119
spec 97 127 2753
mp 7116 7120 7121
subst 191 0 127 2753 3839
mp 1446 2753 7123
intro 7124
mp 7112 7122 7125
mp 2230 7110 7126
mp 2569 7100 7127
mp 104 2753 7128
intro 7129
mp 2591 2753 2753
intro 7131
intro 7132
mp 2594 7046 7133
intro 7134
dne 7135
mp 2551 7136 2753
mp 1446 7137 2753
subst 402 51 1 7034 7138
intro 7139
mp 2574 2753 2753
intro 7141
intro 7142
mp 2577 7068 7143
intro 7144
dne 7145
mp 2550 7146 2753
mp 1446 7147 2753
mp 2570 7140 7148
intro 7149
mp 2551 7150 7098
mp 104 2753 7151
intro 7152
mp 2673 7130 7153
intro 7154
dne 7155
intro 7156
= 2537 5
imp 7158 89
all 7159
imp 7160 89
= 8 757
imp 7162 89
all 7163
imp 7164 89
= 750 1
imp 7165 7166
imp 7161 7167
spec 214 359 2753
spec 7168 51 7169
mp 2546 7170 2753
= 0 359
imp 7172 89
= 2 750
imp 7174 89
all 7175
imp 7176 89
spec 7118 359 7119
spec 97 359 2753
mp 7177 7178 7179
subst 191 0 359 2753 3839
mp 1445 2753 7181
intro 7182
mp 7173 7180 7183
mp 1451 7171 7184
mp 2550 7157 7185
mp 104 2753 7186
intro 7187
mp 2572 2753 2753
intro 7189
intro 7190
mp 2580 7062 7191
intro 7192
dne 7193
mp 1445 7194 2753
mp 2569 7195 2753
mp 2570 7056 7196
intro 7197
mp 2556 2753 2753
intro 7199
intro 7200
mp 2559 7090 7201
intro 7202
dne 7203
mp 2554 7204 2753
mp 1445 7205 2753
mp 2551 7198 7206
intro 7207
mp 2569 7208 7127
mp 104 2753 7209
intro 7210
mp 2606 2753 2753
intro 7212
intro 7213
mp 2609 7023 7214
intro 7215
dne 7216
mp 2554 7217 2753
mp 268 7218 2753
subst 1748 1 51 7219 7033
subst 402 51 1 7220 7138
intro 7221
mp 2568 2753 2753
intro 7223
intro 7224
mp 2583 2753 7225
intro 7226
dne 7227
mp 1445 7228 2753
mp 1446 7229 2753
mp 268 7222 7230
intro 7231
mp 2551 7232 7206
mp 104 2753 7233
intro 7234
mp 2673 7211 7235
intro 7236
dne 7237
mp 104 2753 7238
intro 7239
mp 4677 7188 7240
intro 7241
dne 7242
intro 7243
= 3044 5
imp 7245 89
all 7246
imp 7247 89
= 8 902
imp 7249 89
all 7250
imp 7251 89
= 757 1
imp 7252 7253
imp 7248 7254
spec 214 750 2753
spec 7255 51 7256
mp 2541 7257 2753
= 0 750
imp 7259 89
= 2 757
imp 7261 89
all 7262
imp 7263 89
spec 7118 750 7119
spec 97 750 2753
mp 7264 7265 7266
subst 191 0 750 2753 3839
mp 2547 2753 7268
intro 7269
mp 7260 7267 7270
mp 2760 7258 7271
mp 2554 7244 7272
mp 104 2753 7273
intro 7274
mp 2604 2753 2753
intro 7276
intro 7277
mp 2612 7017 7278
intro 7279
dne 7280
mp 2547 7281 2753
mp 2570 7282 2753
subst 1748 1 51 7283 7033
subst 402 51 1 7284 7054
intro 7285
mp 2570 7286 7076
intro 7287
mp 2553 2753 2753
intro 7289
intro 7290
mp 2562 7084 7291
intro 7292
dne 7293
mp 2547 7294 2753
mp 2550 7295 2753
mp 2551 7288 7296
intro 7297
mp 2569 7298 7127
mp 104 2753 7299
intro 7300
subst 402 51 1 7284 7138
intro 7302
mp 2570 7303 7148
intro 7304
mp 2551 7305 7296
mp 104 2753 7306
intro 7307
mp 2673 7301 7308
intro 7309
dne 7310
intro 7311
mp 2550 7312 7185
mp 104 2753 7313
intro 7314
mp 2589 2753 2753
intro 7316
intro 7317
mp 2597 7040 7318
intro 7319
dne 7320
mp 1328 7321 2753
mp 2569 7322 2753
subst 402 51 1 7284 7323
intro 7324
mp 2570 7325 7196
intro 7326
mp 2549 2753 2753
intro 7328
intro 7329
mp 2565 2753 7330
intro 7331
dne 7332
mp 2547 7333 2753
mp 1445 7334 2753
mp 1328 7327 7335
intro 7336
mp 2569 7337 7127
mp 104 2753 7338
intro 7339
mp 2602 2753 2753
intro 7341
intro 7342
mp 2615 2753 7343
intro 7344
dne 7345
mp 2547 7346 2753
mp 268 7347 2753
subst 1748 1 0 7348 7033
mp 2586 2753 2753
intro 7350
intro 7351
mp 2600 2753 7352
intro 7353
dne 7354
mp 1328 7355 2753
mp 1446 7356 2753
subst 402 0 1 7349 7357
intro 7358
mp 268 7359 7230
intro 7360
mp 1328 7361 7335
mp 104 2753 7362
intro 7363
mp 2673 7340 7364
intro 7365
dne 7366
mp 104 2753 7367
intro 7368
mp 4677 7315 7369
intro 7370
dne 7371
mp 104 2753 7372
intro 7373
mp 5438 7275 7374
intro 7375
dne 7376
intro 7377
intro 7378
intro 7379
intro 7380
intro 7381
intro 7382
intro 7383
gen 7384
gen 7385
gen 7386
gen 7387
gen 7388
gen 7389
gen 7390
mp 2630 7011 7391
intro 7392
imp 336 2535
all 7394
all 7395
= 7 6
imp 7397 89
all 7398
imp 7399 89
= 7 168
imp 7401 89
all 7402
imp 7403 89
imp 7404 2535
spec 7395 193 2753
spec 7405 1 7406
spec 92 193 2753
mp 7400 7407 7408
gen 7409
intro 7410
all 7405
imp 7395 7412
all 7413
= 7 0
imp 7415 89
all 7416
imp 7417 89
imp 7418 2535
all 7419
ind 7395
spec 181 1 2753
imp 97 186
imp 470 7423
= 380 5
imp 7425 89
all 7426
imp 7427 89
imp 108 7428
imp 2321 7429
all 7430
spec 125 193 2753
spec 7431 0 7432
spec 7424 1 7433
mp 7418 7434 2753
spec 97 1 2753
mp 97 7435 7436
mp 180 7422 7437
intro 7438
dne 7439
intro 7440
gen 7441
mp 7420 7421 7442
+ 1868 1
= 7444 112
imp 7445 89
imp 1753 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 1695 7451
imp 7452 89
imp 6841 7453
imp 7454 89
imp 7455 89
all 7456
= 254 127
imp 7458 89
imp 253 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 301 7464
imp 7465 89
imp 297 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
spec 309 5 2753
spec 7471 450 7472
= 112 17
= 1 127
imp 1689 7475
= 1754 359
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 1753 7481
imp 7482 89
imp 1695 7483
imp 7484 89
imp 7476 7485
imp 7486 89
imp 7487 89
all 7488
imp 269 2690
= 337 750
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 336 7495
imp 7496 89
imp 301 7497
imp 7498 89
imp 7490 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
spec 352 112 2753
spec 7504 450 7505
= 127 112
= 359 127
* 450 112
+ 7509 5
* 450 127
+ 7511 17
= 7512 1
* 450 17
+ 7514 1
+ 7509 1
= 7516 359
imp 7517 89
imp 1753 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 1695 7523
imp 7524 89
imp 6925 7525
imp 7526 89
imp 1689 1328
+ 7511 1
= 7529 750
imp 7530 89
imp 1753 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 1695 7536
imp 7537 89
imp 7528 7538
imp 7539 89
imp 2915 7517
imp 7540 7541
= 7515 757
imp 7543 89
imp 1753 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 1695 7549
imp 7550 89
imp 6829 7551
imp 7552 89
= 7444 750
imp 5142 7554
imp 7553 7555
all 7556
imp 268 2680
= 314 902
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 253 7563
imp 7564 89
imp 274 7565
imp 7566 89
imp 7558 7567
imp 7568 89
= 254 757
imp 7569 7570
imp 1838 7571
all 7572
all 7573
spec 425 127 2753
spec 7574 450 7575
spec 7557 17 7576
spec 7542 1 7577
mp 7527 7578 2753
mp 7487 7579 2753
= 2655 7510
= 1457 1469
imp 7582 89
imp 1455 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 1451 7588
imp 7589 89
imp 1447 7590
imp 7591 89
= 280 1416
imp 7593 89
imp 278 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 274 7599
imp 7600 89
imp 270 7601
imp 7602 89
imp 7603 1767
imp 1827 7604
imp 1712 7605
imp 7592 7606
imp 1803 7607
all 7608
all 7609
all 7610
all 7611
all 7612
all 7613
all 7614
= 1457 1390
imp 7616 89
imp 1455 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 1451 7622
imp 7623 89
imp 1447 7624
imp 7625 89
imp 7626 1841
imp 1803 7627
all 7628
all 7629
all 7630
all 7631
all 7632
all 7633
all 7634
= 127 1
imp 7635 7636
= 358 750
imp 7638 89
all 7639
imp 7640 89
imp 1455 2535
spec 7642 112 2753
all 7531
imp 7644 89
= 358 7511
imp 7646 89
all 7647
imp 7648 89
* 450 359
= 1589 7650
imp 7651 89
all 7652
imp 7653 89
+ 7650 1
= 7655 5
imp 7656 89
all 7657
imp 7658 89
= 1589 5
imp 7660 89
all 7661
imp 7662 89
imp 7659 7663
imp 7654 7664
= 1477 17
imp 7666 89
all 7667
imp 7668 89
= 1477 5
imp 7670 89
all 7671
imp 7672 89
imp 108 7673
imp 7669 7674
all 7675
spec 125 231 2753
spec 7676 7509 7677
spec 7665 359 7678
s 3425
+ 7680 1
= 7681 7511
imp 7682 89
all 7683
imp 7684 89
= 358 7680
imp 7686 89
all 7687
imp 7688 89
s 3475
= 1589 7690
imp 7691 89
all 7692
imp 7693 89
+ 7690 1
= 7695 5
imp 7696 89
all 7697
imp 7698 89
imp 7699 7663
imp 7694 7700
s 3422
spec 7676 7702 7677
spec 7701 7509 7703
= 231 7702
= 357 1
imp 7706 7663
spec 110 231 2753
spec 7707 7702 7708
+ 51 112
= 1 7680
= 7680 1
+ 112 51
+ 1 127
= 128 7714
spec 15 112 2753
spec 7715 51 7716
+ 127 51
= 1 7718
= 7718 1
+ 112 0
s 7721
+ 127 0
s 7723
= 7724 193
add0 112
law 7726
refl 7722
law 7728
subst 7725 7721 112 7727 7729
addS 112 0
law 7731
subst 7720 7722 231 7730 7732
refl 7713
law 7734
subst 7719 7713 231 7733 7735
= 7680 193
spec 56 112 2753
refl 7702
law 7739
subst 7737 3422 112 7738 7740
subst 7712 231 7713 7736 7741
subst 7712 7713 7710 7717 7742
subst 7711 7702 7710 7743 7740
subst 7706 7713 7710 7717 7736
subst 7706 7710 7702 7744 7745
mp 7705 7709 7746
mp 7689 7704 7747
= 7529 7511
imp 7749 89
all 7750
imp 7751 89
= 7695 7650
imp 7753 89
all 7754
imp 7755 89
imp 7659 7699
imp 7756 7757
s 3558
+ 7759 1
= 7760 17
imp 7761 89
all 7762
imp 7763 89
= 7760 5
imp 7765 89
all 7766
imp 7767 89
imp 108 7768
imp 7764 7769
all 7770
spec 125 7702 2753
spec 7771 7509 7772
spec 7758 7509 7773
= 128 127
imp 7775 89
all 7776
imp 7777 89
= 7695 1868
imp 7779 89
all 7780
imp 7781 89
imp 3357 7782
imp 2230 7783
imp 2417 7784
s 3631
+ 7786 1
= 7787 1868
imp 7788 89
all 7789
imp 7790 89
imp 108 7791
imp 301 7792
imp 2417 7793
all 7794
= 7787 148
imp 7796 89
all 7797
imp 7798 89
imp 108 7799
imp 301 7800
imp 1949 7801
all 7802
all 7803
spec 442 51 2753
spec 7804 450 7805
spec 7795 112 7806
spec 7785 112 7807
spec 92 450 2753
mp 2417 7808 7809
= 0 112
imp 7811 89
= 2 127
imp 7813 89
all 7814
imp 7815 89
spec 7118 112 7119
spec 97 112 2753
mp 7816 7817 7818
subst 191 0 112 2753 3839
mp 1328 2753 7820
intro 7821
mp 7812 7819 7822
mp 610 7810 7823
spec 92 112 2753
mp 7778 7824 7825
mp 7685 7774 7826
= 7509 7509
= 7511 1
imp 7829 7659
spec 110 7509 2753
spec 7830 7509 7831
refl 7509
law 7833
mp 7828 7832 7834
mp 7752 7827 7835
mp 7685 7748 7836
mp 7649 7679 7837
= 7444 757
imp 7839 89
imp 1753 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 1695 7845
imp 7846 89
imp 6841 7847
imp 7848 89
all 7840
imp 7850 89
imp 7849 7851
= 254 902
imp 7853 89
imp 253 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 301 7859
imp 7860 89
imp 297 7861
imp 7862 89
all 7854
imp 7864 89
imp 7863 7865
all 7866
spec 448 359 2753
spec 7867 450 7868
spec 7852 112 7869
mp 7540 7870 2753
mp 7645 7838 7871
mp 7641 2753 7872
intro 7873
refl 112
law 7875
subst 7475 112 0 2753 7876
subst 1455 0 112 7877 7184
mp 7641 2753 7878
intro 7879
mp 2674 7874 7880
intro 7881
dne 7882
mp 7641 7643 7883
spec 7637 17 7884
+ 51 1469
= 169 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 1410
all 7891
all 7892
+ 51 935
s 7894
* 7895 5
s 7896
= 1415 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 902
= 17 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
imp 7910 89
imp 7893 7911
imp 7912 89
imp 7913 89
imp 466 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
= 1589 7897
imp 7923 89
all 7924
imp 7925 89
+ 7902 359
= 17 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 7934 89
imp 7893 7935
imp 7936 89
imp 7937 89
imp 466 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 1768
imp 1712 7947
imp 1688 7948
imp 7922 7949
all 7950
all 7951
all 7952
all 7953
all 7954
all 7955
all 7956
imp 1864 1410
all 7958
all 7959
s 450
+ 7961 1
= 7962 1869
imp 7963 89
all 7964
imp 7965 89
+ 1874 450
= 17 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 89
imp 7960 7975
imp 7976 89
imp 7977 89
imp 466 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 1689 1446
= 7655 757
imp 7988 89
imp 1753 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 1695 7994
imp 7995 89
imp 7987 7996
imp 7997 89
imp 7554 89
imp 1753 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 1695 8004
imp 8005 89
imp 6841 8006
imp 8007 89
= 1457 3002
imp 8009 89
imp 1455 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 1451 8015
imp 8016 89
imp 1447 8017
imp 8018 89
= 280 1648
imp 8020 89
imp 278 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 274 8026
imp 8027 89
imp 270 8028
imp 8029 89
imp 8030 1767
imp 7946 8031
imp 1712 8032
imp 8019 8033
imp 7922 8034
all 8035
all 8036
all 8037
all 8038
all 8039
all 8040
all 8041
imp 8042 7635
imp 8008 8043
imp 7998 8044
imp 7986 8045
= 7515 902
imp 8047 89
imp 1753 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 1695 8053
imp 8054 89
imp 6829 8055
imp 8056 89
= 1457 1639
imp 8058 89
imp 1455 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 1451 8064
imp 8065 89
imp 1447 8066
imp 8067 89
= 280 3002
imp 8069 89
imp 278 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 274 8075
imp 8076 89
imp 270 8077
imp 8078 89
imp 8079 1767
imp 7946 8080
imp 1712 8081
imp 8068 8082
imp 7922 8083
all 8084
all 8085
all 8086
all 8087
all 8088
all 8089
all 8090
imp 8091 1850
imp 7849 8092
imp 8057 8093
imp 7986 8094
all 8095
= 1589 1869
imp 8097 89
all 8098
imp 8099 89
+ 1874 359
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
imp 7960 8109
imp 8110 89
imp 8111 89
imp 466 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
= 280 935
imp 8121 89
imp 278 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 274 8127
imp 8128 89
imp 270 8129
imp 8130 89
= 1070 902
imp 8132 89
imp 278 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 274 8138
imp 8139 89
imp 1069 8140
imp 8141 89
= 1457 2779
imp 8143 89
imp 1455 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 1451 8149
imp 8150 89
imp 1447 8151
imp 8152 89
= 280 1639
imp 8154 89
imp 278 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 274 8160
imp 8161 89
imp 270 8162
imp 8163 89
imp 8164 1767
imp 7946 8165
imp 1712 8166
imp 8153 8167
imp 7922 8168
all 8169
all 8170
all 8171
all 8172
all 8173
all 8174
all 8175
imp 8176 1850
imp 8142 8177
imp 8131 8178
imp 8120 8179
all 8180
all 8181
= 1070 935
imp 8183 89
imp 278 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 274 8189
imp 8190 89
imp 1069 8191
imp 8192 89
= 1457 3862
imp 8194 89
imp 1455 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 1451 8200
imp 8201 89
imp 1447 8202
imp 8203 89
= 280 2779
imp 8205 89
imp 278 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 274 8211
imp 8212 89
imp 270 8213
imp 8214 89
imp 8215 1767
imp 1736 8216
imp 1712 8217
imp 8204 8218
imp 1677 8219
all 8220
all 8221
all 8222
all 8223
all 8224
all 8225
all 8226
imp 8227 1850
imp 8193 8228
imp 7603 8229
imp 1616 8230
all 8231
all 8232
all 8233
= 280 1469
imp 8235 89
imp 278 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 274 8241
imp 8242 89
imp 270 8243
imp 8244 89
= 1457 3918
imp 8246 89
imp 1455 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 1451 8252
imp 8253 89
imp 1447 8254
imp 8255 89
imp 8256 1770
imp 1677 8257
all 8258
all 8259
all 8260
all 8261
all 8262
all 8263
all 8264
imp 8265 1850
imp 1638 8266
imp 8245 8267
imp 1616 8268
all 8269
all 8270
all 8271
all 8272
spec 1859 359 2753
spec 8273 127 8274
spec 8234 51 8275
spec 8182 450 8276
spec 8096 112 8277
spec 8046 17 8278
spec 1894 450 2753
mp 7986 8279 8280
mp 7540 8281 2753
mp 7527 8282 2753
imp 1827 8031
imp 1712 8284
imp 8019 8285
imp 1803 8286
all 8287
all 8288
all 8289
all 8290
all 8291
all 8292
spec 8293 219 2753
gen 8294
mp 7957 8283 8295
mp 7615 7885 8296
subst 7475 112 17 8297 7876
= 7516 7510
= 51 0
imp 8300 1446
= 7 51
imp 8302 89
all 8303
imp 8304 89
+ 3475 1
= 8306 359
imp 8307 89
imp 8305 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 6822 8313
imp 8314 89
imp 8301 8315
imp 8316 89
imp 470 1410
all 8318
all 8319
imp 8320 509
imp 8321 89
imp 8322 89
imp 466 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
= 5 359
imp 1689 8332
= 2655 750
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 2654 8338
imp 8339 89
imp 1695 8340
imp 8341 89
imp 8333 8342
imp 8343 89
imp 8300 1445
+ 3558 1
= 8346 750
imp 8347 89
imp 8305 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 6822 8353
imp 8354 89
imp 8345 8355
imp 8356 89
imp 8300 2547
* 51 757
+ 8359 1
= 8360 757
imp 8361 89
imp 8305 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 6822 8367
imp 8368 89
imp 8358 8369
imp 8370 89
= 17 750
imp 1689 8372
= 2638 757
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 2637 8378
imp 8379 89
imp 1695 8380
imp 8381 89
imp 8373 8382
imp 8383 89
imp 2915 402
imp 8357 8385
imp 8331 8386
imp 8384 8387
imp 8371 8388
imp 8331 8389
imp 8300 2797
* 51 902
+ 8392 1
= 8393 902
imp 8394 89
imp 8305 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 6822 8400
imp 8401 89
imp 8391 8402
imp 8403 89
= 112 757
imp 1689 8405
= 1701 902
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 1699 8411
imp 8412 89
imp 1695 8413
imp 8414 89
imp 8406 8415
imp 8416 89
imp 8300 269
+ 3631 1
= 8419 757
imp 8420 89
imp 8305 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 6822 8426
imp 8427 89
imp 8418 8428
imp 8429 89
imp 8430 1767
imp 8331 8431
imp 8417 8432
imp 8404 8433
imp 8331 8434
all 8435
imp 8300 2631
* 51 935
+ 8438 1
= 8439 935
imp 8440 89
imp 8305 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 6822 8446
imp 8447 89
imp 8437 8448
imp 8449 89
= 127 902
imp 1689 8451
= 3321 935
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 3309 8457
imp 8458 89
imp 1695 8459
imp 8460 89
imp 8452 8461
imp 8462 89
= 1589 453
imp 8464 89
all 8465
imp 8466 89
+ 458 359
= 17 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8467 8473
imp 8474 89
imp 8475 89
imp 8320 8476
imp 8477 89
imp 8478 89
imp 466 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 1765 7636
imp 1838 8488
imp 8487 8489
imp 8463 8490
imp 8450 8491
imp 8331 8492
all 8493
all 8494
imp 8300 2850
* 51 1416
+ 8497 1
= 8498 1416
imp 8499 89
imp 8305 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 6822 8505
imp 8506 89
imp 8496 8507
imp 8508 89
= 112 935
imp 1689 8510
= 1701 1416
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 1699 8516
imp 8517 89
imp 1695 8518
imp 8519 89
imp 8511 8520
imp 8521 89
imp 8131 1767
imp 8487 8523
imp 8522 8524
imp 8509 8525
imp 8331 8526
all 8527
all 8528
all 8529
= 8306 1469
imp 8531 89
imp 8305 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 6822 8537
imp 8538 89
imp 8301 8539
imp 8540 89
imp 8487 7604
imp 1712 8542
imp 8541 8543
imp 8331 8544
all 8545
all 8546
all 8547
all 8548
= 1415 453
imp 8550 89
all 8551
imp 8552 89
+ 458 902
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 8320 8562
imp 8563 89
imp 8564 89
imp 466 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8245 1767
imp 8487 8574
imp 1712 8575
imp 7626 8576
imp 8573 8577
all 8578
all 8579
all 8580
all 8581
all 8582
imp 1827 1768
imp 1712 8584
imp 1688 8585
imp 1803 8586
all 8587
all 8588
all 8589
all 8590
all 8591
all 8592
spec 8593 0 2753
spec 8583 51 8594
spec 8549 359 8595
spec 8530 5 8596
spec 8495 51 8597
spec 8436 127 8598
spec 8390 1 8599
spec 520 450 2753
mp 8331 8600 8601
+ 3475 0
= 8603 359
imp 8604 89
imp 6822 8605
imp 8606 89
imp 8350 8371
+ 452 1
= 8609 757
imp 8610 89
imp 8305 8611
imp 8612 89
= 8419 902
imp 8614 89
imp 8305 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 6822 8620
imp 8621 89
imp 8418 8622
imp 8623 89
imp 8613 8624
all 8625
imp 7856 8131
all 8627
all 8628
spec 295 359 2753
spec 8629 51 8630
spec 8626 359 8631
spec 8608 0 8632
mp 6822 2753 6827
+ 3558 0
= 8635 1
+ 359 0
add0 359
law 8638
+ 1 0
= 8635 8640
spec 56 359 2753
refl 8603
law 8643
subst 8641 3475 359 8642 8644
subst 8636 8637 359 8639 8645
mp 8604 8634 8646
intro 8647
mp 8607 8633 8648
mp 8357 8602 8649
mp 8344 8650 2753
mp 8331 8651 8601
+ 3425 0
= 8653 127
imp 8654 89
imp 6822 8655
imp 8656 89
imp 8310 8357
= 8609 750
imp 8659 89
imp 8305 8660
imp 8661 89
imp 8662 8430
all 8663
imp 7570 89
imp 253 8665
imp 8666 89
imp 8667 1838
all 8668
all 8669
spec 295 127 2753
spec 8670 51 8671
spec 8664 127 8672
spec 8658 0 8673
= 8603 1
add0 127
law 8676
= 8603 8640
spec 56 127 2753
refl 8653
law 8680
subst 8678 3425 127 8679 8681
subst 8675 7723 127 8677 8682
mp 8654 8634 8683
intro 8684
mp 8657 8674 8685
mp 8317 8652 8686
mp 7487 8687 2753
subst 331 5 1 8688 6776
refl 7515
law 8690
subst 8299 1 5 8689 8691
subst 7581 17 112 8298 8692
subst 7513 7515 127 7580 8693
= 1 7512
imp 5142 7530
imp 7998 8696
imp 4051 7839
imp 8057 8698
all 8699
imp 268 2675
= 314 935
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 253 8706
imp 8707 89
imp 274 8708
imp 8709 89
imp 8701 8710
imp 8711 89
imp 8712 7853
imp 8131 8713
all 8714
all 8715
spec 425 359 2753
spec 8716 450 8717
spec 8700 112 8718
spec 8697 5 8719
mp 7540 8720 2753
mp 8344 8721 2753
refl 7510
law 8723
subst 8695 7510 359 8722 8724
subst 7166 7510 127 8694 8725
mp 7508 2753 8726
intro 8727
gen 8728
mp 7489 7506 8729
intro 8730
dne 8731
mp 7507 2753 8732
intro 8733
gen 8734
mp 7489 7506 8735
intro 8736
dne 8737
mp 7474 2753 8738
intro 8739
gen 8740
mp 7457 7473 8741
intro 8742
dne 8743
mp 37 2753 8744
intro 8745
gen 8746
mp 7457 7473 8747
intro 8748
dne 8749
mp 104 2753 8750
intro 8751
spec 2532 1 2753
= 1457 902
imp 8754 89
imp 1455 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 1451 8760
imp 8761 89
imp 1447 8762
imp 8763 89
imp 1827 8523
imp 1712 8765
imp 8764 8766
imp 1803 8767
all 8768
all 8769
all 8770
all 8771
all 8772
all 8773
all 8774
subst 8775 5 0 2753 2753
mp 2530 8753 8776
subst 402 0 1 8777 2753
mp 104 2753 8778
intro 8779
mp 2408 8752 8780
intro 8781
dne 8782
intro 8783
gen 8784
intro 8785
imp 278 2535
spec 8787 1 2753
imp 121 186
imp 952 8789
spec 7431 5 7432
spec 8790 17 8791
mp 336 8792 2753
= 380 6
imp 8794 89
all 8795
imp 8796 89
imp 8797 121
spec 217 5 2753
spec 8798 17 8799
mp 799 8800 2753
mp 625 8793 8801
mp 253 8788 8802
intro 8803
gen 8804
mp 7395 8786 8805
intro 8806
gen 8807
intro 8808
gen 8809
mp 7414 7443 8810
mp 7396 7411 8811
mp 2536 7393 8812
intro 8813
spec 2481 1 2753
= 169 935
imp 8816 89
all 8817
imp 8818 89
imp 8819 1410
all 8820
all 8821
* 3524 5
s 8823
= 380 8824
imp 8825 89
all 8826
imp 8827 89
* 1 8824
+ 8829 112
= 17 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8828 8835
imp 8836 89
imp 8837 89
imp 8822 8838
imp 8839 89
imp 8840 89
imp 466 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 2431 89
all 8852
imp 8853 89
spec 1047 450 2753
spec 8854 112 8855
imp 2507 89
all 8857
imp 8858 89
spec 309 0 2753
spec 8859 1 8860
imp 1765 89
all 8862
spec 352 1 2753
spec 351 450 8864
spec 6853 1 6854
imp 1689 104
= 2655 5
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 2654 8872
imp 8873 89
imp 1695 8874
imp 8875 89
imp 8867 8876
imp 8877 89
= 280 0
imp 8879 89
imp 278 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 274 8885
imp 8886 89
imp 270 8887
imp 8888 89
= 396 0
imp 8890 89
imp 394 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 610 8896
imp 8897 89
imp 4913 8898
imp 8899 89
imp 8900 191
spec 2509 17 2753
spec 8901 5 8902
mp 8889 8903 2753
subst 8878 5 0 8904 2753
mp 6852 8866 8905
= 1477 1419
imp 8907 89
all 8908
imp 8909 89
+ 1424 750
= 17 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8918 89
imp 1413 8919
imp 8920 89
imp 8921 89
imp 466 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
= 1507 0
imp 8931 89
imp 394 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 610 8937
imp 8938 89
imp 1506 8939
imp 8940 89
= 5 17
imp 1689 8942
= 2655 112
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 2654 8948
imp 8949 89
imp 1695 8950
imp 8951 89
imp 8943 8952
imp 8953 89
= 4747 935
imp 8955 89
imp 2764 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 2760 8961
imp 8962 89
imp 4745 8963
imp 8964 89
imp 2915 104
imp 8965 8966
imp 4820 8967
imp 8954 8968
imp 8941 8969
imp 8930 8970
= 169 1648
imp 8972 89
all 8973
imp 8974 89
imp 8975 1410
all 8976
all 8977
* 6127 5
s 8979
= 3525 8980
imp 8981 89
all 8982
imp 8983 89
* 1 8980
+ 8985 757
= 17 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
imp 8993 89
imp 8978 8994
imp 8995 89
imp 8996 89
imp 466 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 1446 1328
= 7 750
imp 9007 89
all 9008
imp 9009 89
+ 1358 1
= 9011 0
imp 9012 89
imp 9010 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 2230 9018
imp 9019 89
imp 9006 9020
imp 9021 89
= 17 112
imp 1689 9023
= 2638 127
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 2637 9029
imp 9030 89
imp 1695 9031
imp 9032 89
imp 9024 9033
imp 9034 89
+ 1417 1
= 9036 8980
imp 9037 89
all 9038
imp 9039 89
+ 8985 1416
= 17 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
imp 9048 89
imp 8978 9049
imp 9050 89
imp 9051 89
imp 466 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 2797 269
* 902 17
+ 9062 1
= 9063 1416
imp 9064 89
imp 2806 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 2802 9070
imp 9071 89
imp 9061 9072
imp 9073 89
imp 1765 402
imp 9074 9075
imp 9060 9076
imp 9035 9077
imp 9022 9078
imp 9005 9079
all 9080
= 169 3002
imp 9082 89
all 9083
imp 9084 89
imp 9085 1410
all 9086
all 9087
s 1390
* 9089 5
s 9090
= 1415 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 902
= 17 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
imp 9104 89
imp 9088 9105
imp 9106 89
imp 9107 89
imp 466 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
= 1589 9091
imp 9117 89
all 9118
imp 9119 89
+ 9096 359
= 17 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 89
imp 9088 9129
imp 9130 89
imp 9131 89
imp 466 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9140 8574
imp 1712 9141
imp 2521 9142
imp 9116 9143
all 9144
all 9145
= 169 1639
imp 9147 89
all 9148
imp 9149 89
imp 9150 1410
all 9151
all 9152
s 1648
* 9154 5
s 9155
= 4716 9156
imp 9157 89
all 9158
imp 9159 89
* 1 9156
+ 9161 935
= 17 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9160 9167
imp 9168 89
imp 9169 89
imp 9153 9170
imp 9171 89
imp 9172 89
imp 466 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
= 4747 0
imp 9182 89
imp 2764 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 2760 9188
imp 9189 89
imp 4745 9190
imp 9191 89
= 112 359
imp 1689 9193
= 1701 750
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 1699 9199
imp 9200 89
imp 1695 9201
imp 9202 89
imp 9194 9203
imp 9204 89
= 1589 9156
imp 9206 89
all 9207
imp 9208 89
+ 9161 359
= 17 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9209 9215
imp 9216 89
imp 9217 89
imp 9153 9218
imp 9219 89
imp 9220 89
imp 466 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 1768
imp 9205 9230
imp 9192 9231
imp 9181 9232
all 9233
all 9234
all 9235
= 169 2779
imp 9237 89
all 9238
imp 9239 89
imp 9240 1410
all 9241
all 9242
* 5632 5
s 9244
= 9036 9245
imp 9246 89
all 9247
imp 9248 89
* 1 9245
+ 9250 1416
= 17 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9249 9256
imp 9257 89
imp 9258 89
imp 9243 9259
imp 9260 89
imp 9261 89
imp 466 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 2797 1446
* 902 359
+ 9272 1
= 9273 0
imp 9274 89
imp 2806 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 2802 9280
imp 9281 89
imp 9271 9282
imp 9283 89
= 1589 9245
imp 9285 89
all 9286
imp 9287 89
+ 9250 359
= 17 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9288 9294
imp 9295 89
imp 9296 89
imp 9243 9297
imp 9298 89
imp 9299 89
imp 466 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 8031
imp 1712 9309
imp 9284 9310
imp 9270 9311
all 9312
all 9313
all 9314
all 9315
= 169 3862
imp 9317 89
all 9318
imp 9319 89
imp 9320 1410
all 9321
all 9322
* 6462 5
s 9324
= 1415 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 902
= 17 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
imp 9338 89
imp 9323 9339
imp 9340 89
imp 9341 89
imp 466 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
= 1589 9325
imp 9351 89
all 9352
imp 9353 89
+ 9330 359
= 17 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9354 9360
imp 9361 89
imp 9362 89
imp 9323 9363
imp 9364 89
imp 9365 89
imp 466 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 8080
imp 1712 9375
imp 2521 9376
imp 9350 9377
all 9378
all 9379
all 9380
all 9381
all 9382
imp 1827 8165
imp 1712 9384
imp 2521 9385
imp 1803 9386
all 9387
all 9388
all 9389
all 9390
all 9391
all 9392
spec 9393 750 2753
spec 9383 17 9394
spec 9316 5 9395
spec 9236 1 9396
spec 9146 359 9397
spec 9081 127 9398
spec 8971 112 9399
mp 1827 9400 2753
mp 8889 9401 2753
mp 1765 9402 2753
mp 1803 9403 2753
mp 8764 9404 2753
mp 1712 9405 2753
subst 1748 1 112 9406 7033
subst 7636 1 0 8906 9407
mp 1328 2753 9408
intro 9409
gen 9410
mp 8863 8865 9411
intro 9412
dne 9413
mp 268 2753 9414
intro 9415
gen 9416
mp 8858 8861 9417
intro 9418
dne 9419
mp 269 2753 9420
intro 9421
gen 9422
mp 8851 8856 9423
intro 9424
dne 9425
intro 9426
intro 9427
intro 9428
gen 9429
gen 9430
gen 9431
gen 9432
mp 2480 8815 9433
subst 1748 1 0 9434 7033
intro 9435
gen 9436
mp 2533 8814 9437
intro 9438
imp 269 1900
* 17 0
+ 9441 1
= 9442 0
imp 9443 89
imp 253 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 301 9449
imp 9450 89
imp 9440 9451
imp 9452 89
= 1070 0
imp 9454 89
imp 278 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 274 9460
imp 9461 89
imp 1069 9462
imp 9463 89
imp 9464 104
imp 8889 9465
= 147 0
imp 9467 89
imp 394 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 610 9473
imp 9474 89
imp 1329 9475
imp 9476 89
imp 8900 104
imp 9477 9478
all 9479
all 9466
all 9481
spec 1086 0 2753
spec 9482 5 9483
spec 9480 1 9484
spec 9466 0 9485
mp 2507 9486 2753
intro 3839
mp 9440 2753 9488
* 5 0
+ 9490 0
= 9491 0
imp 9492 89
imp 301 9493
imp 9494 89
spec 9447 0 2753
mp 301 2753 2753
+ 9441 0
= 9498 1
+ 0 0
add0 0
law 9501
= 9498 8640
mul0 5
law 9504
refl 9491
law 9506
subst 9503 9490 0 9505 9507
subst 9499 9500 0 9502 9508
mp 9492 9497 9509
intro 9510
mp 9495 9496 9511
intro 9512
intro 9513
mp 9450 9489 9514
intro 9515
mp 9453 9487 9516
intro 9517
gen 9518
gen 9519
mp 2510 9439 9520
intro 9521
+ 70 0
= 9523 0
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 301 9528
imp 9529 89
imp 301 9530
imp 9531 89
imp 9440 9532
imp 9533 89
= 1051 0
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 952 9539
imp 9540 89
imp 274 9541
imp 9542 89
imp 270 9543
imp 9544 89
= 314 0
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 253 9550
imp 9551 89
imp 274 9552
imp 9553 89
imp 1069 9554
imp 9555 89
imp 9556 104
imp 9545 9557
= 169 127
imp 9559 89
all 9560
imp 9561 89
* 127 1
+ 9563 17
= 9564 0
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9562 9569
imp 9570 89
imp 610 9571
imp 9572 89
imp 1329 9573
imp 9574 89
+ 9563 5
= 9576 0
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 278 9581
imp 9582 89
imp 610 9583
imp 9584 89
imp 4913 9585
imp 9586 89
imp 9587 104
imp 9575 9588
all 9589
all 9558
all 9591
spec 1067 0 2753
spec 9592 5 9593
spec 9590 1 9594
spec 9558 0 9595
mp 2493 9596 2753
spec 9525 0 2753
mp 9492 9598 9509
intro 9599
mp 9527 9497 9600
intro 9601
intro 9602
mp 9531 9489 9603
intro 9604
mp 9534 9597 9605
intro 9606
gen 9607
gen 9608
mp 2496 9522 9609
intro 9610
imp 2452 89
all 9612
imp 9613 89
spec 2168 450 2753
spec 9614 1 9615
spec 8854 1 8855
= 254 359
imp 9618 89
imp 253 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 301 9624
imp 9625 89
imp 297 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
spec 309 17 2753
spec 9631 1 9632
= 1477 8824
imp 9634 89
all 9635
imp 9636 89
+ 8829 750
= 17 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9637 9643
imp 9644 89
imp 9645 89
imp 8822 9646
imp 9647 89
imp 9648 89
imp 466 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
= 1507 750
imp 9658 89
imp 394 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 610 9664
imp 9665 89
imp 1506 9666
imp 9667 89
imp 1689 331
= 1754 112
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 1753 9674
imp 9675 89
imp 1695 9676
imp 9677 89
imp 9669 9678
imp 9679 89
imp 9680 1131
imp 9668 9681
imp 9657 9682
= 169 1416
imp 9684 89
all 9685
imp 9686 89
imp 9687 1410
all 9688
all 9689
* 1414 5
s 9691
= 3525 9692
imp 9693 89
all 9694
imp 9695 89
* 1 9692
+ 9697 757
= 17 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9696 9703
imp 9704 89
imp 9705 89
imp 9690 9706
imp 9707 89
imp 9708 89
imp 466 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
* 359 17
+ 9718 1
= 9719 757
imp 9720 89
imp 9010 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 2230 9726
imp 9727 89
imp 2585 9728
imp 9729 89
imp 9730 2464
imp 9717 9731
all 9732
imp 1838 2464
imp 1827 9734
all 9735
all 9736
imp 2412 1328
= 1477 1395
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 7104 9743
imp 9744 89
imp 9745 89
imp 8849 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 2230 9751
imp 2417 9752
imp 9753 89
imp 9006 9754
imp 9755 89
imp 9756 89
imp 9738 9757
imp 9758 89
imp 1445 191
= 3525 1395
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 7165 9765
imp 9766 89
imp 9767 89
imp 2431 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 1451 9773
imp 2417 9774
imp 9775 89
imp 9760 9776
imp 9777 89
imp 9778 89
imp 2413 9779
imp 9780 89
imp 8131 2464
imp 1616 9782
all 9783
all 9784
all 9785
imp 9781 9786
imp 4677 9787
spec 2472 127 2753
spec 9788 112 9789
mp 2673 9790 2753
mp 9759 9791 2753
spec 9737 17 9792
spec 9733 5 9793
spec 9683 1 9794
mp 1616 9795 2753
mp 2463 9796 2753
mp 1765 9797 2753
imp 9680 191
imp 9668 9799
imp 9657 9800
imp 9730 2474
imp 9717 9802
all 9803
imp 1838 2474
imp 1827 9805
all 9806
all 9807
imp 8131 2474
imp 1616 9809
all 9810
all 9811
all 9812
spec 9813 112 2753
spec 9808 17 9814
spec 9804 5 9815
spec 9801 1 9816
mp 1616 9817 2753
mp 2463 9818 2753
mp 1765 9819 2753
subst 1748 1 0 9820 7033
subst 2531 1 51 9798 9821
mp 6818 6828 9822
mp 89 2753 9823
intro 9824
gen 9825
mp 8863 8865 9826
intro 9827
dne 9828
mp 89 2753 9829
intro 9830
gen 9831
mp 7470 9633 9832
intro 9833
dne 9834
mp 89 2753 9835
intro 9836
gen 9837
mp 8853 9617 9838
intro 9839
dne 9840
mp 89 2753 9841
intro 9842
gen 9843
mp 9613 9616 9844
intro 9845
dne 9846
intro 9847
dne 9848
intro 9849
gen 9850
mp 2482 9611 9851
intro 9852
spec 2182 1 2753
imp 552 402
imp 121 9855
spec 214 5 2753
spec 9856 51 9857
imp 1906 89
imp 2085 89
imp 9860 2128
spec 1999 51 2753
spec 9861 5 9862
= 1589 359
imp 9864 89
all 9865
imp 9866 89
spec 181 127 2753
* 112 450
+ 9869 1
= 9870 359
imp 9871 89
all 9872
imp 9873 89
= 1589 9869
imp 9875 89
all 9876
imp 9877 89
* 127 450
= 1477 9879
imp 9880 89
all 9881
imp 9882 89
+ 9879 1
= 9884 5
imp 9885 89
all 9886
imp 9887 89
imp 9888 7673
imp 9883 9889
= 3525 17
imp 9891 89
all 9892
imp 9893 89
= 3525 5
imp 9895 89
all 9896
imp 9897 89
imp 108 9898
imp 9894 9899
all 9900
* 17 450
spec 125 357 2753
spec 9901 9902 9903
spec 9890 127 9904
= 7509 1
+ 17 17
= 1 9869
= 9869 1
+ 51 51
* 17 9910
* 112 9910
= 9912 1
* 17 51
+ 9914 9914
* 112 51
+ 9916 9916
= 9917 1
+ 17 9914
+ 112 9916
= 9920 113
spec 53 17 2753
refl 9919
law 9923
subst 9921 9914 17 9922 9924
+ 1 9916
= 9917 9926
refl 9915
law 9928
subst 9927 9914 17 9922 9929
subst 9918 9919 9907 9925 9930
* 112 219
+ 9916 313
= 9932 9933
* 127 8
+ 395 9563
= 9935 9936
all 9937
spec 74 17 2753
spec 9938 51 9939
spec 9934 51 9940
subst 9913 9915 9907 9931 9941
= 9869 313
= 1 9910
= 9910 1
+ 51 0
s 9946
= 9947 193
add0 51
law 9949
refl 9947
law 9951
subst 9948 9946 51 9950 9952
addS 51 0
law 9954
subst 9945 9947 450 9953 9955
refl 9910
law 9957
subst 9944 9910 450 9956 9958
refl 9902
law 9960
subst 9943 450 9910 9959 9961
subst 9909 9911 9907 9942 9962
subst 9908 9902 9907 9963 9961
* 9910 17
* 9910 112
= 9966 1
+ 3631 3631
+ 3422 3422
= 9969 1
+ 17 3631
+ 112 3422
= 9972 113
spec 56 17 2753
refl 9971
law 9975
subst 9973 3631 17 9974 9976
+ 1 3422
= 9969 9978
refl 9968
law 9980
subst 9979 3631 17 9974 9981
subst 9970 9971 9907 9977 9982
* 9910 1
+ 55 55
= 9984 9985
+ 51 5
* 9987 1
+ 55 59
= 9988 9989
all 9990
spec 80 51 2753
spec 9991 51 9992
spec 9986 17 9993
subst 9967 9968 9907 9983 9994
= 7509 1209
refl 7514
law 9997
subst 9996 450 9910 9959 9998
subst 9906 9965 9907 9995 9999
subst 9906 9907 9902 9964 10000
= 1 7509
subst 10002 7514 9907 10000 9998
subst 9909 9907 7514 10003 9963
= 169 1414
imp 10005 89
all 10006
imp 10007 89
imp 10008 1410
all 10009
all 10010
* 359 450
s 10012
+ 10013 1
s 1001
* 10015 5
s 10016
= 10014 10017
imp 10018 89
all 10019
imp 10020 89
* 1 10017
+ 10022 10012
= 17 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10021 10028
imp 10029 89
imp 10030 89
imp 10011 10031
imp 10032 89
imp 10033 89
imp 466 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
= 358 357
imp 10043 89
all 10044
imp 10045 89
imp 2412 1446
= 380 9692
imp 10048 89
all 10049
imp 10050 89
+ 9697 112
= 17 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 10051 10057
imp 10058 89
imp 10059 89
imp 9690 10060
imp 10061 89
imp 10062 89
imp 466 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 9768
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 1451 10076
imp 2417 10077
imp 10078 89
imp 1447 10079
imp 10080 89
imp 10081 89
imp 10047 10082
imp 10083 89
= 1589 360
imp 10085 89
all 10086
imp 10087 89
= 169 1478
imp 10089 89
all 10090
imp 10091 89
imp 10092 1410
all 10093
all 10094
s 3524
* 10096 5
s 10097
= 380 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 112
= 17 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
imp 10111 89
imp 10095 10112
imp 10113 89
imp 10114 89
imp 466 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 7673
imp 10088 10124
imp 10084 10125
imp 2417 10126
imp 2412 1445
= 380 1480
imp 10129 89
all 10130
imp 10131 89
+ 1485 112
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
imp 10140 89
imp 1476 10141
imp 10142 89
imp 10143 89
imp 466 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
= 1415 1395
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 7252 10157
imp 10158 89
imp 10159 89
imp 10152 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 2760 10165
imp 2417 10166
imp 10167 89
imp 4745 10168
imp 10169 89
imp 10170 89
imp 10128 10171
imp 10172 89
imp 2431 9898
imp 7669 10174
imp 10173 10175
imp 2417 10176
all 10177
imp 2412 268
imp 2797 268
imp 1588 2281
imp 10181 89
imp 10182 89
imp 466 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
= 8 935
imp 10192 89
all 10193
imp 10194 89
= 4716 1395
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10195 10200
imp 10201 89
imp 10202 89
imp 10191 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 2802 10208
imp 2417 10209
imp 10210 89
imp 10180 10211
imp 10212 89
imp 10213 89
imp 10179 10214
imp 10215 89
= 1415 5
imp 10217 89
all 10218
imp 10219 89
imp 2431 10220
imp 2321 10221
imp 10216 10222
imp 2417 10223
all 10224
all 10225
= 1589 1395
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 2296 10231
imp 10232 89
imp 10233 89
imp 10191 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 610 10239
imp 2417 10240
imp 10241 89
imp 1506 10242
imp 10243 89
imp 10244 89
imp 10179 10245
imp 10246 89
imp 2431 2325
imp 2321 10248
imp 10247 10249
imp 2417 10250
all 10251
all 10252
all 10253
spec 2349 450 2753
spec 10254 127 10255
spec 10226 112 10256
spec 10178 231 10257
spec 10127 9902 10258
mp 2417 10259 7809
mp 9759 10260 2753
spec 92 231 2753
mp 10046 10261 10262
s 9869
+ 10264 1
= 10265 10098
imp 10266 89
all 10267
imp 10268 89
+ 10103 9869
= 17 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
imp 10277 89
imp 10095 10278
imp 10279 89
imp 10280 89
imp 466 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 8849 10289
imp 1005 1410
all 10291
all 10292
= 10265 1014
imp 10294 89
all 10295
imp 10296 89
+ 1019 9869
= 17 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10297 10303
imp 10304 89
imp 10305 89
imp 10293 10306
imp 10307 89
imp 10308 89
imp 466 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 2431 10317
all 10318
spec 1042 450 2753
spec 10319 112 10320
spec 10290 17 10321
mp 1616 10322 2753
mp 10042 10263 10323
subst 7673 9902 7514 10004 10324
subst 7673 7514 9902 10001 10325
mp 9878 9905 10326
imp 1906 9874
imp 9874 1906
imp 10329 89
imp 10328 10330
= 396 750
imp 10332 89
all 10333
imp 10334 89
imp 552 10335
imp 10335 552
imp 10337 89
imp 10336 10338
imp 10339 89
imp 9668 10340
imp 610 10341
* 359 5
+ 10343 1
= 10344 757
imp 10345 89
all 10346
imp 10347 89
imp 204 10348
imp 10348 204
imp 10350 89
imp 10349 10351
imp 10352 89
imp 9730 10353
imp 2230 10354
all 10355
all 8133
imp 10357 89
imp 204 10358
imp 10358 204
imp 10360 89
imp 10359 10361
imp 10362 89
imp 1838 10363
imp 274 10364
all 10365
all 10366
spec 2384 127 2753
spec 10367 17 10368
spec 10356 5 10369
spec 10342 450 10370
imp 8849 223
imp 2431 223
all 10373
spec 1388 450 2753
mp 1695 10375 3340
spec 10374 112 10376
spec 10372 17 10377
mp 1616 10378 2753
mp 274 10371 10379
mp 2463 10380 2753
mp 10328 2753 2753
intro 10382
intro 10383
mp 10331 10381 10384
intro 10385
dne 10386
mp 1906 10387 2753
mp 9874 10327 10388
mp 9867 9868 10389
intro 10390
mp 9859 9863 10391
mp 1899 9858 10392
+ 9916 1
= 10394 359
imp 10395 89
all 10396
imp 10397 89
imp 301 10398
imp 10398 301
imp 10400 89
imp 10399 10401
spec 10342 51 10370
mp 274 10403 10379
mp 2463 10404 2753
mp 10400 2753 2753
intro 10406
intro 10407
mp 10402 10405 10408
intro 10409
dne 10410
= 113 359
imp 10412 89
all 10413
imp 10414 89
= 10394 112
imp 10416 89
all 10417
imp 10418 89
* 127 51
+ 10420 1
= 10421 127
imp 10422 89
all 10423
imp 10424 89
= 10421 5
imp 10426 89
all 10427
imp 10428 89
imp 848 10429
imp 10425 10430
* 359 51
+ 10432 1
= 10433 17
imp 10434 89
all 10435
imp 10436 89
= 10433 5
imp 10438 89
all 10439
imp 10440 89
imp 108 10441
imp 10437 10442
all 10443
spec 125 9914 2753
spec 10444 17 10445
spec 10431 127 10446
= 9914 17
= 9916 1
imp 10449 10429
spec 110 9914 2753
spec 10450 17 10451
mp 10448 10452 9922
mp 10419 10447 10453
= 2244 359
imp 10455 89
all 10456
imp 10457 89
= 128 750
imp 10459 89
all 10460
imp 10461 89
imp 3317 848
imp 10462 10463
= 2244 17
imp 10465 89
all 10466
imp 10467 89
imp 108 3357
imp 10468 10469
all 10470
spec 125 17 2753
spec 10471 127 10472
spec 10464 127 10473
imp 8849 7104
imp 10458 10475
imp 10084 10476
imp 1451 10477
= 25 750
imp 10479 89
all 10480
imp 10481 89
imp 2431 7165
imp 10482 10483
imp 10173 10484
imp 2760 10485
all 10486
imp 2431 7252
imp 625 10488
imp 10216 10489
imp 2802 10490
all 10491
all 10492
imp 2431 614
imp 625 10494
imp 10247 10495
imp 610 10496
all 10497
all 10498
all 10499
spec 2406 450 2753
spec 10500 127 10501
spec 10493 112 10502
spec 10487 112 10503
spec 10478 17 10504
mp 2230 10505 7126
mp 9759 10506 2753
mp 7778 10507 7825
mp 1616 10508 2753
mp 10415 10474 10509
= 127 127
imp 7105 3317
spec 110 127 2753
spec 10512 127 10513
refl 127
law 10515
mp 10511 10514 10516
mp 10458 10510 10517
mp 10415 10454 10518
mp 10398 10411 10519
mp 301 10393 10520
subst 8878 5 51 10521 2753
mp 2181 9854 10522
intro 10523
intro 10524
intro 10525
gen 10526
gen 10527
gen 10528
intro 10529
intro 10530
gen 10531
gen 10532
mp 2473 9853 10533
intro 10534
imp 2248 89
= 451 750
imp 10537 89
all 10538
imp 10539 89
imp 2546 1328
* 5 1469
s 10542
+ 10543 1
= 10544 491
imp 10545 89
all 10546
imp 10547 89
+ 496 10542
= 127 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 485 10556
imp 8819 10557
all 10558
all 10559
imp 10560 8838
imp 10561 89
imp 10562 89
imp 466 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
= 1477 970
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 7104 10576
imp 10577 89
imp 10578 89
imp 10571 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 2230 10584
imp 10540 10585
imp 10586 89
imp 9006 10587
imp 10588 89
imp 10589 89
imp 10541 10590
imp 10591 89
= 113 127
imp 10593 89
all 10594
imp 10595 89
imp 1162 2265
all 10597
all 10598
imp 10599 1197
imp 10600 89
imp 10601 89
imp 466 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 2296
imp 10596 10611
imp 10592 10612
imp 2230 10613
imp 10540 10614
= 451 757
imp 10616 89
all 10617
imp 10618 89
imp 2541 1446
* 5 1390
s 10621
+ 10622 1
= 10623 491
imp 10624 89
all 10625
imp 10626 89
+ 496 10621
= 127 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10627 10633
imp 10634 89
imp 485 10635
imp 9687 10636
all 10637
all 10638
imp 10639 10060
imp 10640 89
imp 10641 89
imp 466 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
= 3525 1163
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 7165 10655
imp 10656 89
imp 10657 89
imp 10650 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 1451 10663
imp 10619 10664
imp 10665 89
imp 1447 10666
imp 10667 89
imp 10668 89
imp 10620 10669
imp 10670 89
= 25 359
imp 10672 89
all 10673
imp 10674 89
imp 895 10557
all 10676
all 10677
imp 10678 989
imp 10679 89
imp 10680 89
imp 466 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 7104
imp 10675 10690
imp 10671 10691
imp 1451 10692
imp 10619 10693
all 10694
= 451 902
imp 10696 89
all 10697
imp 10698 89
imp 3048 268
s 6449
+ 10701 1
= 10702 491
imp 10703 89
all 10704
imp 10705 89
+ 496 6449
= 127 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
imp 485 10714
imp 1585 10715
all 10716
all 10717
imp 10718 2281
imp 10719 89
imp 10720 89
imp 466 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
= 1415 1251
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 7252 10734
imp 10735 89
imp 10736 89
imp 10729 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 2760 10742
imp 10699 10743
imp 10744 89
imp 3142 10745
imp 10746 89
imp 10747 89
imp 10700 10748
imp 10749 89
imp 895 10636
all 10751
all 10752
imp 10753 989
imp 10754 89
imp 10755 89
imp 466 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 7165
imp 625 10765
imp 10750 10766
imp 2760 10767
imp 10699 10768
all 10769
all 10770
= 451 935
imp 10772 89
all 10773
imp 10774 89
imp 3124 268
* 5 3002
s 10777
+ 10778 1
= 10779 491
imp 10780 89
all 10781
imp 10782 89
+ 496 10777
= 127 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10783 10789
imp 10790 89
imp 485 10791
imp 1585 10792
all 10793
all 10794
imp 10795 2281
imp 10796 89
imp 10797 89
imp 466 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
= 1589 2250
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 2296 10811
imp 10812 89
imp 10813 89
imp 10806 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 610 10819
imp 10775 10820
imp 10821 89
imp 1506 10822
imp 10823 89
imp 10824 89
imp 10776 10825
imp 10826 89
imp 895 10715
all 10828
all 10829
imp 10830 989
imp 10831 89
imp 10832 89
imp 466 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 614
imp 625 10842
imp 10827 10843
imp 610 10844
imp 10775 10845
all 10846
all 10847
all 10848
spec 2394 127 2753
spec 10849 112 10850
spec 10771 17 10851
spec 10695 5 10852
spec 10615 1 10853
imp 3317 89
imp 10855 9010
spec 355 127 2753
spec 10856 51 10857
mp 10536 10858 2753
mp 2243 10854 10859
mp 610 10860 2753
mp 2317 10861 2753
mp 625 10862 2753
mp 1280 10863 2753
mp 614 2753 10864
intro 10865
imp 470 1266
all 10867
all 10868
imp 10869 1119
imp 10870 89
imp 10871 89
imp 466 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 470 2265
all 10881
all 10882
imp 10883 1119
imp 10884 89
imp 10885 89
imp 466 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 1131
spec 1133 127 2753
spec 10895 1 10896
imp 749 2265
all 10898
all 10899
* 231 5
s 10901
= 358 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 127
= 17 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
imp 10915 89
imp 10900 10916
imp 10917 89
imp 10918 89
imp 466 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
= 25 0
imp 10928 89
all 10929
imp 10930 89
spec 2396 5 2753
imp 2546 191
imp 10689 10579
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 2230 10938
imp 10540 10939
imp 10940 89
imp 3479 10941
imp 10942 89
imp 10943 89
imp 10933 10944
imp 10945 89
imp 10946 191
imp 2546 10947
imp 2541 191
= 380 1163
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 552 10954
imp 10955 89
imp 10956 89
imp 10764 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 301 10962
imp 10619 10963
imp 10964 89
imp 297 10965
imp 10966 89
imp 10967 89
imp 10949 10968
imp 10969 89
imp 10970 191
imp 2541 10971
all 10972
spec 2401 127 2753
spec 10973 112 10974
spec 10948 17 10975
mp 2248 10976 2753
mp 2317 10977 2753
subst 121 17 0 10978 2753
mp 10931 10932 10979
subst 10927 5 0 10980 2753
mp 10880 10897 10981
subst 1748 1 51 10982 7033
subst 2296 51 1 10983 2753
mp 614 2753 10984
intro 10985
mp 10536 10866 10986
intro 10987
dne 10988
intro 10989
intro 10990
intro 10991
intro 10992
gen 10993
gen 10994
gen 10995
gen 10996
gen 10997
mp 2407 10535 10998
intro 10999
mp 1954 2753 2753
intro 11001
intro 11002
mp 1989 2753 11003
intro 11004
dne 11005
mp 1953 11006 2753
intro 11007
intro 11008
gen 11009
gen 11010
gen 11011
mp 2402 11000 11012
intro 11013
spec 214 1 2753
spec 213 0 11015
mp 2138 11016 2753
mp 97 11017 7436
intro 11018
gen 11019
mp 2397 11014 11020
intro 11021
imp 10946 10938
imp 2230 11023
imp 10540 11024
imp 10970 10962
imp 301 11026
imp 10619 11027
all 11028
spec 1995 127 2753
spec 11029 112 11030
spec 11025 17 11031
mp 2243 11032 2753
mp 610 11033 2753
mp 2317 11034 2753
= 128 17
imp 11036 89
all 11037
imp 11038 89
imp 108 848
imp 11039 11040
all 11041
spec 125 5 2753
spec 11042 1 11043
spec 123 127 11044
imp 10599 1233
imp 11046 89
imp 11047 89
imp 466 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
= 128 359
imp 11057 89
all 11058
imp 11059 89
imp 1585 10557
all 11061
all 11062
imp 11063 1605
imp 11064 89
imp 11065 89
imp 466 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 10571 121
imp 11074 11075
imp 11060 11076
imp 2760 11077
= 2244 750
imp 11079 89
all 11080
imp 11081 89
imp 8819 10636
all 11083
all 11084
= 358 8824
imp 11086 89
all 11087
imp 11088 89
+ 8829 127
= 17 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11089 11095
imp 11096 89
imp 11097 89
imp 11085 11098
imp 11099 89
imp 11100 89
imp 466 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 10650 108
imp 11109 11110
imp 11082 11111
imp 2802 11112
all 11113
= 2542 112
imp 11115 89
all 11116
imp 11117 89
imp 9687 10715
all 11119
all 11120
= 358 9692
imp 11122 89
all 11123
imp 11124 89
+ 9697 127
= 17 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
imp 11133 89
imp 11121 11134
imp 11135 89
imp 11136 89
imp 466 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 1162 10715
all 11146
all 11147
imp 11148 1197
imp 11149 89
imp 11150 89
imp 466 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 108
imp 11145 11160
imp 11118 11161
imp 2828 11162
all 11163
all 11164
imp 10795 2207
imp 11166 89
imp 11167 89
imp 466 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 1162 10792
all 11177
all 11178
imp 11179 1197
imp 11180 89
imp 11181 89
imp 466 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 108
imp 11176 11191
imp 132 11192
imp 2855 11193
all 11194
all 11195
all 11196
spec 2238 359 2753
spec 11197 17 11198
spec 11165 112 11199
spec 11114 5 11200
spec 11078 1 11201
imp 2085 223
imp 1695 11203
imp 108 223
imp 301 11205
all 11206
spec 125 51 2753
spec 11207 450 11208
spec 11204 359 11209
spec 102 51 2753
mp 1695 11210 11211
mp 10540 11212 2753
mp 1451 11202 11213
mp 10596 11214 2753
mp 11056 11215 2753
mp 2292 11216 2753
mp 108 11045 11217
mp 2296 11218 2753
intro 11219
mp 2300 2753 2753
intro 11221
intro 11222
mp 2302 2753 11223
intro 11224
dne 11225
mp 2300 11220 11226
intro 11227
mp 2296 2753 2753
intro 11229
intro 11230
mp 2302 2753 11231
intro 11232
dne 11233
mp 2296 11228 11234
intro 11235
mp 2303 2753 2753
intro 11237
intro 11238
mp 2305 2753 11239
intro 11240
dne 11241
mp 2303 11236 11242
intro 11243
mp 2292 2753 2753
intro 11245
intro 11246
mp 2305 2753 11247
intro 11248
dne 11249
mp 2292 11244 11250
intro 11251
mp 2306 11252 2753
mp 10675 2753 11253
intro 11254
gen 11255
mp 2308 11035 11256
intro 11257
dne 11258
intro 11259
intro 11260
intro 11261
intro 11262
intro 11263
gen 11264
gen 11265
gen 11266
gen 11267
gen 11268
mp 2395 11022 11269
intro 11270
all 282
imp 11272 89
= 1070 279
imp 11274 89
all 11275
imp 11276 89
= 147 385
imp 11278 89
all 11279
imp 11280 89
= 1507 5
imp 11282 89
all 11283
imp 11284 89
= 147 5
imp 11286 89
all 11287
imp 11288 89
imp 11285 11289
imp 11281 11290
+ 1289 1
= 11292 17
imp 11293 89
all 11294
imp 11295 89
= 11292 5
imp 11297 89
all 11298
imp 11299 89
imp 108 11300
imp 11296 11301
all 11302
spec 125 70 2753
spec 11303 69 11304
spec 11291 112 11305
= 113 112
imp 11307 89
all 11308
imp 11309 89
= 147 395
imp 11311 89
all 11312
imp 11313 89
imp 108 11314
imp 7778 11315
= 9719 10343
imp 11317 89
all 11318
imp 11319 89
imp 108 11320
imp 10458 11321
all 11322
+ 2670 1
= 11324 148
imp 11325 89
all 11326
imp 11327 89
imp 108 11328
imp 11118 11329
all 11330
all 11331
spec 157 17 2753
spec 11332 17 11333
spec 11323 1 11334
spec 11316 5 11335
spec 92 17 2753
mp 11310 11336 11337
mp 204 11338 2753
mp 11277 11306 11339
imp 400 89
all 11341
imp 11342 89
imp 610 11343
imp 11344 89
imp 4913 11345
imp 11346 89
all 398
imp 11348 89
imp 11347 11349
= 254 750
imp 11351 89
imp 253 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 301 11357
imp 11358 89
imp 297 11359
imp 11360 89
all 11352
imp 11362 89
imp 11361 11363
all 11364
spec 448 112 2753
spec 11365 17 11366
spec 11350 5 11367
mp 291 11368 2753
mp 11273 11340 11369
intro 11370
mp 2375 2753 11371
= 358 127
imp 11373 89
all 11374
imp 11375 89
spec 181 112 2753
= 358 148
imp 11378 89
all 11379
imp 11380 89
= 1589 146
imp 11382 89
all 11383
imp 11384 89
imp 11289 7663
imp 11385 11386
spec 7676 70 7677
spec 11387 112 11388
* 112 168
+ 11390 1
= 11391 148
imp 11392 89
all 11393
imp 11394 89
= 358 11390
imp 11396 89
all 11397
imp 11398 89
* 127 231
= 1589 11400
imp 11401 89
all 11402
imp 11403 89
+ 11400 1
= 11405 5
imp 11406 89
all 11407
imp 11408 89
imp 11409 7663
imp 11404 11410
spec 7676 2363 7677
spec 11411 70 11412
* 127 6
= 1589 11414
imp 11415 89
all 11416
imp 11417 89
imp 11347 11418
imp 610 11419
= 1477 2363
imp 11421 89
all 11422
imp 11423 89
imp 11361 11424
imp 301 11425
all 11426
spec 2371 112 2753
spec 11427 17 11428
spec 11420 5 11429
mp 274 11430 2753
mp 291 11431 2753
mp 11399 11413 11432
= 11405 395
imp 11434 89
all 11435
imp 11436 89
imp 7428 11437
imp 7778 11438
spec 11323 6 11334
spec 11439 1 11440
mp 11310 11441 11337
imp 204 89
spec 355 1 2753
spec 354 5 11444
mp 11443 11445 2753
mp 186 11442 11446
mp 11395 11433 11447
mp 11381 11389 11448
mp 2374 11449 2753
mp 11376 11377 11450
intro 11451
dne 11452
intro 11453
mp 2376 11372 11454
intro 11455
intro 11456
intro 11457
gen 11458
gen 11459
gen 11460
gen 11461
mp 2385 11271 11462
intro 11463
mp 302 2753 2753
intro 11465
intro 11466
mp 304 2753 11467
intro 11468
dne 11469
mp 301 11470 2753
+ 5 279
s 11472
+ 11473 1
= 11474 11390
imp 11475 89
all 11476
imp 11477 89
= 358 11473
imp 11479 89
all 11480
imp 11481 89
+ 17 385
s 11483
= 1589 11484
imp 11485 89
all 11486
imp 11487 89
+ 11484 1
= 11489 5
imp 11490 89
all 11491
imp 11492 89
imp 11493 7663
imp 11488 11494
+ 1 69
s 11496
spec 7676 11497 7677
spec 11495 2363 11498
= 231 11497
spec 7707 11497 7708
= 357 193
= 687 1
+ 1 2139
= 1 11472
= 11472 8
= 313 1209
spec 66 17 2753
spec 11507 5 11508
refl 11496
law 11510
subst 11506 69 2139 11509 11511
subst 11505 11496 11504 11512 11511
+ 2139 1
* 17 112
+ 11515 1
+ 1 11515
= 11516 11517
spec 15 2139 2753
spec 11518 1 11519
= 687 13
refl 254
law 11522
subst 11521 69 2139 11509 11523
subst 11503 11514 11504 11520 11524
subst 11503 11504 11496 11513 11525
= 1 687
subst 11527 254 112 2753 11523
subst 7636 254 11496 11526 11528
refl 231
law 11530
subst 11502 112 11496 11529 11531
mp 11500 11501 11532
mp 11482 11499 11533
+ 112 279
+ 11535 1
= 11536 11390
imp 11537 89
all 11538
imp 11539 89
= 11474 11535
imp 11541 89
all 11542
imp 11543 89
+ 127 385
= 11489 11545
imp 11546 89
all 11547
imp 11548 89
+ 11545 1
= 11550 5
imp 11551 89
all 11552
imp 11553 89
imp 11554 11493
imp 11549 11555
+ 112 1358
s 11557
+ 11558 1
= 11559 17
imp 11560 89
all 11561
imp 11562 89
= 11559 5
imp 11564 89
all 11565
imp 11566 89
imp 108 11567
imp 11563 11568
all 11569
+ 17 69
spec 125 11497 2753
spec 11570 11571 11572
spec 11556 2363 11573
= 280 279
imp 11575 89
all 11576
imp 11577 89
+ 127 5
= 11489 11579
imp 11580 89
all 11581
imp 11582 89
imp 11285 11583
imp 9562 11584
+ 112 17
s 11586
+ 11587 1
= 11588 717
imp 11589 89
all 11590
imp 11591 89
imp 108 11592
imp 384 11593
all 11594
spec 2361 1 2753
spec 2360 17 11596
spec 11595 69 11597
spec 11585 69 11598
mp 253 11599 2753
spec 92 69 2753
mp 11578 11600 11601
mp 11544 11574 11602
= 11571 2363
= 11535 1
imp 11605 11554
spec 110 11571 2753
spec 11606 2363 11607
+ 2139 17
= 1 11390
= 11390 1
* 17 9987
+ 51 17
* 112 11613
= 11614 1
+ 17 2139
+ 1 112
= 113 11617
spec 15 17 2753
spec 11618 2139 11619
+ 9914 69
+ 9916 279
= 11622 1
= 11535 113
refl 11571
law 11625
subst 11624 69 2139 11509 11626
+ 1 279
= 11622 11628
refl 11621
law 11630
subst 11629 9914 17 9922 11631
subst 11623 11571 11616 11627 11632
spec 9934 5 9940
subst 11615 11621 11616 11633 11634
subst 11615 11616 11609 11620 11635
= 11390 313
= 168 1
+ 5 51
= 25 42
spec 15 5 2753
spec 11640 51 11641
+ 17 51
= 1 11643
= 11643 1
+ 5 0
s 11646
+ 17 0
s 11648
= 11649 193
add0 5
law 11651
refl 11647
law 11653
subst 11650 11646 5 11652 11654
addS 5 0
law 11656
subst 11645 11647 6 11655 11657
refl 11639
law 11659
subst 11644 11639 6 11658 11660
subst 11638 11639 9987 11642 11661
refl 2363
law 11663
subst 11637 6 9987 11662 11664
subst 11611 11612 11609 11636 11665
subst 11610 2363 11609 11666 11664
subst 11605 11616 11609 11620 11627
subst 11605 11609 2363 11667 11668
mp 11604 11608 11669
mp 11540 11603 11670
mp 11478 11534 11671
intro 11672
mp 255 2753 2753
intro 11674
intro 11675
mp 257 2753 11676
intro 11677
dne 11678
mp 255 11673 11679
intro 11680
mp 253 2753 2753
intro 11682
intro 11683
mp 257 2753 11684
intro 11685
dne 11686
mp 253 11681 11687
intro 11688
mp 258 11689 2753
mp 11399 2753 11690
intro 11691
gen 11692
mp 260 11471 11693
intro 11694
dne 11695
intro 11696
intro 11697
gen 11698
gen 11699
gen 11700
mp 2372 11464 11701
intro 11702
+ 357 17
+ 11704 1
= 11705 135
imp 11706 89
all 11707
imp 11708 89
= 2352 11704
imp 11710 89
all 11711
imp 11712 89
+ 359 112
s 11714
+ 11715 1
+ 360 112
= 11716 11717
imp 11718 89
all 11719
imp 11720 89
+ 11717 1
= 11722 5
imp 11723 89
all 11724
imp 11725 89
= 11716 5
imp 11727 89
all 11728
imp 11729 89
imp 11726 11730
imp 11721 11731
+ 1293 1
= 11733 17
imp 11734 89
all 11735
imp 11736 89
= 11733 5
imp 11738 89
all 11739
imp 11740 89
imp 108 11741
imp 11737 11742
all 11743
+ 231 5
s 135
spec 125 11746 2753
spec 11744 11745 11747
spec 11732 25 11748
= 11746 11745
= 2351 1
imp 11751 11730
spec 110 11746 2753
spec 11752 11745 11753
= 1 11704
s 128
= 358 11756
spec 11 112 2753
spec 11757 5 11758
refl 11745
law 11760
subst 11755 11745 11746 11759 11761
mp 11750 11754 11762
mp 11713 11749 11763
= 1589 127
imp 11765 89
all 11766
imp 11767 89
= 11722 11579
imp 11769 89
all 11770
imp 11771 89
imp 121 11772
imp 11768 11773
= 1477 359
imp 11775 89
all 11776
imp 11777 89
+ 1001 17
+ 11779 1
= 11780 717
imp 11781 89
all 11782
imp 11783 89
imp 108 11784
imp 11778 11785
all 11786
= 3525 112
imp 11788 89
all 11789
imp 11790 89
+ 3524 17
+ 11792 1
= 11793 135
imp 11794 89
all 11795
imp 11796 89
imp 108 11797
imp 11791 11798
all 11799
all 11800
spec 144 231 2753
spec 11801 17 11802
spec 11787 5 11803
spec 11774 1 11804
mp 430 11805 2753
mp 108 11806 2753
mp 11709 11764 11807
intro 11808
intro 11809
gen 11810
gen 11811
gen 11812
gen 11813
mp 2362 11703 11814
intro 11815
imp 614 89
spec 354 112 11444
= 380 112
imp 11819 89
all 11820
imp 11821 89
spec 181 17 2753
imp 121 2325
imp 430 11824
= 1589 17
imp 11826 89
all 11827
imp 11828 89
imp 108 7663
imp 11829 11830
all 11831
spec 125 168 2753
spec 11832 5 11833
spec 11825 17 11834
mp 2321 11835 2753
imp 2296 10596
imp 10610 11837
imp 10592 11838
imp 10540 11839
imp 7104 10675
imp 10689 11841
imp 10671 11842
imp 10619 11843
all 11844
imp 7165 625
imp 10764 11846
imp 10750 11847
imp 10699 11848
all 11849
all 11850
imp 10841 2336
imp 10827 11852
imp 10775 11853
all 11854
all 11855
all 11856
spec 2343 127 2753
spec 11857 112 11858
spec 11851 17 11859
spec 11845 5 11860
spec 11840 1 11861
mp 2243 11862 2753
mp 2317 11863 2753
mp 1280 11864 2753
mp 614 11865 2753
mp 625 11836 11866
mp 11822 11823 11867
intro 11868
mp 11817 11818 11869
intro 11870
intro 11871
intro 11872
intro 11873
gen 11874
gen 11875
gen 11876
gen 11877
gen 11878
mp 2350 11816 11879
intro 11880
imp 2321 89
imp 2325 89
imp 11883 614
spec 1999 17 2753
spec 11884 5 11885
spec 7676 1 7677
spec 11831 112 11887
imp 10610 7663
imp 430 11889
imp 10592 11890
imp 2230 11891
imp 10540 11892
imp 10689 7673
imp 11829 11894
imp 10671 11895
imp 1451 11896
imp 10619 11897
all 11898
imp 10764 9898
imp 2321 11900
imp 10750 11901
imp 2760 11902
imp 10699 11903
all 11904
all 11905
imp 10841 2325
imp 2321 11907
imp 10827 11908
imp 610 11909
imp 10775 11910
all 11911
all 11912
all 11913
spec 2334 127 2753
spec 11914 112 11915
spec 11906 17 11916
spec 11899 5 11917
spec 11893 1 11918
mp 2243 11919 2753
spec 11207 1 11208
spec 11206 112 11921
imp 10610 223
imp 10689 223
all 11924
spec 1388 127 2753
spec 11204 127 11209
mp 1695 11927 11211
mp 2243 11928 2753
mp 2230 11926 11929
spec 11925 5 11930
spec 11923 1 11931
mp 1280 11932 2753
mp 223 11922 11933
mp 614 11934 2753
mp 610 11920 11935
mp 2317 11936 2753
mp 2321 11937 2753
mp 1280 11938 2753
mp 2325 11888 11939
mp 614 11940 2753
mp 11376 11377 11941
intro 11942
mp 11882 11886 11943
intro 11944
intro 11945
intro 11946
intro 11947
gen 11948
gen 11949
gen 11950
gen 11951
gen 11952
mp 2344 11881 11953
intro 11954
+ 1088 1
= 11956 17
imp 11957 89
all 11958
imp 11959 89
* 17 757
= 1477 11961
imp 11962 89
all 11963
imp 11964 89
+ 11961 1
= 11966 5
imp 11967 89
all 11968
imp 11969 89
imp 11970 7673
imp 11965 11971
* 1 359
spec 9901 11973 9903
spec 11972 5 11974
mp 2300 11975 2753
imp 10008 2265
all 11977
all 11978
* 112 902
s 11980
+ 11981 1
= 11982 10017
imp 11983 89
all 11984
imp 11985 89
+ 10022 11980
= 17 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
imp 11994 89
imp 11979 11995
imp 11996 89
imp 11997 89
imp 466 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 10092 10557
all 12007
all 12008
* 127 935
s 12010
+ 12011 1
= 12012 10098
imp 12013 89
all 12014
imp 12015 89
+ 10103 12010
= 17 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 12016 12022
imp 12023 89
imp 12024 89
imp 12009 12025
imp 12026 89
imp 12027 89
imp 466 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 11063 2281
imp 12037 89
imp 12038 89
imp 466 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 11970
imp 12036 12048
imp 11768 12049
imp 2760 12050
= 169 1417
imp 12052 89
all 12053
imp 12054 89
imp 12055 10636
all 12056
all 12057
s 1414
* 12059 5
s 12060
= 358 12061
imp 12062 89
all 12063
imp 12064 89
* 1 12061
+ 12066 127
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12065 12072
imp 12073 89
imp 12074 89
imp 12058 12075
imp 12076 89
imp 12077 89
imp 466 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 11085 8838
imp 12087 89
imp 12088 89
imp 466 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 108
imp 12086 12098
imp 11778 12099
imp 2802 12100
all 12101
= 169 6127
imp 12103 89
all 12104
imp 12105 89
imp 12106 10715
all 12107
all 12108
s 1478
* 12110 5
s 12111
= 358 12112
imp 12113 89
all 12114
imp 12115 89
* 1 12112
+ 12117 127
= 17 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12116 12123
imp 12124 89
imp 12125 89
imp 12109 12126
imp 12127 89
imp 12128 89
imp 466 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 11160
imp 11791 12138
imp 2828 12139
all 12140
all 12141
spec 11197 231 11198
spec 12142 17 12143
spec 12102 11973 12144
spec 12051 5 12145
mp 1451 12146 11213
mp 430 12147 2753
* 112 935
s 12149
+ 12150 1
= 12151 10098
imp 12152 89
all 12153
imp 12154 89
+ 10103 12149
= 17 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12155 12161
imp 12162 89
imp 12163 89
imp 12009 12164
imp 12165 89
imp 12166 89
imp 466 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 10571 12175
imp 1005 10636
all 12177
all 12178
* 112 1416
s 12180
+ 12181 1
= 12182 1014
imp 12183 89
all 12184
imp 12185 89
+ 1019 12180
= 17 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12186 12192
imp 12193 89
imp 12194 89
imp 12179 12195
imp 12196 89
imp 12197 89
imp 466 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 10764 12206
all 12207
spec 1042 359 2753
spec 12208 112 12209
spec 12176 1 12210
mp 2292 12211 2753
mp 12006 12148 12212
mp 11056 12213 2753
mp 11960 11976 12214
intro 12215
mp 2300 12216 11226
intro 12217
mp 2296 12218 11234
intro 12219
mp 2303 12220 11242
intro 12221
mp 2292 12222 11250
intro 12223
mp 2306 12224 2753
mp 11829 2753 12225
intro 12226
gen 12227
mp 2308 11035 12228
intro 12229
dne 12230
intro 12231
intro 12232
intro 12233
intro 12234
intro 12235
gen 12236
gen 12237
gen 12238
gen 12239
gen 12240
mp 2335 11955 12241
intro 12242
= 313 5
imp 12244 89
all 12245
imp 12246 89
imp 192 121
imp 12247 12248
spec 2190 5 2753
spec 12249 1 12250
= 2244 127
imp 12252 89
all 12253
imp 12254 89
imp 8819 2265
all 12256
all 12257
= 1589 8824
imp 12259 89
all 12260
imp 12261 89
+ 8829 359
= 17 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12262 12268
imp 12269 89
imp 12270 89
imp 12258 12271
imp 12272 89
imp 12273 89
imp 466 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 2292 12247
imp 12282 12283
imp 12255 12284
= 2542 359
imp 12286 89
all 12287
imp 12288 89
imp 9687 10557
all 12290
all 12291
imp 12292 11134
imp 12293 89
imp 12294 89
imp 466 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 10571 2187
imp 12303 12304
imp 12289 12305
all 12306
= 2537 112
imp 12308 89
all 12309
imp 12310 89
imp 1473 10636
all 12312
all 12313
= 358 1480
imp 12315 89
all 12316
imp 12317 89
+ 1485 127
= 17 12319
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 12318 12324
imp 12325 89
imp 12326 89
imp 12314 12327
imp 12328 89
imp 12329 89
imp 466 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 1162 10636
all 12339
all 12340
imp 12341 1197
imp 12342 89
imp 12343 89
imp 466 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 2187
imp 12338 12353
imp 12311 12354
all 12355
all 12356
imp 10718 2207
imp 12358 89
imp 12359 89
imp 466 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 11159 2187
imp 12368 12369
imp 132 12370
all 12371
all 12372
all 12373
spec 2225 127 2753
spec 12374 112 12375
spec 12357 17 12376
spec 12307 5 12377
spec 12285 1 12378
mp 132 12379 2753
mp 2218 12380 2753
mp 2023 12381 2753
mp 2187 12251 12382
spec 6824 1 6825
imp 2292 223
mp 2230 11926 2753
spec 11925 17 12386
spec 12385 1 12387
mp 2023 12388 2753
mp 223 12384 12389
subst 1748 1 0 2753 7033
mp 2531 12390 12391
intro 12392
mp 192 12383 12393
intro 12394
intro 12395
intro 12396
intro 12397
gen 12398
gen 12399
gen 12400
gen 12401
gen 12402
mp 2239 12243 12403
intro 12404
imp 10689 89
all 12406
imp 10764 89
all 12408
imp 12409 89
spec 1047 359 2753
spec 12410 1 12411
= 9563 112
imp 12413 89
all 12414
imp 12415 89
* 359 1
= 12417 5
imp 12418 89
all 12419
imp 12420 89
imp 10560 12271
imp 12422 89
imp 12423 89
imp 466 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
* 750 112
s 12433
+ 12434 1
= 12435 8824
imp 12436 89
all 12437
imp 12438 89
+ 8829 12433
= 17 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12439 12445
imp 12446 89
imp 12447 89
imp 10560 12448
imp 12449 89
imp 12450 89
imp 466 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
s 4774
+ 12460 1
= 12461 9692
imp 12462 89
all 12463
imp 12464 89
+ 9697 4774
= 17 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12465 12471
imp 12472 89
imp 12473 89
imp 10639 12474
imp 12475 89
imp 12476 89
imp 466 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
= 395 1
imp 10650 12486
imp 12485 12487
imp 1473 10715
all 12489
all 12490
imp 12491 12327
imp 12492 89
imp 12493 89
imp 466 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12491 10141
imp 12503 89
imp 12504 89
imp 466 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 104
imp 12502 12514
all 12515
imp 11179 1233
imp 12517 89
imp 12518 89
imp 466 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 11190 104
imp 12527 12528
all 12529
all 12530
spec 1249 750 2753
spec 12531 127 12532
spec 12516 313 12533
spec 12488 17 12534
imp 749 10636
all 12536
all 12537
= 12461 10902
imp 12539 89
all 12540
imp 12541 89
+ 10907 4774
= 17 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 12542 12548
imp 12549 89
imp 12550 89
imp 12538 12551
imp 12552 89
imp 12553 89
imp 466 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
+ 1469 757
= 169 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 10636
all 12568
all 12569
* 757 112
s 12571
+ 12572 1
+ 935 359
s 12574
* 12575 5
s 12576
= 12573 12577
imp 12578 89
all 12579
imp 12580 89
* 1 12577
+ 12582 12571
= 17 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12581 12588
imp 12589 89
imp 12590 89
imp 12570 12591
imp 12592 89
imp 12593 89
imp 466 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12352 12602
+ 1390 750
= 169 12604
imp 12605 89
all 12606
imp 12607 89
imp 12608 10715
all 12609
all 12610
* 902 112
s 12612
+ 12613 1
+ 1416 127
s 12615
* 12616 5
s 12617
= 12614 12618
imp 12619 89
all 12620
imp 12621 89
* 1 12618
+ 12623 12612
= 17 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 12622 12629
imp 12630 89
imp 12631 89
imp 12611 12632
imp 12633 89
imp 12634 89
imp 466 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 10841 12643
all 12644
= 1477 9692
imp 12646 89
all 12647
imp 12648 89
+ 9697 750
= 17 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12649 12655
imp 12656 89
imp 12657 89
imp 12292 12658
imp 12659 89
imp 12660 89
imp 466 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12314 10141
imp 12670 89
imp 12671 89
imp 466 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 895 10792
all 12681
all 12682
imp 12683 989
imp 12684 89
imp 12685 89
imp 466 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
+ 1648 750
= 169 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 10792
all 12700
all 12701
+ 1469 127
s 12703
* 12704 5
s 12705
= 1291 12706
imp 12707 89
all 12708
imp 12709 89
* 1 12706
+ 12711 1289
= 17 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 12710 12717
imp 12718 89
imp 12719 89
imp 12702 12720
imp 12721 89
imp 12722 89
imp 466 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12694 12731
all 12732
all 12733
imp 12680 12734
* 5 1639
s 12736
+ 12737 1
= 12738 491
imp 12739 89
all 12740
imp 12741 89
+ 496 12736
= 127 12743
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
imp 12742 12748
imp 12749 89
imp 485 12750
imp 895 12751
all 12752
all 12753
imp 12754 989
imp 12755 89
imp 12756 89
imp 466 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 1285 12751
all 12766
all 12767
imp 12768 1309
imp 12769 89
imp 12770 89
imp 466 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12765 12779
all 12780
all 12781
imp 10841 12782
all 12783
spec 1326 750 2753
spec 12784 359 12785
spec 12735 112 12786
mp 12669 12787 2753
spec 12645 5 12788
spec 12603 1 12789
mp 10689 12790 2753
subst 12562 717 127 2753 12791
mp 12459 12535 12792
mp 12432 12793 2753
= 313 313
= 9563 395
imp 12796 89
spec 12797 1 2753
refl 313
law 12799
mp 12795 12798 12800
intro 12801
subst 12421 313 17 12794 12802
mp 12416 2753 12803
intro 12804
gen 12805
mp 12407 12412 12806
intro 12807
dne 12808
mp 533 2753 12809
intro 12810
gen 12811
mp 131 2753 12812
intro 12813
dne 12814
intro 12815
intro 12816
intro 12817
gen 12818
gen 12819
gen 12820
gen 12821
gen 12822
mp 2226 12405 12823
intro 12824
all 1342
imp 12826 89
= 113 148
imp 12828 89
all 12829
imp 12830 89
= 128 146
imp 12832 89
all 12833
imp 12834 89
imp 11289 848
imp 12835 12836
spec 10471 70 10472
spec 12837 5 12838
= 128 395
imp 12840 89
all 12841
imp 12842 89
imp 223 12843
spec 547 17 2753
spec 12844 1 12845
spec 7118 1 7119
mp 97 12847 7436
subst 191 0 1 2753 3839
mp 191 2753 12849
intro 12850
mp 6823 12848 12851
mp 223 12846 12852
mp 12831 12839 12853
= 148 1
imp 12855 11289
spec 110 70 2753
spec 12856 5 12857
mp 2184 12858 2753
mp 12827 12854 12859
intro 12860
mul0 17
law 12862
= 148 313
refl 70
law 12865
subst 12864 1 0 2753 12866
subst 12855 9441 0 12863 12867
= 1 148
subst 12869 70 5 2753 12866
subst 402 70 0 12868 12870
mp 269 2753 12871
intro 12872
mp 192 12861 12873
mp 117 2753 12874
intro 12875
gen 12876
mp 2186 2753 12877
intro 12878
dne 12879
intro 12880
intro 12881
gen 12882
gen 12883
mp 2191 12825 12884
intro 12885
= 51 51
imp 1689 12887
+ 1700 51
= 12889 51
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 2417 12894
imp 12895 89
imp 1695 12896
imp 12897 89
imp 12888 12898
imp 12899 89
imp 1689 2587
= 2655 51
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 2654 12906
imp 12907 89
imp 1695 12908
imp 12909 89
imp 12901 12910
imp 12911 89
imp 2181 104
imp 12912 12913
all 12914
imp 268 2587
= 1051 51
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 952 12921
imp 12922 89
imp 274 12923
imp 12924 89
imp 12916 12925
imp 12926 89
= 314 51
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 253 12932
imp 12933 89
imp 274 12934
imp 12935 89
imp 2605 12936
imp 12937 89
imp 12938 104
imp 12927 12939
all 12940
all 12941
spec 1067 51 2753
spec 12942 450 12943
spec 12915 1 12944
spec 12914 51 12945
mp 2181 12946 2753
* 450 0
+ 12948 51
= 12949 51
imp 12950 89
imp 2417 12951
imp 12952 89
+ 12948 1
= 12954 51
imp 12955 89
imp 1753 12956
imp 12957 89
imp 12958 2181
= 7444 51
imp 12960 89
imp 1753 12961
imp 12962 89
imp 12963 2181
all 12964
= 254 51
imp 12966 89
imp 253 12967
imp 12968 89
imp 12969 12938
all 12970
all 12971
spec 329 51 2753
spec 12972 450 12973
spec 12965 0 12974
spec 12959 51 12975
= 451 6
imp 12977 89
all 12978
imp 12979 89
imp 223 12980
spec 175 51 2753
spec 12981 51 12982
spec 92 51 2753
mp 6822 12983 12984
mp 2417 2753 12985
= 12949 1
+ 0 51
spec 3 51 2753
+ 1 51
= 12949 12990
= 12948 1
* 9910 0
mul0 9910
law 12994
* 1 0
= 12948 12996
refl 12948
law 12998
subst 12997 450 9910 9959 12999
subst 12992 12993 0 12995 13000
refl 12949
law 13002
subst 12991 12948 0 13001 13003
subst 12987 12988 51 12989 13004
mp 12950 12986 13005
intro 13006
mp 12953 12976 13007
mp 12900 12947 13008
intro 13009
gen 13010
mp 2183 12886 13011
intro 13012
imp 1899 89
spec 198 1 2753
mp 192 13015 2753
imp 2008 191
imp 1280 2031
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 274 13022
imp 2004 13023
imp 13024 89
imp 1069 13025
imp 13026 89
imp 13027 89
imp 13017 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 2248 191
imp 895 2265
all 13035
all 13036
imp 13037 989
imp 13038 89
imp 13039 89
imp 466 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
= 380 1088
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 552 13053
imp 13054 89
imp 13055 89
imp 13048 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 301 13061
imp 2243 13062
imp 13063 89
imp 297 13064
imp 13065 89
imp 13066 89
imp 13034 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
subst 331 5 193 2753 6776
= 2097 1088
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 2095 13078
imp 13079 89
imp 13080 89
imp 13048 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 2091 13086
imp 2243 13087
imp 13088 89
imp 2087 13089
imp 13090 89
imp 13091 89
imp 13034 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
spec 2123 17 2753
imp 1953 89
imp 848 89
imp 13100 278
spec 355 17 2753
spec 13101 51 13102
mp 13099 13103 2753
mp 1949 13098 13104
spec 13097 1 13105
subst 13072 193 5 13073 13106
mp 13033 2753 13107
intro 13108
gen 13109
mp 196 13016 13110
intro 13111
dne 13112
mp 2167 2753 13113
intro 13114
spec 2165 0 2753
imp 1953 1900
imp 470 1178
all 13118
all 13119
imp 13120 1119
imp 13121 89
imp 13122 89
imp 466 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 2063
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 223 13136
imp 1949 13137
imp 13138 89
imp 1902 13139
imp 13140 89
imp 13141 89
imp 13117 13142
imp 13143 89
spec 2160 5 2753
subst 13144 0 1 12391 13145
mp 1942 13116 13146
intro 13147
mp 2167 2753 13148
intro 13149
mp 192 13115 13150
intro 13151
dne 13152
mp 2167 2753 13153
intro 13154
imp 1953 13144
spec 2163 5 2753
spec 13156 1 13157
mp 1899 13158 2753
mp 1942 13116 13159
intro 13160
mp 2167 2753 13161
intro 13162
mp 13014 13155 13163
intro 13164
dne 13165
gen 13166
gen 13167
mp 2169 13013 13168
intro 13169
mp 1901 2753 9488
mp 1902 2753 9488
spec 181 51 2753
imp 121 2085
imp 1949 13174
imp 108 2085
imp 1906 13176
all 13177
spec 125 450 2753
spec 13178 5 13179
spec 13175 51 13180
mp 1906 13181 2753
mp 1899 13182 2753
mp 2412 13173 13183
intro 13184
dne 13185
intro 13186
intro 13187
mp 1936 13172 13188
intro 13189
mp 1939 13171 13190
intro 13191
intro 13192
gen 13193
gen 13194
mp 2164 13170 13195
intro 13196
mp 2129 2753 9488
mp 2130 2753 9488
spec 181 0 2753
= 2 0
imp 13201 89
all 13202
imp 13203 89
imp 97 223
imp 2134 13205
spec 11207 0 11208
spec 13206 0 13207
mp 2134 13208 2753
spec 92 0 2753
mp 13204 13209 13210
mp 2134 13200 13211
intro 13212
dne 13213
intro 13214
intro 13215
mp 2154 13199 13216
intro 13217
mp 2157 13198 13218
intro 13219
gen 13220
mp 2161 13197 13221
intro 13222
s 6
= 13224 0
imp 13225 191
= 219 489
imp 13227 89
all 13228
imp 13229 89
= 8 2096
imp 13231 89
all 13232
imp 13233 89
s 2096
+ 13235 1
= 13236 1969
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13234 13241
imp 13242 89
imp 13243 89
imp 1968 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13230 13249
imp 1949 13250
imp 13251 89
imp 13226 13252
imp 13253 89
imp 13254 89
imp 1954 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 2121 13260
all 13261
imp 1899 191
imp 8300 191
= 451 1921
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 2128 13269
imp 13270 89
imp 13271 89
imp 1000 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 6822 13277
imp 1906 13278
imp 13279 89
imp 13264 13280
imp 13281 89
imp 13282 89
imp 13263 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
ind 2121
imp 8300 1900
= 451 2139
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 2128 13295
imp 13296 89
imp 13297 89
imp 1130 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 6822 13303
imp 2085 13304
imp 13305 89
imp 13290 13306
imp 13307 89
imp 13308 89
imp 2129 13309
imp 13310 89
spec 13286 0 2753
spec 1944 1 2753
spec 1943 51 13313
mp 2085 13314 2753
mp 13311 13312 13315
intro 13316
mp 13288 13289 13317
= 489 0
imp 13319 191
= 219 2096
imp 13321 89
all 13322
imp 13323 89
= 8 1012
imp 13325 89
all 13326
imp 13327 89
s 1012
+ 13329 1
= 13330 486
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13328 13335
imp 13336 89
imp 13337 89
imp 1280 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13324 13343
imp 2004 13344
imp 13345 89
imp 13320 13346
imp 13347 89
imp 13348 89
imp 13017 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
= 219 231
imp 13355 89
all 13356
imp 13357 89
= 168 0
imp 13359 191
= 8 357
imp 13361 89
all 13362
imp 13363 89
+ 1012 1
= 13365 486
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13364 13370
imp 13371 89
imp 13372 89
imp 1280 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13358 13378
imp 2004 13379
imp 13380 89
imp 13360 13381
imp 13382 89
imp 13383 89
imp 13017 13384
imp 13385 89
imp 13386 13378
imp 13358 13387
imp 2004 13388
imp 13069 13061
imp 301 13390
imp 2243 13391
all 13392
spec 1995 17 2753
spec 13393 6 13394
spec 13389 1 13395
mp 1949 13396 2753
spec 229 5 2753
mp 2091 13397 13398
mp 2118 13399 2753
= 2096 0
imp 13401 191
= 219 1012
imp 13403 89
all 13404
imp 13405 89
s 360
= 8 13407
imp 13408 89
all 13409
imp 13410 89
s 13407
+ 13412 1
= 13413 1088
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13411 13418
imp 13419 89
imp 13420 89
imp 13048 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13406 13426
imp 2243 13427
imp 13428 89
imp 13402 13429
imp 13430 89
imp 13431 89
imp 13034 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 2008 2086
imp 13319 2086
= 169 3524
imp 13440 89
all 13441
imp 13442 89
imp 13443 1266
all 13444
all 13445
* 13407 5
s 13447
= 380 13448
imp 13449 89
all 13450
imp 13451 89
* 1 13448
+ 13453 112
= 17 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13452 13459
imp 13460 89
imp 13461 89
imp 13446 13462
imp 13463 89
imp 13464 89
imp 466 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 13338
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13324 13478
imp 2004 13479
imp 13480 89
imp 13439 13481
imp 13482 89
imp 13483 89
imp 13438 13484
imp 13485 89
spec 13435 6 2753
imp 2248 13359
imp 191 13359
= 380 10017
imp 13490 89
all 13491
imp 13492 89
+ 10022 112
= 17 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
imp 13501 89
imp 11979 13502
imp 13503 89
imp 13504 89
imp 466 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
= 169 1088
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 204 13518
imp 13519 89
imp 13520 89
imp 13513 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 223 13526
imp 2243 13527
imp 13528 89
imp 13489 13529
imp 13530 89
imp 13531 89
imp 13488 13532
imp 13533 89
+ 1969 1
= 13535 2096
imp 13536 89
all 13537
imp 13538 89
* 17 359
+ 13540 1
= 13541 5
imp 13542 89
all 13543
imp 13544 89
= 8 13540
imp 13546 89
all 13547
imp 13548 89
= 1969 1
imp 13549 13550
imp 13545 13551
spec 214 1209 2753
spec 13552 489 13553
= 13330 5
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13559 13328
spec 1999 489 2753
spec 13560 1209 13561
mp 13241 13562 2753
mp 13539 13554 13563
mp 2101 13564 2753
imp 1005 1178
all 13566
all 13567
* 112 750
s 13569
+ 13570 1
= 13571 1014
imp 13572 89
all 13573
imp 13574 89
+ 1019 13569
= 17 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13575 13581
imp 13582 89
imp 13583 89
imp 13568 13584
imp 13585 89
imp 13586 89
imp 466 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13473 13534
imp 2243 13596
imp 2546 269
imp 1162 10557
all 13599
all 13600
imp 13601 1197
imp 13602 89
imp 13603 89
imp 466 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
= 169 970
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 204 13617
imp 13618 89
imp 13619 89
imp 13612 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 223 13625
imp 10540 13626
imp 13627 89
imp 2055 13628
imp 13629 89
imp 13630 89
imp 13598 13631
imp 13632 89
imp 13048 13633
imp 10540 13634
all 13635
spec 2080 112 2753
spec 13636 6 13637
spec 13597 1209 13638
mp 2004 13639 2753
* 112 757
s 13641
+ 13642 1
= 13643 13448
imp 13644 89
all 13645
imp 13646 89
+ 13453 13641
= 17 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
imp 13655 89
imp 13446 13656
imp 13657 89
imp 13658 89
imp 466 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 2023 13667
imp 1005 2265
all 13669
all 13670
= 11982 1014
imp 13672 89
all 13673
imp 13674 89
+ 1019 11980
= 17 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
imp 13683 89
imp 13671 13684
imp 13685 89
imp 13686 89
imp 466 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13048 13695
all 13696
spec 1042 112 2753
spec 13697 5 13698
spec 13668 1 13699
mp 1968 13700 2753
mp 13595 13640 13701
subst 13534 1209 489 13565 13702
mp 13486 13487 13703
intro 13704
mp 13437 2753 13705
intro 13706
imp 13319 269
imp 2023 13338
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13324 13713
imp 2004 13714
imp 13715 89
imp 13708 13716
imp 13717 89
imp 13718 89
imp 2009 13719
imp 13720 89
spec 13435 5 2753
imp 13401 268
imp 2292 13421
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13406 13728
imp 2243 13729
imp 13730 89
imp 13723 13731
imp 13732 89
imp 13733 89
imp 2249 13734
imp 13735 89
imp 13334 13736
imp 13328 13737
imp 2023 13738
imp 13406 13739
imp 2243 13740
= 219 13407
imp 13742 89
all 13743
imp 13744 89
= 1012 0
imp 13746 269
= 8 10015
imp 13748 89
all 13749
imp 13750 89
s 10015
+ 13752 1
= 13753 970
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13751 13758
imp 13759 89
imp 13760 89
imp 13612 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13745 13766
imp 10540 13767
imp 13768 89
imp 13747 13769
imp 13770 89
imp 13771 89
imp 13598 13772
imp 13773 89
imp 13417 13774
imp 13411 13775
imp 13048 13776
imp 13745 13777
imp 10540 13778
all 13779
= 380 970
imp 13781 89
all 13782
imp 13783 89
imp 2541 269
= 358 1163
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 614 13790
imp 13791 89
imp 13792 89
imp 12352 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 274 13798
imp 10619 13799
imp 13800 89
imp 270 13801
imp 13802 89
imp 13803 89
imp 13785 13804
imp 13805 89
imp 13784 13806
imp 552 13807
imp 10689 13808
imp 274 13809
imp 10619 13810
all 13811
all 13812
spec 2052 112 2753
spec 13813 489 13814
spec 13780 5 13815
spec 13741 1 13816
mp 2004 13817 2753
spec 229 168 2753
mp 13324 13818 13819
mp 1968 13820 2753
= 380 2096
imp 13822 89
all 13823
imp 13824 89
= 25 357
imp 13826 89
all 13827
imp 13828 89
imp 2325 108
imp 13829 13830
spec 125 1 2753
spec 124 168 13832
spec 13831 489 13833
mp 2095 13834 2753
spec 102 168 2753
mp 13825 13835 13836
mp 13234 13821 13837
mp 13240 13838 2753
mp 13721 13722 13839
intro 13840
mp 13437 2753 13841
intro 13842
mp 13241 13707 13843
intro 13844
dne 13845
intro 13846
mp 2101 2753 2753
intro 13848
intro 13849
mp 2103 2753 13850
intro 13851
dne 13852
mp 2101 13847 13853
intro 13854
mp 2095 2753 2753
intro 13856
intro 13857
mp 2103 2753 13858
intro 13859
dne 13860
mp 2095 13855 13861
intro 13862
mp 2104 2753 2753
intro 13864
intro 13865
mp 2106 2753 13866
intro 13867
dne 13868
mp 2104 13863 13869
intro 13870
mp 1968 2753 2753
intro 13872
intro 13873
mp 2106 2753 13874
intro 13875
dne 13876
mp 1968 13871 13877
intro 13878
mp 2107 13879 2753
mp 13437 2753 13880
intro 13881
gen 13882
mp 2109 13400 13883
intro 13884
dne 13885
mp 13354 2753 13886
intro 13887
gen 13888
mp 2120 2753 13889
intro 13890
dne 13891
intro 13892
gen 13893
mp 13262 13318 13894
intro 13895
gen 13896
mp 2124 13223 13897
intro 13898
= 7 1921
imp 13900 89
all 13901
imp 13902 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 13906 89
imp 13907 89
imp 466 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
= 380 486
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 552 13921
imp 13922 89
imp 13923 89
imp 13916 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 301 13929
imp 2004 13930
imp 13931 89
imp 13905 13932
imp 13933 89
imp 13934 89
imp 13904 13935
imp 13936 89
imp 2059 13937
imp 204 13938
imp 1208 13939
imp 301 13940
imp 2004 13941
imp 2248 269
= 358 1088
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 614 13948
imp 13949 89
imp 13950 89
imp 10610 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 274 13956
imp 2243 13957
imp 13958 89
imp 270 13959
imp 13960 89
imp 13961 89
imp 13943 13962
imp 13963 89
imp 13920 13964
imp 552 13965
imp 1280 13966
imp 274 13967
imp 2243 13968
all 13969
= 358 970
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
imp 614 13975
imp 13976 89
imp 13977 89
imp 13612 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 274 13983
imp 10540 13984
imp 13985 89
imp 270 13986
imp 13987 89
imp 13988 89
imp 13598 13989
imp 13990 89
imp 13052 13991
imp 552 13992
imp 13048 13993
imp 274 13994
imp 10540 13995
all 13996
all 13997
spec 2052 17 2753
spec 13998 1 13999
spec 13970 5 14000
spec 13942 1 14001
mp 1949 14002 2753
imp 1208 223
imp 1280 223
all 14005
spec 1388 17 2753
spec 11204 17 11209
mp 1695 14008 11211
mp 1949 14009 2753
mp 274 14007 14010
spec 14006 5 14011
spec 14004 1 14012
mp 1000 14013 2753
mp 223 14003 14014
mp 1000 14015 2753
spec 92 1 2753
mp 92 14016 14017
+ 453 1
= 14019 1921
imp 14020 89
all 14021
imp 14022 89
= 7 453
imp 14024 89
all 14025
imp 14026 89
= 169 7786
imp 14028 89
all 14029
imp 14030 89
= 7787 5
imp 14032 89
all 14033
imp 14034 89
imp 14035 186
imp 14031 14036
* 1 17
s 55
spec 7431 14039 7432
spec 14037 14038 14040
= 193 14039
= 6 1
imp 14043 186
spec 110 193 2753
spec 14044 14039 14045
= 1 453
= 453 1
spec 15 1 2753
spec 14 51 14049
= 1 11639
= 11639 1
s 8640
= 11647 193
add0 1
law 14055
refl 14053
law 14057
subst 14054 8640 1 14056 14058
addS 1 0
law 14060
subst 14052 14053 193 14059 14061
refl 12990
law 14063
subst 14051 12990 193 14062 14064
= 453 193
spec 56 1 2753
refl 14039
law 14068
subst 14066 55 1 14067 14069
subst 14048 193 12990 14065 14070
subst 14048 12990 219 14050 14071
subst 14047 14039 219 14072 14069
subst 14043 12990 219 14050 14065
subst 14043 219 14039 14073 14074
mp 14042 14046 14075
mp 14027 14041 14076
= 1070 1921
imp 14078 89
all 14079
imp 14080 89
= 14019 148
imp 14082 89
all 14083
imp 14084 89
= 7787 146
imp 14086 89
all 14087
imp 14088 89
imp 11289 14035
imp 14089 14090
+ 7702 1
= 14092 17
imp 14093 89
all 14094
imp 14095 89
= 14092 5
imp 14097 89
all 14098
imp 14099 89
imp 108 14100
imp 14096 14101
all 14102
spec 125 14039 2753
spec 14103 70 14104
spec 14091 14038 14105
= 7787 395
imp 14107 89
all 14108
imp 14109 89
imp 108 14110
imp 301 14111
imp 2004 14112
= 7787 10343
imp 14114 89
all 14115
imp 14116 89
imp 108 14117
imp 301 14118
imp 2243 14119
all 14120
spec 7804 17 7805
spec 14121 1 14122
spec 14113 1 14123
mp 1949 14124 2753
mp 223 14125 14014
mp 92 14126 14017
mp 14085 14106 14127
= 70 14038
spec 12856 14038 12857
spec 11507 1 11508
mp 14129 14130 14131
mp 14081 14128 14132
mp 14023 14077 14133
mp 13903 14018 14134
intro 14135
intro 14136
gen 14137
gen 14138
gen 14139
mp 2081 13899 14140
intro 14141
imp 3357 2085
imp 2243 14143
spec 13178 112 13179
spec 14144 51 14145
mp 2004 14146 2753
mp 2008 14147 2753
mp 2412 13173 14148
intro 14149
dne 14150
intro 14151
mp 2009 2753 14152
= 113 0
imp 14154 89
all 14155
imp 14156 89
imp 848 223
imp 610 14158
spec 11207 17 11208
spec 14159 0 14160
mp 274 14161 2753
imp 1766 848
spec 110 17 2753
spec 14163 0 14164
mp 268 14165 2753
mp 14157 14162 14166
mp 2134 13200 14167
intro 14168
dne 14169
intro 14170
mp 270 2753 14171
spec 2034 1 2753
mp 552 2753 2753
mp 1973 14174 2753
intro 14175
mp 1976 13872 14176
intro 14177
mp 1979 14173 14178
intro 14179
intro 14180
intro 14181
mp 2038 14172 14182
intro 14183
mp 2041 14153 14184
intro 14185
intro 14186
intro 14187
intro 14188
intro 14189
intro 14190
gen 14191
gen 14192
gen 14193
gen 14194
mp 2053 14142 14195
intro 14196
mp 186 2753 11446
intro 14198
dne 14199
intro 14200
gen 14201
gen 14202
mp 2000 14197 14203
intro 14204
mp 1987 2753 2753
intro 14206
intro 14207
mp 1989 2753 14208
intro 14209
dne 14210
mp 1984 2753 2753
intro 14212
intro 14213
mp 1986 14211 14214
intro 14215
dne 14216
mp 1949 14217 2753
mp 301 14218 2753
intro 14219
intro 14220
intro 14221
gen 14222
gen 14223
gen 14224
mp 1996 14205 14225
intro 14226
imp 1106 509
imp 14228 89
imp 14229 89
imp 466 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
= 7 3631
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 223 14243
imp 14244 89
imp 14245 89
imp 14238 14246
imp 14247 89
spec 1932 51 2753
spec 520 5 2753
mp 14238 2753 14250
mp 223 2753 2753
spec 56 5 2753
refl 452
law 14254
subst 3632 452 5 14253 14255
subst 186 5 452 14256 2753
mp 14242 14252 14257
intro 14258
mp 14245 14251 14259
intro 14260
mp 14248 14249 14261
intro 14262
intro 14263
intro 14264
mp 1936 13172 14265
intro 14266
mp 1939 13171 14267
intro 14268
intro 14269
gen 14270
gen 14271
mp 1945 14227 14272
intro 14273
imp 1864 1103
all 14275
all 14276
imp 14277 1883
imp 14278 89
imp 14279 89
imp 466 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
* 112 127
s 14289
+ 14290 1
= 14291 1869
imp 14292 89
all 14293
imp 14294 89
+ 1874 14289
= 17 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
imp 14303 89
imp 14277 14304
imp 14305 89
imp 14306 89
imp 466 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 1130 14315
spec 1042 1 2753
spec 1041 0 14317
spec 14316 51 14318
spec 520 1 2753
mp 520 14319 14320
subst 14288 55 1 14067 14321
gen 14322
mp 1895 14274 14323
intro 14324
+ 2779 1390
= 169 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 1410
all 14331
all 14332
+ 3002 1416
s 14334
* 14335 5
s 14336
= 380 14337
imp 14338 89
all 14339
imp 14340 89
* 1 14337
+ 14342 112
= 17 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14341 14348
imp 14349 89
imp 14350 89
imp 14333 14351
imp 14352 89
imp 14353 89
imp 466 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
+ 1416 750
spec 8854 14365 8855
= 254 1639
imp 14367 89
imp 253 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 301 14373
imp 14374 89
imp 297 14375
imp 14376 89
imp 14377 89
all 14378
spec 2793 1 2794
+ 3921 1639
= 169 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 1410
all 14386
all 14387
+ 3862 1648
s 14389
* 14390 5
s 14391
= 380 14392
imp 14393 89
all 14394
imp 14395 89
* 1 14392
+ 14397 112
= 17 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14396 14403
imp 14404 89
imp 14405 89
imp 14388 14406
imp 14407 89
imp 14408 89
imp 466 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
spec 8854 1649 8855
= 254 3862
imp 14421 89
imp 253 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 301 14427
imp 14428 89
imp 297 14429
imp 14430 89
imp 14431 89
all 14432
= 254 3918
imp 14434 89
imp 253 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 301 14440
imp 14441 89
imp 297 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
spec 309 1639 2753
spec 14447 1 14448
= 1416 1
= 750 5
imp 1689 14451
= 3530 17
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 3529 14457
imp 14458 89
imp 1695 14459
imp 14460 89
imp 14452 14461
imp 14462 89
= 757 17
imp 1689 14464
= 1415 450
imp 14466 89
all 14467
imp 14468 89
+ 1700 902
= 14470 112
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 14469 14475
imp 14476 89
imp 1695 14477
imp 14478 89
imp 14465 14479
imp 14480 89
imp 9680 7253
imp 14481 14482
imp 4389 104
imp 2666 14484
all 14485
imp 268 4525
= 1051 359
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
imp 952 14492
imp 14493 89
imp 274 14494
imp 14495 89
imp 14487 14496
imp 14497 89
imp 268 7475
= 314 359
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 253 14504
imp 14505 89
imp 274 14506
imp 14507 89
imp 14499 14508
imp 14509 89
imp 14510 104
imp 14498 14511
all 14512
all 14513
spec 1067 5 2753
spec 14514 450 14515
spec 14486 750 14516
spec 14483 1 14517
imp 1689 7253
= 14470 5
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14469 14524
imp 14525 89
imp 1695 14526
imp 14527 89
imp 14519 14528
imp 14529 89
= 280 3918
imp 14531 89
imp 278 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 274 14537
imp 14538 89
imp 270 14539
imp 14540 89
+ 3869 3862
= 169 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 1410
all 14547
all 14548
s 14381
* 14550 5
s 14551
= 1589 14552
imp 14553 89
all 14554
imp 14555 89
* 1 14552
+ 14557 359
= 17 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14556 14563
imp 14564 89
imp 14565 89
imp 14549 14566
imp 14567 89
imp 14568 89
imp 466 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 2631 2797
* 935 902
+ 14579 1
= 14580 3002
imp 14581 89
imp 2832 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 2828 14587
imp 14588 89
imp 14578 14589
imp 14590 89
= 6128 9325
imp 14592 89
all 14593
imp 14594 89
+ 9330 1469
= 17 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14595 14601
imp 14602 89
imp 14603 89
imp 9323 14604
imp 14605 89
imp 14606 89
imp 466 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 3856 2956
* 2779 3002
+ 14617 1
= 14618 3918
imp 14619 89
imp 3866 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 3861 14625
imp 14626 89
imp 14616 14627
imp 14628 89
imp 3988 3003
* 3862 1639
+ 14631 1
= 14632 3921
imp 14633 89
imp 3997 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 3993 14639
imp 14640 89
imp 14630 14641
imp 14642 89
= 169 3918
imp 14644 89
all 14645
imp 14646 89
imp 14647 1410
all 14648
all 14649
+ 9089 1
* 6488 5
s 14652
= 14651 14653
imp 14654 89
all 14655
imp 14656 89
* 1 14653
+ 14658 1390
= 17 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
imp 14666 89
imp 14650 14667
imp 14668 89
imp 14669 89
imp 466 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 2850 2631
* 1416 935
+ 14680 1
= 14681 1639
imp 14682 89
imp 2859 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 2855 14688
imp 14689 89
imp 14679 14690
imp 14691 89
+ 3950 3918
= 169 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 1410
all 14698
all 14699
+ 3959 2779
s 14701
* 14702 5
s 14703
= 1477 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 750
= 17 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
imp 14717 89
imp 14700 14718
imp 14719 89
imp 14720 89
imp 466 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
= 396 3921
imp 14730 89
imp 394 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 610 14736
imp 14737 89
imp 4913 14738
imp 14739 89
= 902 1
imp 14740 14741
imp 14729 14742
imp 14692 14743
imp 14678 14744
imp 14643 14745
imp 3987 14746
imp 4095 3856
* 3918 2779
+ 14749 1
= 14750 3959
imp 14751 89
imp 4104 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 4100 14757
imp 14758 89
imp 14748 14759
imp 14760 89
= 169 3921
imp 14762 89
all 14763
imp 14764 89
imp 14765 1410
all 14766
all 14767
+ 9154 1
s 3862
* 14770 5
s 14771
= 14769 14772
imp 14773 89
all 14774
imp 14775 89
* 1 14772
+ 14777 1648
= 17 14778
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
imp 14776 14783
imp 14784 89
imp 14785 89
imp 14768 14786
imp 14787 89
imp 14788 89
imp 466 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 2877 2850
* 1469 1416
+ 14799 1
= 14800 2779
imp 14801 89
imp 2886 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 2882 14807
imp 14808 89
imp 14798 14809
imp 14810 89
+ 3884 3921
= 169 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 1410
all 14817
all 14818
s 14542
* 14820 5
s 14821
= 358 14822
imp 14823 89
all 14824
imp 14825 89
* 1 14822
+ 14827 127
= 17 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14826 14833
imp 14834 89
imp 14835 89
imp 14819 14836
imp 14837 89
imp 14838 89
imp 466 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
= 254 3959
imp 14848 89
imp 253 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 301 14854
imp 14855 89
imp 297 14856
imp 14857 89
= 935 1
imp 14858 14859
imp 14847 14860
imp 14811 14861
imp 14797 14862
imp 14761 14863
imp 4094 14864
all 14865
imp 4203 3988
* 3921 3862
+ 14868 1
= 14869 3869
imp 14870 89
imp 4212 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 4208 14876
imp 14877 89
imp 14867 14878
imp 14879 89
= 169 3959
imp 14881 89
all 14882
imp 14883 89
imp 14884 1410
all 14885
all 14886
* 3919 5
s 14888
= 5633 14889
imp 14890 89
all 14891
imp 14892 89
* 1 14889
+ 14894 3002
= 17 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14893 14900
imp 14901 89
imp 14902 89
imp 14887 14903
imp 14904 89
imp 14905 89
imp 466 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 3555 268
= 219 1390
imp 14916 89
all 14917
imp 14918 89
= 7 1648
imp 14920 89
all 14921
imp 14922 89
* 1390 112
+ 14924 1
= 14925 3862
imp 14926 89
imp 14923 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14919 14932
imp 14933 89
imp 14915 14934
imp 14935 89
+ 3899 3959
= 169 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 1410
all 14942
all 14943
s 14693
* 14945 5
s 14946
= 358 14947
imp 14948 89
all 14949
imp 14950 89
* 1 14947
+ 14952 127
= 17 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14951 14958
imp 14959 89
imp 14960 89
imp 14944 14961
imp 14962 89
imp 14963 89
imp 466 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
= 254 3869
imp 14973 89
imp 253 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 301 14979
imp 14980 89
imp 297 14981
imp 14982 89
imp 14983 402
imp 14972 14984
imp 14936 14985
imp 14914 14986
imp 14880 14987
imp 4202 14988
all 14989
all 14990
imp 4313 4095
* 3959 3918
+ 14993 1
= 14994 3950
imp 14995 89
imp 4322 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 4318 15001
imp 15002 89
imp 14992 15003
imp 15004 89
= 1477 3924
imp 15006 89
all 15007
imp 15008 89
+ 3929 750
= 17 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
imp 15017 89
imp 3917 15018
imp 15019 89
imp 15020 89
imp 466 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
= 1507 3918
imp 15030 89
imp 394 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 610 15036
imp 15037 89
imp 1506 15038
imp 15039 89
+ 4000 3869
= 169 15041
imp 15042 89
all 15043
imp 15044 89
imp 15045 1410
all 15046
all 15047
s 14812
* 15049 5
s 15050
= 358 15051
imp 15052 89
all 15053
imp 15054 89
* 1 15051
+ 15056 127
= 17 15057
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15055 15062
imp 15063 89
imp 15064 89
imp 15048 15065
imp 15066 89
imp 15067 89
imp 466 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
= 254 3950
imp 15077 89
imp 253 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 301 15083
imp 15084 89
imp 297 15085
imp 15086 89
imp 15087 402
imp 15076 15088
imp 15040 15089
imp 15029 15090
imp 15005 15091
imp 4312 15092
all 15093
all 15094
all 15095
= 4486 3884
imp 15097 89
imp 4469 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 4465 15103
imp 15104 89
imp 4484 15105
imp 15106 89
= 1477 3962
imp 15108 89
all 15109
imp 15110 89
+ 3967 750
= 17 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15111 15117
imp 15118 89
imp 15119 89
imp 3957 15120
imp 15121 89
imp 15122 89
imp 466 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
+ 4107 3950
= 169 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 1410
all 15137
all 15138
s 14937
* 15140 5
s 15141
= 358 15142
imp 15143 89
all 15144
imp 15145 89
* 1 15142
+ 15147 127
= 17 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 15146 15153
imp 15154 89
imp 15155 89
imp 15139 15156
imp 15157 89
imp 15158 89
imp 466 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
= 254 3884
imp 15168 89
imp 253 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 301 15174
imp 15175 89
imp 297 15176
imp 15177 89
imp 15178 402
imp 15167 15179
imp 1518 15180
imp 15131 15181
imp 15107 15182
imp 4459 15183
all 15184
all 15185
all 15186
all 15187
= 1415 4585
imp 15189 89
all 15190
imp 15191 89
+ 4590 902
= 17 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15192 15198
imp 15199 89
imp 15200 89
imp 4581 15201
imp 15202 89
imp 15203 89
imp 466 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
= 1457 3899
imp 15213 89
imp 1455 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 1451 15219
imp 15220 89
imp 1447 15221
imp 15222 89
= 1477 4069
imp 15224 89
all 15225
imp 15226 89
+ 4074 750
= 17 15228
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15227 15233
imp 15234 89
imp 15235 89
imp 4065 15236
imp 15237 89
imp 15238 89
imp 466 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
+ 4215 3884
= 169 15248
imp 15249 89
all 15250
imp 15251 89
imp 15252 1410
all 15253
all 15254
s 15041
* 15256 5
s 15257
= 358 15258
imp 15259 89
all 15260
imp 15261 89
* 1 15258
+ 15263 127
= 17 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15262 15269
imp 15270 89
imp 15271 89
imp 15255 15272
imp 15273 89
imp 15274 89
imp 466 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
= 254 3899
imp 15284 89
imp 253 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 301 15290
imp 15291 89
imp 297 15292
imp 15293 89
imp 15294 402
imp 15283 15295
imp 1518 15296
imp 15247 15297
imp 15223 15298
imp 15212 15299
all 15300
all 15301
all 15302
all 15303
all 15304
= 1415 4719
imp 15306 89
all 15307
imp 15308 89
+ 4724 902
= 17 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15309 15315
imp 15316 89
imp 15317 89
imp 4715 15318
imp 15319 89
imp 15320 89
imp 466 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
= 1457 4000
imp 15330 89
imp 1455 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 1451 15336
imp 15337 89
imp 1447 15338
imp 15339 89
+ 4325 1469
= 169 15341
imp 15342 89
all 15343
imp 15344 89
imp 15345 1410
all 15346
all 15347
+ 4107 935
s 15349
* 15350 5
s 15351
= 358 15352
imp 15353 89
all 15354
imp 15355 89
* 1 15352
+ 15357 127
= 17 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15356 15363
imp 15364 89
imp 15365 89
imp 15348 15366
imp 15367 89
imp 15368 89
imp 466 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
= 254 4000
imp 15378 89
imp 253 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 301 15384
imp 15385 89
imp 297 15386
imp 15387 89
imp 15388 402
imp 15377 15389
imp 1518 15390
imp 1505 15391
imp 15340 15392
imp 15329 15393
all 15394
all 15395
all 15396
all 15397
all 15398
all 15399
= 1457 4107
imp 15401 89
imp 1455 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 1451 15407
imp 15408 89
imp 1447 15409
imp 15410 89
= 254 4107
imp 15412 89
imp 253 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 301 15418
imp 15419 89
imp 297 15420
imp 15421 89
imp 15422 402
imp 1555 15423
imp 1518 15424
imp 1505 15425
imp 15411 15426
imp 1444 15427
all 15428
all 15429
all 15430
all 15431
all 15432
all 15433
all 15434
spec 1580 3862 2753
spec 15435 2779 15436
spec 15400 1390 15437
spec 15305 1639 15438
spec 15188 1648 15439
spec 15096 902 15440
spec 14991 757 15441
spec 14866 17 15442
spec 14747 5 15443
mp 3949 15444 2753
mp 14629 15445 2753
mp 14615 15446 2753
mp 14591 15447 2753
mp 14577 15448 2753
mp 14541 15449 2753
subst 14530 757 5 15450 2753
mp 14463 14518 15451
mp 1765 15452 2753
refl 750
law 15454
subst 2680 750 1 15453 15455
= 1457 3921
imp 15457 89
imp 1455 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 1451 15463
imp 15464 89
imp 1447 15465
imp 15466 89
= 1415 14552
imp 15468 89
all 15469
imp 15470 89
+ 14557 902
= 17 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15471 15477
imp 15478 89
imp 15479 89
imp 14549 15480
imp 15481 89
imp 15482 89
imp 466 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
= 4716 14704
imp 15492 89
all 15493
imp 15494 89
+ 14709 935
= 17 15496
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 15495 15501
imp 15502 89
imp 15503 89
imp 14700 15504
imp 15505 89
imp 15506 89
imp 466 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
= 4747 3959
imp 15516 89
imp 2764 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 2760 15522
imp 15523 89
imp 4745 15524
imp 15525 89
= 127 359
imp 1689 15527
= 3321 750
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 3309 15533
imp 15534 89
imp 1695 15535
imp 15536 89
imp 15528 15537
imp 15538 89
= 1507 3921
imp 15540 89
imp 394 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 610 15546
imp 15547 89
imp 1506 15548
imp 15549 89
imp 9680 7636
imp 15550 15551
imp 14729 15552
imp 15539 15553
imp 15526 15554
imp 15515 15555
= 9036 14822
imp 15557 89
all 15558
imp 15559 89
+ 14827 1416
= 17 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 15560 15566
imp 15567 89
imp 15568 89
imp 14819 15569
imp 15570 89
imp 15571 89
imp 466 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 2797 2547
* 902 757
+ 15582 1
= 15583 3869
imp 15584 89
imp 2806 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 2802 15590
imp 15591 89
imp 15581 15592
imp 15593 89
= 359 750
imp 1689 15595
= 3461 757
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 3460 15601
imp 15602 89
imp 1695 15603
imp 15604 89
imp 15596 15605
imp 15606 89
= 3525 14822
imp 15608 89
all 15609
imp 15610 89
+ 14827 757
= 17 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15611 15617
imp 15618 89
imp 15619 89
imp 14819 15620
imp 15621 89
imp 15622 89
imp 466 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
= 9719 3959
imp 15632 89
imp 9010 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 2230 15638
imp 15639 89
imp 2585 15640
imp 15641 89
imp 1765 7105
imp 15642 15643
imp 15631 15644
imp 15607 15645
imp 15594 15646
imp 15580 15647
all 15648
= 6128 14947
imp 15650 89
all 15651
imp 15652 89
+ 14952 1469
= 17 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15653 15659
imp 15660 89
imp 15661 89
imp 14944 15662
imp 15663 89
imp 15664 89
imp 466 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
= 14580 3950
imp 15674 89
imp 2832 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 2828 15680
imp 15681 89
imp 14578 15682
imp 15683 89
= 750 757
imp 1689 15685
= 3530 902
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 3529 15691
imp 15692 89
imp 1695 15693
imp 15694 89
imp 15686 15695
imp 15696 89
= 1589 14947
imp 15698 89
all 15699
imp 15700 89
+ 14952 359
= 17 15702
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 15701 15707
imp 15708 89
imp 15709 89
imp 14944 15710
imp 15711 89
imp 15712 89
imp 466 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
= 280 3869
imp 15722 89
imp 278 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 274 15728
imp 15729 89
imp 270 15730
imp 15731 89
imp 1765 7166
imp 15732 15733
imp 15721 15734
imp 15697 15735
imp 15684 15736
imp 15673 15737
all 15738
all 15739
= 14651 15051
imp 15741 89
all 15742
imp 15743 89
+ 15056 1390
= 17 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15752 89
imp 15048 15753
imp 15754 89
imp 15755 89
imp 466 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
= 14681 3884
imp 15765 89
imp 2859 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 2855 15771
imp 15772 89
imp 14679 15773
imp 15774 89
= 1589 15051
imp 15776 89
all 15777
imp 15778 89
+ 15056 359
= 17 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 15779 15785
imp 15786 89
imp 15787 89
imp 15048 15788
imp 15789 89
imp 15790 89
imp 466 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
= 280 3950
imp 15800 89
imp 278 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 274 15806
imp 15807 89
imp 270 15808
imp 15809 89
imp 15810 1767
imp 15799 15811
imp 3453 15812
imp 15775 15813
imp 15764 15814
all 15815
all 15816
all 15817
= 14769 15142
imp 15819 89
all 15820
imp 15821 89
+ 15147 1648
= 17 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15822 15828
imp 15829 89
imp 15830 89
imp 15139 15831
imp 15832 89
imp 15833 89
imp 466 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 2877 1446
* 1469 359
+ 15844 1
= 15845 3899
imp 15846 89
imp 2886 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 2882 15852
imp 15853 89
imp 15843 15854
imp 15855 89
= 1589 15142
imp 15857 89
all 15858
imp 15859 89
+ 15147 359
= 17 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15860 15866
imp 15867 89
imp 15868 89
imp 15139 15869
imp 15870 89
imp 15871 89
imp 466 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
= 280 3884
imp 15881 89
imp 278 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 274 15887
imp 15888 89
imp 270 15889
imp 15890 89
imp 15891 1767
imp 15880 15892
imp 1712 15893
imp 15856 15894
imp 15842 15895
all 15896
all 15897
all 15898
all 15899
= 1415 15258
imp 15901 89
all 15902
imp 15903 89
+ 15263 902
= 17 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15904 15910
imp 15911 89
imp 15912 89
imp 15255 15913
imp 15914 89
imp 15915 89
imp 466 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
= 1589 15258
imp 15925 89
all 15926
imp 15927 89
+ 15263 359
= 17 15929
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 15928 15934
imp 15935 89
imp 15936 89
imp 15255 15937
imp 15938 89
imp 15939 89
imp 466 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
= 280 3899
imp 15949 89
imp 278 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 274 15955
imp 15956 89
imp 270 15957
imp 15958 89
imp 15959 1767
imp 15948 15960
imp 1712 15961
imp 15340 15962
imp 15924 15963
all 15964
all 15965
all 15966
all 15967
all 15968
= 1415 15352
imp 15970 89
all 15971
imp 15972 89
+ 15357 902
= 17 15974
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 15973 15979
imp 15980 89
imp 15981 89
imp 15348 15982
imp 15983 89
imp 15984 89
imp 466 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
= 1589 15352
imp 15994 89
all 15995
imp 15996 89
+ 15357 359
= 17 15998
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 15997 16003
imp 16004 89
imp 16005 89
imp 15348 16006
imp 16007 89
imp 16008 89
imp 466 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
= 280 4000
imp 16018 89
imp 278 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 274 16024
imp 16025 89
imp 270 16026
imp 16027 89
imp 16028 1767
imp 16017 16029
imp 1712 16030
imp 15411 16031
imp 15993 16032
all 16033
all 16034
all 16035
all 16036
all 16037
all 16038
spec 16039 1390 2753
spec 15969 359 16040
spec 15900 127 16041
spec 15818 112 16042
spec 15740 17 16043
spec 15649 5 16044
spec 15556 1 16045
mp 15491 16046 2753
mp 15467 16047 2753
mp 1712 16048 2753
mp 14577 16049 2753
mp 14541 16050 2753
mp 1765 16051 2753
subst 7636 1 750 15456 16052
= 935 127
imp 1689 16054
= 9036 450
imp 16056 89
all 16057
imp 16058 89
+ 1700 1416
= 16060 359
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 16059 16065
imp 16066 89
imp 1695 16067
imp 16068 89
imp 16055 16069
imp 16070 89
= 1416 359
imp 1689 16072
= 6133 750
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 6132 16078
imp 16079 89
imp 1695 16080
imp 16081 89
imp 16073 16082
imp 16083 89
imp 2915 14450
imp 16084 16085
imp 5142 104
imp 3855 16087
all 16088
imp 268 6034
= 1051 902
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 952 16095
imp 16096 89
imp 274 16097
imp 16098 89
imp 16090 16099
imp 16100 89
imp 7569 104
imp 16101 16102
all 16103
all 16104
spec 1067 127 2753
spec 16105 450 16106
spec 16089 935 16107
spec 16086 112 16108
imp 1689 14450
= 6133 5
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 6132 16115
imp 16116 89
imp 1695 16117
imp 16118 89
imp 16110 16119
imp 16120 89
imp 3555 2877
* 1390 1469
+ 16123 1
= 16124 1639
imp 16125 89
imp 14923 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 14919 16131
imp 16132 89
imp 16122 16133
imp 16134 89
= 5633 9325
imp 16136 89
all 16137
imp 16138 89
+ 9330 3002
= 17 16140
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 16139 16145
imp 16146 89
imp 16147 89
imp 9323 16148
imp 16149 89
imp 16150 89
imp 466 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
= 6463 14653
imp 16160 89
all 16161
imp 16162 89
+ 14658 1639
= 17 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16163 16169
imp 16170 89
imp 16171 89
imp 14650 16172
imp 16173 89
imp 16174 89
imp 466 16175
imp 16176 89
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 3629 3555
= 219 1648
imp 16185 89
all 16186
imp 16187 89
= 7 3002
imp 16189 89
all 16190
imp 16191 89
* 1648 1390
+ 16193 1
= 16194 2779
imp 16195 89
imp 16192 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16188 16201
imp 16202 89
imp 16184 16203
imp 16204 89
= 2765 3959
imp 16206 89
imp 2764 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 2760 16212
imp 16213 89
imp 2756 16214
imp 16215 89
= 1469 1
imp 16216 16217
imp 15515 16218
imp 16205 16219
imp 16183 16220
imp 5677 16221
imp 3987 16222
= 6489 14772
imp 16224 89
all 16225
imp 16226 89
+ 14777 2779
= 17 16228
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 16227 16233
imp 16234 89
imp 16235 89
imp 14768 16236
imp 16237 89
imp 16238 89
imp 466 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 2956 3629
= 219 3002
imp 16249 89
all 16250
imp 16251 89
= 7 1639
imp 16253 89
all 16254
imp 16255 89
* 3002 1648
+ 16257 1
= 16258 3862
imp 16259 89
imp 16256 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16252 16265
imp 16266 89
imp 16248 16267
imp 16268 89
= 1390 1
imp 14983 16270
imp 14847 16271
imp 16269 16272
imp 16247 16273
imp 5711 16274
imp 4094 16275
all 16276
+ 14770 1
= 16278 14889
imp 16279 89
all 16280
imp 16281 89
+ 14894 3862
= 17 16283
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 16282 16288
imp 16289 89
imp 16290 89
imp 14887 16291
imp 16292 89
imp 16293 89
imp 466 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 3003 268
= 219 1639
imp 16304 89
all 16305
imp 16306 89
= 7 2779
imp 16308 89
all 16309
imp 16310 89
* 1639 112
+ 16312 1
= 16313 3918
imp 16314 89
imp 16311 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16307 16320
imp 16321 89
imp 16303 16322
imp 16323 89
imp 14972 15088
imp 16324 16325
imp 16302 16326
imp 5746 16327
imp 4202 16328
all 16329
all 16330
imp 4313 4203
* 3959 3921
+ 16333 1
= 16334 3884
imp 16335 89
imp 4322 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 4318 16341
imp 16342 89
imp 16332 16343
imp 16344 89
imp 15076 15179
imp 15550 16346
imp 15029 16347
imp 16345 16348
imp 4312 16349
all 16350
all 16351
all 16352
= 4486 3899
imp 16354 89
imp 4469 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 4465 16360
imp 16361 89
imp 4484 16362
imp 16363 89
imp 15167 15295
imp 1518 16365
imp 15131 16366
imp 16364 16367
imp 4459 16368
all 16369
all 16370
all 16371
all 16372
imp 15283 15389
imp 1518 16374
imp 15247 16375
imp 15340 16376
imp 15212 16377
all 16378
all 16379
all 16380
all 16381
all 16382
imp 15377 15423
imp 1518 16384
imp 1505 16385
imp 15411 16386
imp 15329 16387
all 16388
all 16389
all 16390
all 16391
all 16392
all 16393
= 1457 4215
imp 16395 89
imp 1455 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 1451 16401
imp 16402 89
imp 1447 16403
imp 16404 89
= 254 4215
imp 16406 89
imp 253 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 301 16412
imp 16413 89
imp 297 16414
imp 16415 89
imp 16416 402
imp 1555 16417
imp 1518 16418
imp 1505 16419
imp 16405 16420
imp 1444 16421
all 16422
all 16423
all 16424
all 16425
all 16426
all 16427
all 16428
spec 1580 3918 2753
spec 16429 2779 16430
spec 16394 1390 16431
spec 16383 1639 16432
spec 16373 3002 16433
spec 16353 1469 16434
spec 16331 1416 16435
spec 16277 359 16436
spec 16223 127 16437
mp 3949 16438 2753
mp 5663 16439 2753
mp 16159 16440 2753
mp 16135 16441 2753
mp 15491 16442 2753
mp 15467 16443 2753
subst 16121 1416 127 16444 2753
mp 16071 16109 16445
mp 1712 16446 2753
subst 14450 112 750 16053 16447
mp 2934 2753 16448
intro 16449
gen 16450
mp 8863 8865 16451
intro 16452
dne 16453
mp 2903 2753 16454
intro 16455
gen 16456
mp 14433 14449 16457
intro 16458
dne 16459
mp 2876 2753 16460
intro 16461
gen 16462
mp 14419 14420 16463
intro 16464
dne 16465
mp 2849 2753 16466
intro 16467
gen 16468
mp 8863 8865 16469
intro 16470
dne 16471
mp 2823 2753 16472
intro 16473
gen 16474
mp 14379 14380 16475
intro 16476
dne 16477
mp 2796 2753 16478
intro 16479
gen 16480
mp 14364 14366 16481
intro 16482
dne 16483
intro 16484
intro 16485
intro 16486
intro 16487
intro 16488
intro 16489
gen 16490
gen 16491
gen 16492
gen 16493
gen 16494
gen 16495
gen 16496
intro 16497
intro 16498
intro 16499
intro 16500
gen 16501
gen 16502
gen 16503
gen 16504
gen 16505
gen 16506
mp 1860 14325 16507
intro 16508
= 11516 935
imp 16510 89
imp 253 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 301 16516
imp 16517 89
imp 13905 16518
imp 16519 89
imp 268 1328
+ 14289 1
= 16522 1416
imp 16523 89
imp 278 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 274 16529
imp 16530 89
imp 16521 16531
imp 16532 89
= 1070 1416
imp 16534 89
imp 278 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 274 16540
imp 16541 89
imp 1069 16542
imp 16543 89
imp 16544 1766
imp 16533 16545
= 147 1469
imp 16547 89
imp 394 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 610 16553
imp 16554 89
imp 1329 16555
imp 16556 89
= 396 1469
imp 16558 89
imp 394 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 610 16564
imp 16565 89
imp 4913 16566
imp 16567 89
imp 16568 104
imp 16557 16569
all 16570
= 1070 1390
imp 16572 89
imp 278 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 274 16578
imp 16579 89
imp 1069 16580
imp 16581 89
imp 16582 104
imp 1747 16583
all 16584
all 16585
spec 1086 902 2753
spec 16586 5 16587
spec 16571 17 16588
spec 16546 1 16589
imp 191 1328
= 13535 1416
imp 16592 89
imp 336 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 223 16598
imp 16599 89
imp 16591 16600
imp 16601 89
* 902 750
s 16603
+ 16604 1
= 16605 1530
imp 16606 89
all 16607
imp 16608 89
+ 1535 16603
= 17 16610
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16609 16615
imp 16616 89
imp 16617 89
imp 1526 16618
imp 16619 89
imp 16620 89
imp 466 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
+ 1648 1390
= 169 16630
imp 16631 89
all 16632
imp 16633 89
imp 16634 1410
all 16635
all 16636
+ 1469 1416
s 16638
* 16639 5
s 16640
= 1589 16641
imp 16642 89
all 16643
imp 16644 89
* 1 16641
+ 16646 359
= 17 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16645 16652
imp 16653 89
imp 16654 89
imp 16637 16655
imp 16656 89
imp 16657 89
imp 466 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
= 380 16641
imp 16667 89
all 16668
imp 16669 89
+ 16646 112
= 17 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16670 16676
imp 16677 89
imp 16678 89
imp 16637 16679
imp 16680 89
imp 16681 89
imp 466 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 402
imp 16666 16691
+ 3002 1648
= 169 16693
imp 16694 89
all 16695
imp 16696 89
imp 16697 1410
all 16698
all 16699
s 1519
* 16701 5
s 16702
= 358 16703
imp 16704 89
all 16705
imp 16706 89
* 1 16703
+ 16708 127
= 17 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16707 16714
imp 16715 89
imp 16716 89
imp 16700 16717
imp 16718 89
imp 16719 89
imp 466 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
= 380 16703
imp 16729 89
all 16730
imp 16731 89
+ 16708 112
= 17 16733
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 16732 16738
imp 16739 89
imp 16740 89
imp 16700 16741
imp 16742 89
imp 16743 89
imp 466 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 104
imp 16728 16753
all 16754
+ 757 750
spec 6620 16756 6621
spec 16755 5 16757
spec 16692 1289 16758
mp 1555 16759 2753
= 380 1419
imp 16761 89
all 16762
imp 16763 89
+ 1424 112
= 17 16765
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
imp 16764 16770
imp 16771 89
imp 16772 89
imp 1413 16773
imp 16774 89
imp 16775 89
imp 466 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
* 935 112
s 16785
+ 16786 1
= 16787 16641
imp 16788 89
all 16789
imp 16790 89
+ 16646 16785
= 17 16792
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16791 16797
imp 16798 89
imp 16799 89
imp 16637 16800
imp 16801 89
imp 16802 89
imp 466 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16784 16811
+ 3002 750
= 169 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 1410
all 16818
all 16819
* 1416 112
s 16821
+ 16822 1
+ 1390 127
s 16824
* 16825 5
s 16826
= 16823 16827
imp 16828 89
all 16829
imp 16830 89
* 1 16827
+ 16832 16821
= 17 16833
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
imp 16831 16838
imp 16839 89
imp 16840 89
imp 16820 16841
imp 16842 89
imp 16843 89
imp 466 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 2431 16852
all 16853
= 380 8980
imp 16855 89
all 16856
imp 16857 89
+ 8985 112
= 17 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16858 16864
imp 16865 89
imp 16866 89
imp 8978 16867
imp 16868 89
imp 16869 89
imp 466 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
+ 1639 750
= 169 16879
imp 16880 89
all 16881
imp 16882 89
imp 16883 1410
all 16884
all 16885
+ 1648 127
s 16887
* 16888 5
s 16889
= 1291 16890
imp 16891 89
all 16892
imp 16893 89
* 1 16890
+ 16895 1289
= 17 16896
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 16894 16901
imp 16902 89
imp 16903 89
imp 16886 16904
imp 16905 89
imp 16906 89
imp 466 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 2431 16915
all 16916
all 16917
imp 16878 16918
imp 1285 1410
all 16920
all 16921
imp 16922 1309
imp 16923 89
imp 16924 89
imp 466 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 2431 16933
all 16934
all 16935
imp 2431 16936
all 16937
spec 1326 450 2753
spec 16938 757 16939
spec 16919 359 16940
mp 1444 16941 2753
spec 16854 750 16942
spec 16812 112 16943
mp 1505 16944 2753
mp 16629 16760 16945
subst 331 5 1289 16946 6776
= 4747 1416
imp 16948 89
imp 2764 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 2760 16954
imp 16955 89
imp 4745 16956
imp 16957 89
= 10344 750
imp 16959 89
imp 9010 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 2230 16965
imp 16966 89
imp 3479 16967
imp 16968 89
* 750 127
= 16970 0
imp 16971 191
= 219 4760
imp 16973 89
all 16974
imp 16975 89
= 7 16603
imp 16977 89
all 16978
imp 16979 89
* 4760 5
+ 16981 1
= 16982 1416
imp 16983 89
imp 16980 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16976 16989
imp 16990 89
imp 16972 16991
imp 16992 89
imp 16969 16993
imp 16958 16994
imp 2230 16995
imp 2760 16996
= 9063 1469
imp 16998 89
imp 2806 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 2802 17004
imp 17005 89
imp 9061 17006
imp 17007 89
* 750 5
+ 17009 1
= 17010 17
imp 17011 89
imp 1455 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 1451 17017
imp 17018 89
imp 9760 17019
imp 17020 89
= 4760 0
imp 17022 191
= 219 16603
imp 17024 89
all 17025
imp 17026 89
* 935 757
= 7 17028
imp 17029 89
all 17030
imp 17031 89
* 16603 5
+ 17033 1
= 17034 1469
imp 17035 89
imp 17032 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17027 17041
imp 17042 89
imp 17023 17043
imp 17044 89
imp 17021 17045
imp 17008 17046
imp 1451 17047
imp 2802 17048
all 17049
imp 2631 269
* 935 17
+ 17052 1
= 17053 1390
imp 17054 89
imp 2832 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 2828 17060
imp 17061 89
imp 17051 17062
imp 17063 89
= 9062 0
imp 17065 191
= 219 16785
imp 17067 89
all 17068
imp 17069 89
* 1416 127
= 7 17071
imp 17072 89
all 17073
imp 17074 89
* 16785 5
+ 17076 1
= 17077 1390
imp 17078 89
imp 17075 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17070 17084
imp 17085 89
imp 17066 17086
imp 17087 89
imp 1351 17088
imp 17064 17089
imp 274 17090
imp 2828 17091
all 17092
all 17093
= 147 1648
imp 17095 89
imp 394 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 610 17101
imp 17102 89
imp 1329 17103
imp 17104 89
= 1364 1648
imp 17106 89
imp 1362 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 1357 17112
imp 17113 89
imp 1353 17114
imp 17115 89
imp 1351 17116
imp 17105 17117
imp 274 17118
imp 610 17119
all 17120
all 17121
all 17122
spec 1383 902 2753
spec 17123 359 17124
spec 17094 112 17125
spec 17050 127 17126
spec 16997 17 17127
imp 16878 223
spec 10374 757 10376
spec 17129 359 17130
mp 1444 17131 2753
mp 1451 17128 17132
imp 16784 223
spec 10374 750 10376
spec 17134 112 17135
mp 1505 17136 2753
mp 610 17133 17137
mp 1468 17138 2753
mp 1518 17139 2753
subst 16602 1289 5 16947 17140
mp 16520 16590 17141
mp 1566 17142 2753
intro 17143
intro 17144
intro 17145
intro 17146
intro 17147
intro 17148
gen 17149
gen 17150
gen 17151
gen 17152
gen 17153
gen 17154
gen 17155
gen 17156
gen 17157
mp 1581 16509 17158
intro 17159
imp 1158 223
all 17161
imp 1386 17162
all 17163
imp 1130 223
all 17165
ind 1386
imp 1920 1131
spec 1133 5 2753
spec 17168 1 17169
mp 1130 17170 2753
subst 1748 1 51 17171 7033
subst 223 51 1 17172 12984
intro 17173
gen 17174
mp 17166 17167 17175
imp 13443 1178
all 17177
all 17178
imp 17179 13462
imp 17180 89
imp 17181 89
imp 466 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
* 1 127
= 5 17191
imp 17192 89
imp 13916 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17190 17198
imp 1005 1266
all 17200
all 17201
imp 17202 1147
imp 17203 89
imp 17204 89
imp 466 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
= 5 11973
imp 17214 89
imp 10610 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17213 17220
all 17221
spec 1219 17 2753
spec 17222 5 17223
spec 17199 1 17224
mp 1158 17225 2753
mp 1210 2753 2753
intro 17227
intro 17228
mp 1212 2753 17229
intro 17230
dne 17231
subst 331 5 1209 17232 6776
spec 528 1 2753
spec 527 112 17234
imp 13916 223
spec 17236 1 2753
mp 1208 2753 2753
intro 17238
intro 17239
mp 1212 2753 17240
intro 17241
dne 17242
mp 1208 17237 17243
mp 223 17235 17244
mp 610 17245 2753
subst 223 1209 5 17233 17246
mp 301 2753 17247
intro 17248
gen 17249
mp 1215 17226 17250
intro 17251
dne 17252
intro 17253
gen 17254
intro 17255
gen 17256
mp 17164 17176 17257
intro 17258
gen 17259
mp 1389 17160 17260
intro 17261
mp 1337 2753 2753
intro 17263
intro 17264
mp 1339 2753 17265
intro 17266
dne 17267
mp 610 17268 2753
= 385 0
imp 17270 269
= 219 1358
imp 17272 89
all 17273
imp 17274 89
= 7 1456
imp 17276 89
all 17277
imp 17278 89
* 1358 17
+ 17280 1
= 17281 750
imp 17282 89
imp 17279 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17275 17288
imp 17289 89
imp 17271 17290
imp 17291 89
= 147 112
imp 17293 89
imp 394 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 610 17299
imp 17300 89
imp 1329 17301
mp 17300 2753 2753
intro 17303
intro 17304
mp 17302 2753 17305
intro 17306
dne 17307
mp 610 17308 2753
= 1358 0
imp 17310 268
= 219 1456
imp 17312 89
all 17313
imp 17314 89
= 7 4746
imp 17316 89
all 17317
imp 17318 89
* 1456 112
+ 17320 1
= 17321 757
imp 17322 89
imp 17319 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17315 17328
imp 17329 89
imp 17311 17330
imp 17331 89
+ 17009 17
s 17333
+ 17334 1
= 17335 1456
imp 17336 89
all 17337
imp 17338 89
+ 12417 5
+ 17280 17340
= 17341 750
imp 17342 89
imp 17339 17343
imp 17344 89
= 1456 0
imp 17346 1328
= 219 4746
imp 17348 89
all 17349
imp 17350 89
= 7 15582
imp 17352 89
all 17353
imp 17354 89
* 4746 127
+ 17356 1
= 17357 902
imp 17358 89
imp 17355 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17351 17364
imp 17365 89
imp 17347 17366
imp 17367 89
imp 17325 17368
* 4746 5
+ 17370 1
= 17371 902
imp 17372 89
imp 17355 17373
imp 17374 89
= 4746 0
imp 17376 269
= 219 15582
imp 17378 89
all 17379
imp 17380 89
= 7 14579
imp 17382 89
all 17383
imp 17384 89
* 15582 17
+ 17386 1
= 17387 935
imp 17388 89
imp 17385 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17381 17394
imp 17395 89
imp 17377 17396
imp 17397 89
imp 17375 17398
all 17399
imp 1559 7603
all 17401
all 17402
spec 295 750 2753
spec 17403 1358 17404
spec 17400 17 17405
spec 17369 17340 17406
* 750 6
+ 17408 1
= 17409 1456
imp 17410 89
all 17411
imp 17412 89
= 17335 17408
imp 17414 89
all 17415
imp 17416 89
* 757 17
+ 17418 112
s 17419
+ 17420 1
* 757 168
= 17421 17422
imp 17423 89
all 17424
imp 17425 89
+ 17422 1
= 17427 5
imp 17428 89
all 17429
imp 17430 89
= 17421 5
imp 17432 89
all 17433
imp 17434 89
imp 17431 17435
imp 17426 17436
+ 12612 127
s 17438
+ 17439 1
= 17440 17
imp 17441 89
all 17442
imp 17443 89
= 17440 5
imp 17445 89
all 17446
imp 17447 89
imp 108 17448
imp 17444 17449
all 17450
* 359 193
s 17340
spec 125 17453 2753
spec 17451 17452 17454
spec 17437 1358 17455
+ 17009 168
+ 17457 1
= 17458 17408
imp 17459 89
all 17460
imp 17461 89
= 17335 17457
imp 17463 89
all 17464
imp 17465 89
+ 17418 231
= 17421 17467
imp 17468 89
all 17469
imp 17470 89
+ 17467 1
= 17472 5
imp 17473 89
all 17474
imp 17475 89
imp 17476 17435
imp 17471 17477
+ 12417 6
spec 17451 17479 17454
spec 17478 17452 17480
= 17453 17479
= 17334 1
imp 17483 17435
spec 110 17453 2753
spec 17484 17479 17485
+ 11973 5
+ 51 17487
= 1 17457
= 17457 1
+ 11973 9987
+ 1088 219
+ 51 11956
= 17492 17493
+ 11961 8
+ 5 11966
= 17495 17496
all 17497
spec 34 11973 2753
spec 17498 51 17499
spec 17494 5 17500
+ 11973 6
+ 1088 168
= 17503 11956
refl 17502
law 17505
subst 17504 6 9987 11662 17506
+ 1 168
= 17457 17508
* 750 1
* 1 750
= 17510 17511
spec 66 359 2753
spec 17512 1 17513
refl 17479
law 17515
subst 17509 12417 11973 17514 17516
subst 17490 17502 17491 17507 17517
subst 17490 17491 17488 17501 17518
subst 17489 17479 17488 17519 17516
+ 17487 51
+ 1088 17
+ 17522 51
= 17523 1
+ 11973 11639
+ 1088 11643
= 17526 11956
refl 17525
law 17528
subst 17527 11639 9987 11642 17529
+ 17522 1
+ 1088 25
= 17531 17532
+ 11961 5
+ 17534 1
= 17535 17495
all 17536
spec 23 11973 2753
spec 17537 5 17538
spec 17533 51 17539
subst 17524 17525 17491 17530 17540
subst 17524 17491 17488 17501 17541
s 17487
= 1 17523
+ 17487 0
s 17545
+ 17522 0
s 17547
= 17548 193
add0 17487
law 17550
refl 17546
law 17552
subst 17549 17545 17487 17551 17553
addS 17487 0
law 17555
subst 17524 17546 17543 17554 17556
refl 17521
law 17558
subst 17544 17521 17543 17557 17559
= 17334 193
= 17333 42
refl 17340
law 17563
subst 17562 12417 11973 17514 17564
refl 17453
law 17566
subst 17561 17340 17487 17565 17567
subst 17483 17543 17521 17560 17568
subst 17483 17521 17488 17542 17569
subst 17483 17488 17479 17520 17570
mp 17482 17486 17571
mp 17466 17481 17572
+ 17009 750
+ 17574 1
= 17575 17408
imp 17576 89
all 17577
imp 17578 89
= 17458 17574
imp 17580 89
all 17581
imp 17582 89
+ 17418 757
= 17472 17584
imp 17585 89
all 17586
imp 17587 89
+ 17584 1
= 17589 5
imp 17590 89
all 17591
imp 17592 89
imp 17593 17476
imp 17588 17594
+ 12612 357
+ 17596 1
= 17597 17
imp 17598 89
all 17599
imp 17600 89
= 17597 5
imp 17602 89
all 17603
imp 17604 89
imp 108 17605
imp 17601 17606
all 17607
+ 12417 359
spec 125 17479 2753
spec 17608 17609 17610
spec 17595 17452 17611
= 17010 17009
imp 17613 89
all 17614
imp 17615 89
+ 17418 1
= 17617 17418
imp 17618 89
all 17619
imp 17620 89
+ 17418 5
= 17472 17622
imp 17623 89
all 17624
imp 17625 89
imp 7428 17626
imp 17621 17627
+ 12612 1
= 17629 12612
imp 17630 89
all 17631
imp 17632 89
+ 12612 17
+ 17634 1
+ 12612 5
= 17635 17636
imp 17637 89
all 17638
imp 17639 89
imp 108 17640
imp 17633 17641
all 17642
* 935 127
+ 17644 1
= 17645 112
imp 17646 89
all 17647
imp 17648 89
+ 17644 17
+ 17650 1
= 17651 135
imp 17652 89
all 17653
imp 17654 89
imp 108 17655
imp 17649 17656
all 17657
all 17658
spec 144 12417 2753
spec 17659 12417 17660
spec 17643 6 17661
spec 17628 359 17662
spec 92 12417 2753
mp 17616 17663 17664
mp 895 17665 2753
mp 17583 17612 17666
= 17609 17452
= 17574 1
imp 17669 17593
spec 110 17609 2753
spec 17670 17452 17671
+ 11973 359
= 1 17408
= 17408 1
* 359 219
* 750 9987
= 17677 1
+ 359 11973
+ 1 750
= 2542 17680
spec 15 359 2753
spec 17681 11973 17682
+ 10432 12417
* 750 51
+ 17685 17009
= 17686 1
+ 359 12417
+ 750 17009
= 17689 2542
refl 17688
law 17691
subst 17690 12417 11973 17514 17692
+ 1 17009
= 17686 17694
spec 53 359 2753
refl 17684
law 17697
subst 17695 10432 359 17696 17698
subst 17687 17688 17679 17693 17699
* 750 219
+ 17685 17510
= 17701 17702
* 757 8
+ 2667 6744
= 17704 17705
all 17706
spec 74 359 2753
spec 17707 51 17708
spec 17703 1 17709
subst 17678 17684 17679 17700 17710
subst 17678 17679 17673 17683 17711
= 17408 17510
refl 17452
law 17714
subst 17713 193 219 14074 17715
subst 17675 17676 17673 17712 17716
subst 17674 17452 17673 17717 17715
= 17574 17680
refl 17609
law 17720
subst 17719 12417 11973 17514 17721
subst 17669 17673 17452 17718 17722
mp 17668 17672 17723
mp 17579 17667 17724
mp 17462 17573 17725
mp 17417 17456 17726
= 2542 750
imp 17728 89
all 17729
imp 17730 89
= 2537 757
imp 17732 89
all 17733
imp 17734 89
= 17427 2667
imp 17736 89
all 17737
imp 17738 89
imp 186 17739
imp 17735 17740
= 3044 902
imp 17742 89
all 17743
imp 17744 89
= 9063 2807
imp 17746 89
all 17747
imp 17748 89
imp 108 17749
imp 17745 17750
all 17751
= 3120 112
imp 17753 89
all 17754
imp 17755 89
= 17053 148
imp 17757 89
all 17758
imp 17759 89
imp 108 17760
imp 17756 17761
all 17762
all 17763
spec 157 359 2753
spec 17764 359 17765
spec 17752 193 17766
spec 17741 127 17767
spec 92 359 2753
mp 17731 17768 17769
mp 394 17770 2753
mp 17413 17727 17771
mp 17339 2753 17772
+ 17320 17333
= 17774 1
* 359 147
+ 17776 5
+ 1289 5
* 750 17778
+ 17779 17
= 17780 1
+ 17510 17
= 17780 17782
refl 17777
law 17784
subst 17783 147 112 2753 17785
subst 17781 17778 750 2753 17786
* 127 359
* 17 17788
+ 5 17789
+ 11973 17790
= 1 17780
+ 11973 17789
+ 17793 5
* 359 750
* 112 17795
+ 1088 17796
+ 17797 17
= 17798 1
+ 17789 5
+ 11973 17800
+ 17796 17
+ 1088 17802
= 17803 11956
+ 17796 1
+ 1 17796
= 17805 17806
spec 15 17789 2753
spec 17807 5 17808
refl 17801
law 17810
subst 17804 17800 17790 17809 17811
+ 17797 1
+ 1088 17805
= 17813 17814
spec 17537 17789 17538
spec 17815 5 17816
subst 17799 17801 17791 17812 17817
= 17780 42
= 17779 1
* 17 127
+ 1 17821
* 359 17822
+ 5 1009
* 750 17824
= 17825 1
* 359 17821
+ 12417 17827
* 750 1009
+ 17009 17829
= 17830 1
+ 11973 17827
+ 1088 17829
= 17833 11956
= 17829 1
* 17 1358
* 112 1456
= 17837 313
spec 17512 127 17513
refl 17836
law 17840
subst 17838 1358 17788 17839 17841
* 13540 127
* 13569 1
* 112 17510
= 17844 17845
* 395 1
* 127 59
= 17847 17848
all 17849
spec 86 17 2753
spec 17850 359 17851
spec 17846 127 17852
* 9718 127
* 12433 359
= 17855 11973
spec 17512 17 17513
refl 17854
law 17858
subst 17856 9718 13540 17857 17859
= 1 17855
* 12433 1
* 750 313
= 17862 17863
* 2667 1
* 757 59
= 17865 17866
all 17867
spec 86 359 2753
spec 17868 17 17869
spec 17864 127 17870
subst 17861 17854 17827 17871 17859
subst 17835 17854 17843 17860 17872
subst 17835 17843 17836 17853 17873
subst 17835 17836 17789 17842 17874
refl 17832
law 17876
subst 17834 17827 17789 17875 17877
+ 1 17829
= 17830 17879
refl 17828
law 17881
subst 17880 12417 11973 17514 17882
subst 17831 17832 17793 17878 17883
* 750 8
+ 17009 17510
= 17885 17886
spec 17707 1 17708
spec 17887 17821 17888
subst 17826 17828 17793 17884 17889
= 17779 17510
= 17778 1
+ 17821 1
+ 1009 1
+ 1 1009
= 17894 17895
spec 15 17821 2753
spec 17896 1 17897
= 17778 13
= 12417 11973
spec 66 127 2753
spec 17900 17 17901
refl 147
law 17903
subst 17899 146 17821 17902 17904
subst 17892 17893 17822 17898 17905
refl 17776
law 17907
subst 17891 147 17822 17906 17908
subst 17820 17823 17793 17890 17909
subst 17819 17776 17793 17910 17785
subst 17781 17794 17791 17818 17911
subst 17792 17777 17791 17912 17785
+ 17789 17487
+ 17796 17522
= 17915 1
+ 17796 11956
= 17917 17814
* 750 757
* 127 17919
+ 17920 8
+ 17920 1
+ 5 17922
= 17921 17923
all 17924
spec 34 17789 2753
spec 17925 11973 17926
spec 17918 5 17927
subst 17916 17801 17791 17812 17928
+ 17789 17340
+ 17796 17333
= 17931 17805
refl 17930
law 17933
subst 17932 17340 17487 17565 17934
+ 1 17333
= 17774 17936
= 17320 1
* 17788 17
* 17795 112
= 17940 1
* 127 13540
* 359 13569
= 17943 1
* 17821 359
* 1009 1
* 112 12417
= 17946 17947
spec 17850 127 17851
spec 17948 359 17949
* 146 359
* 1289 750
= 17952 17511
refl 17951
law 17954
subst 17953 146 17821 17902 17955
= 1 17952
* 1289 1
* 359 313
= 17958 17959
* 17009 1
* 750 59
= 17961 17962
all 17963
spec 86 127 2753
spec 17964 17 17965
spec 17960 359 17966
subst 17957 17951 17942 17967 17955
subst 17944 17951 17945 17956 17968
subst 17944 17945 17789 17950 17969
* 127 9718
* 359 12433
= 17972 12417
refl 17971
law 17974
subst 17973 9718 13540 17857 17975
* 17795 1
* 359 17510
= 17977 17978
spec 17964 359 17965
spec 17979 17 17980
subst 17941 17971 17942 17976 17981
subst 17941 17942 17789 17970 17982
= 17320 1209
refl 17280
law 17985
subst 17984 1358 17788 17839 17986
subst 17938 17939 17789 17983 17987
refl 17341
law 17989
subst 17937 17280 17789 17988 17990
subst 17775 17930 17914 17935 17991
subst 17775 17914 17791 17929 17992
subst 17775 17791 17777 17913 17993
subst 17775 17777 750 17787 17994
mp 17342 17773 17995
intro 17996
mp 17345 17407 17997
intro 17998
mp 17293 2753 2753
intro 18000
intro 18001
mp 17295 2753 18002
intro 18003
dne 18004
mp 17293 17999 18005
intro 18006
mp 394 2753 2753
intro 18008
intro 18009
mp 17295 2753 18010
intro 18011
dne 18012
mp 394 18007 18013
intro 18014
mp 17296 18015 2753
mp 17332 2753 18016
intro 18017
gen 18018
mp 17298 17309 18019
intro 18020
dne 18021
intro 18022
mp 1330 2753 2753
intro 18024
intro 18025
mp 1332 2753 18026
intro 18027
dne 18028
mp 1330 18023 18029
intro 18030
mp 1332 2753 18010
intro 18032
dne 18033
mp 394 18031 18034
intro 18035
mp 1333 18036 2753
mp 17292 2753 18037
intro 18038
gen 18039
mp 1335 17269 18040
intro 18041
dne 18042
intro 18043
intro 18044
intro 18045
intro 18046
gen 18047
gen 18048
gen 18049
gen 18050
gen 18051
mp 1384 17262 18052
intro 18053
+ 902 1001
= 169 18055
imp 18056 89
all 18057
imp 18058 89
imp 18059 1266
all 18060
all 18061
+ 750 357
s 18063
* 18064 5
s 18065
= 1291 18066
imp 18067 89
all 18068
imp 18069 89
* 1 18066
+ 18071 1289
= 17 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18070 18077
imp 18078 89
imp 18079 89
imp 18062 18080
imp 18081 89
imp 18082 89
imp 466 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 17213 18091
all 18092
imp 1322 18093
all 18094
+ 757 0
= 169 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 1178
all 18101
all 18102
s 385
+ 18104 1
s 8637
* 18106 5
s 18107
= 18105 18108
imp 18109 89
all 18110
imp 18111 89
* 1 18108
+ 18113 385
= 17 18114
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 18112 18119
imp 18120 89
imp 18121 89
imp 18103 18122
imp 18123 89
imp 18124 89
imp 466 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 13131 18133
all 18134
ind 1322
+ 902 0
= 169 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 1266
all 18142
all 18143
+ 750 0
s 18145
* 18146 5
s 18147
= 380 18148
imp 18149 89
all 18150
imp 18151 89
* 1 18148
+ 18153 112
= 17 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 18152 18159
imp 18160 89
imp 18161 89
imp 18144 18162
imp 18163 89
imp 18164 89
imp 466 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
= 1 69
= 70 17
imp 10880 1131
spec 1133 112 2753
spec 18176 1 18177
mp 13131 18178 2753
subst 1748 1 51 18179 7033
spec 53 5 2753
subst 18175 51 1 18180 18181
refl 59
law 18183
subst 18174 59 5 18182 18184
imp 749 1266
all 18186
all 18187
= 1589 10902
imp 18189 89
all 18190
imp 18191 89
+ 10907 359
= 17 18193
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 18192 18198
imp 18199 89
imp 18200 89
imp 18188 18201
imp 18202 89
imp 18203 89
imp 466 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
= 1 7721
add0 17
law 18214
refl 11648
law 18216
subst 18213 11648 17 18215 18217
subst 18212 17 11648 18218 2753
subst 18173 5 59 18185 18219
intro 18220
gen 18221
mp 18135 18136 18222
imp 13443 2265
all 18224
all 18225
imp 18226 13462
imp 18227 89
imp 18228 89
imp 466 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
= 5 17511
imp 18238 89
imp 12047 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18237 18244
imp 1005 10557
all 18246
all 18247
imp 18248 1147
imp 18249 89
imp 18250 89
imp 466 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
* 1 757
= 5 18260
imp 18261 89
imp 12352 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18259 18267
all 18268
spec 1219 127 2753
spec 18269 5 18270
spec 18245 1 18271
mp 17213 18272 2753
+ 935 3524
= 169 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 2265
all 18279
all 18280
s 16970
+ 18282 1
+ 757 360
s 18284
* 18285 5
s 18286
= 18283 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 16970
= 17 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
imp 18300 89
imp 18281 18301
imp 18302 89
imp 18303 89
imp 466 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
+ 1416 1414
= 169 18313
imp 18314 89
all 18315
imp 18316 89
imp 18317 10557
all 18318
all 18319
s 18055
* 18321 5
s 18322
= 380 18323
imp 18324 89
all 18325
imp 18326 89
* 1 18323
+ 18328 112
= 17 18329
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 18327 18334
imp 18335 89
imp 18336 89
imp 18320 18337
imp 18338 89
imp 18339 89
imp 466 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
* 313 359
* 395 750
= 18350 1
* 112 11973
* 127 1088
= 18353 9563
subst 331 5 11973 2753 6776
refl 18352
law 18356
subst 18354 11973 5 18355 18357
* 1 1009
= 1 18353
= 18353 1
* 1209 359
* 1969 1
* 5 9563
= 18363 18364
spec 86 1 2753
spec 85 112 18366
spec 18365 359 18367
= 18350 17511
= 9563 17191
spec 66 112 2753
spec 18370 1 18371
refl 18349
law 18373
subst 18369 313 1209 18372 18374
= 1 18350
* 10343 1
* 359 59
= 18377 18378
all 18379
spec 86 112 2753
spec 18380 1 18381
spec 17849 359 18382
subst 18376 18349 18352 18383 18374
subst 18361 18349 18362 18375 18384
subst 18361 18362 18359 18368 18385
subst 18360 18352 18359 18386 18357
subst 18351 18362 18359 18368 18375
subst 18351 18359 18352 18387 18388
subst 18351 18352 148 18358 18389
imp 749 10557
all 18391
all 18392
* 4774 935
s 18394
+ 18395 1
= 18396 10902
imp 18397 89
all 18398
imp 18399 89
+ 10907 18394
= 17 18401
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 18400 18406
imp 18407 89
imp 18408 89
imp 18393 18409
imp 18410 89
imp 18411 89
imp 466 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
+ 127 168
= 11715 1
+ 17 127
+ 51 18423
+ 359 231
= 1 18425
= 18425 1
+ 127 11613
+ 359 7710
= 18429 1
+ 51 133
+ 51 11714
= 18432 219
+ 1 359
= 2244 18434
spec 15 127 2753
spec 18435 17 18436
refl 18431
law 18438
subst 18433 133 18423 18437 18439
+ 359 219
+ 51 2244
= 18441 18442
+ 750 8
+ 5 2542
= 18444 18445
all 18446
spec 34 127 2753
spec 18447 51 18448
spec 18443 17 18449
subst 18430 18431 18424 18440 18450
= 18425 2244
= 231 1
spec 11618 51 11619
= 1 7713
= 7713 1
= 7722 193
refl 11649
law 18458
subst 18457 11648 17 18215 18459
addS 17 0
law 18461
subst 18456 11649 168 18460 18462
refl 11643
law 18464
subst 18455 11643 168 18463 18465
subst 18453 11643 11613 18454 18466
refl 18421
law 18468
subst 18452 168 11613 18467 18469
subst 18427 18428 18424 18451 18470
subst 18426 18421 18424 18471 18469
+ 18423 51
+ 112 359
+ 18474 51
= 18475 1
+ 51 127
+ 17 18477
+ 112 219
+ 51 113
= 18479 18480
+ 127 8
+ 5 128
= 18482 18483
all 18484
spec 34 17 2753
spec 18485 51 18486
spec 18481 127 18487
+ 17 7718
+ 359 51
+ 112 18490
= 18491 113
spec 18435 51 18436
refl 18489
law 18494
subst 18492 7718 18477 18493 18495
+ 18474 1
+ 112 2244
= 18497 18498
+ 11579 1
= 18500 18482
all 18501
spec 23 17 2753
spec 18502 127 18503
spec 18499 51 18504
subst 18476 18489 18478 18496 18505
subst 18476 18478 18424 18488 18506
s 18423
= 1 18475
+ 18423 0
s 18510
+ 18474 0
s 18512
= 18513 193
add0 18423
law 18515
refl 18511
law 18517
subst 18514 18510 18423 18516 18518
addS 18423 0
law 18520
subst 18476 18511 18508 18519 18521
refl 18473
law 18523
subst 18509 18473 18508 18522 18524
= 11715 193
refl 2351
law 18527
subst 18526 133 18423 18437 18528
subst 18422 18508 18473 18525 18529
subst 18422 18473 18424 18507 18530
subst 18422 18424 18421 18472 18531
+ 935 757
= 169 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 2265
all 18538
all 18539
+ 757 359
s 18541
* 18542 5
s 18543
= 12435 18544
imp 18545 89
all 18546
imp 18547 89
* 1 18544
+ 18549 12433
= 17 18550
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 18548 18555
imp 18556 89
imp 18557 89
imp 18540 18558
imp 18559 89
imp 18560 89
imp 466 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
+ 1416 902
= 169 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 10557
all 18575
all 18576
s 1281
* 18578 5
s 18579
= 380 18580
imp 18581 89
all 18582
imp 18583 89
* 1 18580
+ 18585 112
= 17 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18584 18591
imp 18592 89
imp 18593 89
imp 18577 18594
imp 18595 89
imp 18596 89
imp 466 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
s 18570
= 169 18606
imp 18607 89
all 18608
imp 18609 89
imp 18610 10557
all 18611
all 18612
s 18578
* 18614 5
s 18615
= 12151 18616
imp 18617 89
all 18618
imp 18619 89
* 1 18616
+ 18621 12149
= 17 18622
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 18620 18627
imp 18628 89
imp 18629 89
imp 18613 18630
imp 18631 89
imp 18632 89
imp 466 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18605 18641
spec 12208 133 12209
spec 18642 313 18643
= 12573 18580
imp 18645 89
all 18646
imp 18647 89
+ 18585 12571
= 17 18649
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18648 18654
imp 18655 89
imp 18656 89
imp 18577 18657
imp 18658 89
imp 18659 89
imp 466 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 12047 18668
spec 18669 1 2753
mp 10610 18670 2753
mp 18569 18644 18671
subst 18420 2351 18421 18532 18672
subst 18348 18349 148 18390 18673
intro 18674
mp 17214 2753 2753
intro 18676
intro 18677
mp 17216 2753 18678
intro 18679
dne 18680
mp 17214 18675 18681
intro 18682
mp 10610 2753 2753
intro 18684
intro 18685
mp 17216 2753 18686
intro 18687
dne 18688
mp 10610 18683 18689
intro 18690
mp 17217 18691 2753
mp 18312 2753 18692
intro 18693
gen 18694
mp 17219 18273 18695
intro 18696
dne 18697
intro 18698
gen 18699
intro 18700
gen 18701
mp 18095 18223 18702
intro 18703
gen 18704
gen 18705
gen 18706
mp 1327 18054 18707
intro 18708
= 358 13448
imp 18710 89
all 18711
imp 18712 89
+ 13453 127
= 17 18714
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
imp 18713 18719
imp 18720 89
imp 18721 89
imp 17179 18722
imp 18723 89
imp 18724 89
imp 466 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 17190 104
imp 18733 18734
all 18735
all 18736
imp 1248 18737
all 18738
= 358 453
imp 18740 89
all 18741
imp 18742 89
+ 458 127
= 17 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
imp 18751 89
imp 1909 18752
imp 18753 89
imp 18754 89
imp 466 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 1920 104
imp 18763 18764
all 18765
all 18766
ind 1248
imp 13131 1131
spec 1133 17 2753
spec 18769 1 18770
mp 1920 18771 2753
subst 1748 1 51 18772 7033
spec 18769 5 18770
mp 18763 18774 2753
subst 402 51 1 18773 18775
intro 18776
intro 18777
gen 18778
gen 18779
mp 18767 18768 18780
= 17 17191
imp 18782 89
imp 13916 18783
imp 18784 89
imp 18785 89
all 18786
imp 10008 1266
all 18788
all 18789
imp 18790 13502
imp 18791 89
imp 18792 89
imp 466 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 12258 8838
imp 18802 89
imp 18803 89
imp 466 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 17215
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18801 18817
imp 13671 1147
imp 18819 89
imp 18820 89
imp 466 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 13612 18239
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18829 18834
all 18835
spec 1219 112 2753
spec 18836 17 18837
spec 18818 5 18838
mp 18733 18839 2753
= 17 11973
imp 18841 89
imp 18812 18842
imp 18843 89
imp 18844 89
all 18845
= 358 10017
imp 18847 89
all 18848
imp 18849 89
+ 10022 127
= 17 18851
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
imp 18850 18856
imp 18857 89
imp 18858 89
imp 18790 18859
imp 18860 89
imp 18861 89
imp 466 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 10092 2265
all 18871
all 18872
imp 18873 10112
imp 18874 89
imp 18875 89
imp 466 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 12292 10060
imp 18885 89
imp 18886 89
imp 466 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 18895 18239
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18884 18900
spec 18269 112 18270
spec 18901 5 18902
mp 18870 18903 2753
* 17 750
= 18905 1
mp 18841 2753 2753
intro 18907
intro 18908
mp 18843 2753 18909
intro 18910
dne 18911
subst 311 17 11973 18912 6747
= 18905 17511
imp 12258 11098
imp 18915 89
imp 18916 89
imp 466 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
= 1589 9692
imp 18926 89
all 18927
imp 18928 89
+ 9697 359
= 17 18930
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
imp 18929 18935
imp 18936 89
imp 18937 89
imp 12292 18938
imp 18939 89
imp 18940 89
imp 466 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18895 402
imp 18949 18950
imp 12680 104
imp 12338 18952
all 18953
spec 18954 5 2753
spec 18951 1 18955
= 112 486
imp 18957 89
imp 18925 18958
mp 18925 2753 2753
intro 18960
intro 18961
mp 18959 2753 18962
intro 18963
dne 18964
mp 18925 18956 18965
mp 18812 2753 2753
intro 18967
intro 18968
mp 18843 2753 18969
intro 18970
dne 18971
mp 18812 18966 18972
refl 486
law 18974
subst 18914 5 1 18973 18975
subst 18906 11973 17 18913 18976
mp 18957 2753 2753
intro 18978
intro 18979
mp 18959 2753 18980
intro 18981
dne 18982
subst 7636 486 17 18977 18983
mp 7474 2753 18984
intro 18985
gen 18986
mp 18846 18904 18987
intro 18988
dne 18989
mp 37 2753 18990
intro 18991
gen 18992
mp 18787 18840 18993
intro 18994
dne 18995
intro 18996
intro 18997
gen 18998
gen 18999
intro 19000
gen 19001
mp 18739 18781 19002
gen 19003
mp 1250 18709 19004
intro 19005
imp 18787 89
= 112 11973
imp 19008 89
imp 18812 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
* 360 17
s 19015
= 7 19016
imp 19017 89
all 19018
imp 19019 89
* 1 19016
+ 19021 5
= 112 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19020 19027
imp 19028 89
imp 19029 89
all 19030
= 359 478
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 476 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
all 19041
spec 589 5 2753
spec 19042 1 19043
spec 587 112 19044
= 127 17511
imp 19046 89
imp 18895 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
spec 19050 1 2753
= 127 459
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 457 19058
imp 19059 89
= 750 478
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
imp 476 19065
imp 19066 89
= 750 1258
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
imp 1257 19072
imp 19073 89
imp 19067 19074
imp 1585 19075
all 19076
all 19077
= 169 1591
imp 19079 89
all 19080
imp 19081 89
+ 1596 17
= 127 19083
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
imp 19082 19088
imp 19089 89
imp 19090 89
imp 19078 19091
imp 19092 89
imp 19093 89
imp 19060 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
spec 18810 17 2753
= 451 7786
imp 19101 89
all 19102
imp 19103 89
* 1 7786
+ 19105 51
= 112 19106
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
imp 19104 19111
imp 19112 89
* 489 127
s 19114
= 1165 19115
imp 19116 89
all 19117
imp 19118 89
* 1 19115
+ 19120 1163
= 359 19121
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 19119 19126
imp 19127 89
imp 959 19128
imp 1162 19129
all 19130
all 19131
imp 19132 19030
imp 19133 89
imp 19134 89
imp 19113 19135
imp 19136 89
spec 19097 5 2753
mp 19113 2753 2753
= 380 1414
imp 19140 89
all 19141
imp 19142 89
= 7 630
imp 19144 89
all 19145
imp 19146 89
* 1 630
+ 19148 5
= 750 19149
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 19147 19154
imp 19155 89
* 2096 359
s 19157
= 1253 19158
imp 19159 89
all 19160
imp 19161 89
* 1 19158
+ 19163 1251
= 750 19164
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
imp 19162 19169
imp 19170 89
imp 19156 19171
imp 19143 19172
* 489 750
s 19174
= 2252 19175
imp 19176 89
all 19177
imp 19178 89
* 1 19175
+ 19180 2250
= 757 19181
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 19179 19186
imp 19187 89
imp 766 19188
imp 10092 19189
all 19190
spec 19191 5 2753
spec 19173 1 19192
= 2537 3524
imp 19194 89
all 19195
imp 19196 89
= 380 902
imp 19198 89
all 19199
imp 19200 89
imp 7248 7428
imp 19201 19202
= 358 17
imp 19204 89
all 19205
imp 19206 89
imp 108 2325
imp 19207 19208
all 19209
spec 125 6 2753
spec 19210 750 19211
spec 19203 1001 19212
mp 1162 19213 2753
spec 102 750 2753
mp 19197 19214 19215
mp 13443 19193 19216
mp 959 19217 2753
intro 19218
intro 19219
gen 19220
gen 19221
mp 19132 2753 19222
mp 19029 19223 2753
intro 19224
mp 19134 19139 19225
intro 19226
mp 19137 19138 19227
intro 19228
mp 19099 19100 19229
intro 19230
mp 18812 2753 19231
* 13407 17
s 19233
= 1090 19234
imp 19235 89
all 19236
imp 19237 89
* 1 19234
+ 19239 1088
= 112 19240
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
imp 19238 19245
imp 19246 89
= 358 19234
imp 19248 89
all 19249
imp 19250 89
+ 19239 127
= 112 19252
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
imp 19251 19257
imp 19258 89
* 10015 112
s 19260
= 1589 19261
imp 19262 89
all 19263
imp 19264 89
* 1 19261
+ 19266 359
= 127 19267
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 19265 19272
imp 19273 89
= 7 19261
imp 19275 89
all 19276
imp 19277 89
+ 19266 5
= 127 19279
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 19278 19284
imp 19285 89
imp 19286 7636
imp 19274 19287
* 10096 127
s 19289
= 169 19290
imp 19291 89
all 19292
imp 19293 89
* 1 19290
+ 19295 17
= 359 19296
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 19294 19301
imp 19302 89
= 7 19290
imp 19304 89
all 19305
imp 19306 89
+ 19295 5
= 359 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 19307 19313
imp 19314 89
imp 19315 104
imp 19303 19316
all 19317
= 169 630
imp 19319 89
all 19320
imp 19321 89
+ 19148 17
= 750 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 19322 19328
imp 19329 89
imp 19156 104
imp 19330 19331
all 19332
all 19333
= 757 704
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 702 19339
imp 19340 89
= 757 830
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 829 19346
imp 19347 89
imp 19348 104
imp 19341 19349
all 19350
all 19351
all 19352
spec 843 17 2753
spec 19353 5 19354
spec 19334 357 19355
spec 19318 112 19356
spec 19288 11973 19357
mp 19259 19358 2753
= 1477 1001
imp 19360 89
all 19361
imp 19362 89
* 1001 112
s 19364
= 7 19365
imp 19366 89
all 19367
imp 19368 89
* 1 19365
+ 19370 5
= 127 19371
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 19369 19376
imp 19377 89
= 972 19261
imp 19379 89
all 19380
imp 19381 89
+ 19266 970
= 127 19383
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
imp 19382 19388
imp 19389 89
imp 19378 19390
imp 19363 19391
imp 13443 19129
all 19393
spec 19394 127 2753
spec 19392 1 19395
spec 92 357 2753
mp 10088 19396 19397
mp 19029 19398 2753
mp 19247 19359 19399
mp 19008 19232 19400
intro 19401
mp 19011 19053 19402
intro 19403
mp 19052 2753 19404
intro 19405
gen 19406
mp 19031 19045 19407
intro 19408
dne 19409
intro 19410
mp 1146 2753 2753
intro 19412
intro 19413
mp 1148 2753 19414
intro 19415
dne 19416
mp 1146 19411 19417
intro 19418
mp 1008 2753 2753
intro 19420
intro 19421
mp 1148 2753 19422
intro 19423
dne 19424
mp 1008 19419 19425
intro 19426
mp 1149 2753 2753
intro 19428
intro 19429
mp 1151 2753 19430
intro 19431
dne 19432
mp 1149 19427 19433
intro 19434
mp 466 2753 2753
intro 19436
intro 19437
mp 1151 2753 19438
intro 19439
dne 19440
mp 466 19435 19441
intro 19442
mp 1152 19443 2753
mp 19014 2753 19444
intro 19445
gen 19446
mp 1154 2753 19447
intro 19448
dne 19449
mp 19007 2753 19450
intro 19451
gen 19452
mp 1157 2753 19453
intro 19454
dne 19455
intro 19456
gen 19457
gen 19458
gen 19459
mp 1220 19006 19460
intro 19461
= 358 7786
imp 19463 89
all 19464
imp 19465 89
+ 19105 127
= 112 19467
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
imp 19466 19472
imp 19473 89
= 7 7786
imp 19475 89
all 19476
imp 19477 89
+ 19105 5
= 112 19479
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 19478 19484
imp 19485 89
imp 19486 1766
imp 19474 19487
= 169 7702
imp 19489 89
all 19490
imp 19491 89
* 1 7702
+ 19493 17
= 127 19494
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
imp 19492 19499
imp 19500 89
= 7 7702
imp 19502 89
all 19503
imp 19504 89
+ 19493 5
= 127 19506
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
imp 19505 19511
imp 19512 89
imp 19513 104
imp 19501 19514
all 19515
= 750 704
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
imp 702 19521
imp 19522 89
= 750 830
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 829 19528
imp 19529 89
imp 19530 104
imp 19523 19531
all 19532
all 19533
all 19534
spec 843 5 2753
spec 19535 1 19536
spec 841 0 19537
spec 19516 17 19538
spec 19488 51 19539
mp 1118 19540 2753
mp 466 19541 2753
intro 19542
mp 1118 2753 2753
intro 19544
intro 19545
mp 1120 2753 19546
intro 19547
dne 19548
mp 1118 19543 19549
intro 19550
mp 1106 2753 2753
intro 19552
intro 19553
mp 1120 2753 19554
intro 19555
dne 19556
mp 1106 19551 19557
intro 19558
mp 1121 2753 2753
intro 19560
intro 19561
mp 1123 2753 19562
intro 19563
dne 19564
mp 1121 19559 19565
intro 19566
mp 1123 2753 19438
intro 19568
dne 19569
mp 466 19567 19570
intro 19571
mp 1124 19572 2753
mp 2570 2753 19573
intro 19574
gen 19575
mp 1126 2753 19576
intro 19577
dne 19578
mp 2587 2753 19579
intro 19580
gen 19581
mp 1129 2753 19582
intro 19583
dne 19584
intro 19585
gen 19586
gen 19587
mp 1134 19462 19588
intro 19589
imp 268 89
mp 288 2753 2753
intro 19592
intro 19593
mp 290 2753 19594
intro 19595
dne 19596
= 0 17
imp 19598 89
= 2 112
imp 19600 89
all 19601
imp 19602 89
spec 7118 17 7119
spec 97 17 2753
mp 19603 19604 19605
subst 191 0 17 2753 3839
mp 268 2753 19607
intro 19608
mp 19599 19606 19609
mp 274 19597 19610
mp 610 17268 7823
imp 7474 187
+ 385 5
= 19614 359
imp 19615 89
imp 749 19616
imp 19617 89
= 380 750
imp 19619 89
all 19620
imp 19621 89
+ 1358 17
= 19623 750
imp 19624 89
imp 19622 19625
imp 19626 89
= 11292 750
imp 19628 89
imp 9010 19629
imp 19630 89
imp 7507 403
imp 19632 89
imp 19631 19633
imp 19627 19634
= 358 757
imp 19636 89
all 19637
imp 19638 89
+ 1456 112
= 19640 757
imp 19641 89
imp 19639 19642
imp 19643 89
= 17010 757
imp 19645 89
imp 1455 19646
imp 19647 89
= 359 5
imp 1766 89
imp 19649 19650
imp 19651 89
imp 19648 19652
imp 19644 19653
all 19654
+ 4746 17
= 19656 902
imp 19657 89
imp 19201 19658
imp 19659 89
= 2765 902
imp 19661 89
imp 2764 19662
imp 19663 89
imp 14451 403
imp 19665 89
imp 19664 19666
imp 19660 19667
all 19668
all 19669
= 380 935
imp 19671 89
all 19672
imp 19673 89
= 17634 935
imp 19675 89
imp 19674 19676
imp 19677 89
= 2808 935
imp 19679 89
imp 2806 19680
imp 19681 89
imp 19682 405
imp 19678 19683
all 19684
all 19685
all 19686
= 386 1416
imp 19688 89
imp 384 19689
imp 19690 89
= 396 1416
imp 19692 89
imp 394 19693
imp 19694 89
imp 19695 405
imp 19691 19696
all 19697
all 19698
all 19699
all 19700
spec 412 359 2753
spec 19701 127 19702
spec 19687 112 19703
spec 19670 5 19704
spec 19655 17 19705
spec 19635 1 19706
mp 19618 19707 2753
mp 1333 19708 2753
mp 7474 2753 2753
intro 19710
intro 19711
mp 19613 19709 19712
intro 19713
dne 19714
intro 19715
mp 1330 19716 18029
intro 19717
mp 394 19718 18034
intro 19719
mp 1333 19720 2753
mp 7474 2753 19721
intro 19722
gen 19723
mp 1335 19612 19724
intro 19725
dne 19726
intro 19727
mp 281 2753 2753
intro 19729
intro 19730
mp 283 2753 19731
intro 19732
dne 19733
mp 281 19728 19734
intro 19735
mp 278 2753 2753
intro 19737
intro 19738
mp 283 2753 19739
intro 19740
dne 19741
mp 278 19736 19742
intro 19743
mp 284 19744 2753
mp 37 2753 19745
intro 19746
gen 19747
mp 286 19611 19748
intro 19749
dne 19750
mp 104 2753 19751
intro 19752
mp 1069 2753 2753
intro 19754
intro 19755
mp 1080 2753 19756
intro 19757
dne 19758
mp 268 19759 2753
subst 1748 1 0 19760 7033
mp 270 2753 2753
intro 19762
intro 19763
mp 290 2753 19764
intro 19765
dne 19766
mp 268 19767 2753
subst 402 0 1 19761 19768
mp 104 2753 19769
intro 19770
mp 19591 19753 19771
intro 19772
dne 19773
intro 19774
intro 19775
gen 19776
gen 19777
gen 19778
gen 19779
mp 1087 19590 19780
intro 19781
= 380 127
imp 19783 89
all 19784
imp 19785 89
imp 19786 1053
imp 19787 89
= 9564 359
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 9562 19793
imp 19794 89
imp 384 19790
imp 19796 89
imp 7474 89
imp 104 19798
= 358 359
imp 19800 89
all 19801
imp 19802 89
+ 395 112
= 19804 359
imp 19805 89
imp 19803 19806
imp 19807 89
= 1589 750
imp 19809 89
all 19810
imp 19811 89
+ 9718 127
= 19813 750
imp 19814 89
imp 19812 19815
imp 19816 89
imp 7636 89
imp 37 19818
imp 19819 89
imp 16962 19820
imp 19817 19821
= 1477 757
imp 19823 89
all 19824
imp 19825 89
+ 12433 359
= 19827 757
imp 19828 89
imp 19826 19829
imp 19830 89
imp 7105 89
imp 401 19832
imp 19833 89
imp 19648 19834
imp 19831 19835
all 19836
+ 4774 17
= 19838 902
imp 19839 89
imp 19201 19840
imp 19841 89
imp 2796 403
imp 19843 89
imp 19664 19844
imp 19842 19845
all 19846
all 19847
spec 19687 5 19703
spec 19848 112 19849
spec 19837 1 19850
spec 19822 17 19851
mp 19808 19852 2753
mp 19797 19853 2753
mp 19799 19854 19712
intro 19855
dne 19856
intro 19857
mp 384 2753 2753
mp 19789 19859 2753
intro 19860
mp 19797 19858 19861
mp 7474 2753 19862
intro 19863
gen 19864
mp 19791 2753 19865
intro 19866
dne 19867
intro 19868
mp 19792 2753 2753
intro 19870
intro 19871
mp 19794 2753 19872
intro 19873
dne 19874
mp 19792 19869 19875
intro 19876
mp 9562 2753 2753
intro 19878
intro 19879
mp 19794 2753 19880
intro 19881
dne 19882
mp 9562 19877 19883
intro 19884
imp 1328 4525
imp 610 19795
imp 19887 89
imp 19886 19888
mp 19887 2753 2753
intro 19890
intro 19891
mp 19889 2753 19892
intro 19893
dne 19894
mp 610 19895 7823
mp 19795 19885 19896
intro 19897
mp 19786 2753 2753
mp 1052 19899 2753
intro 19900
mp 19788 19898 19901
mp 37 2753 19902
intro 19903
gen 19904
mp 1054 2753 19905
intro 19906
dne 19907
intro 19908
mp 1055 2753 2753
intro 19910
intro 19911
mp 1057 2753 19912
intro 19913
dne 19914
mp 1055 19909 19915
intro 19916
mp 952 2753 2753
intro 19918
intro 19919
mp 1057 2753 19920
intro 19921
dne 19922
mp 952 19917 19923
intro 19924
mp 1059 2753 2753
intro 19926
intro 19927
mp 1061 2753 19928
intro 19929
dne 19930
mp 274 19931 19610
mp 1058 19925 19932
mp 104 2753 19933
intro 19934
mp 312 2753 2753
intro 19936
intro 19937
mp 324 2753 19938
intro 19939
dne 19940
mp 268 19941 2753
subst 1748 1 112 19942 7033
mp 1050 2753 2753
intro 19944
intro 19945
mp 1061 2753 19946
intro 19947
dne 19948
mp 268 19949 2753
subst 402 112 1 19943 19950
mp 104 2753 19951
intro 19952
mp 19591 19935 19953
intro 19954
dne 19955
intro 19956
intro 19957
gen 19958
gen 19959
gen 19960
gen 19961
mp 1068 19782 19962
intro 19963
imp 1158 89
all 19965
imp 19966 89
imp 1046 19967
all 19968
imp 1130 89
all 19970
imp 19971 89
ind 1046
spec 19970 51 2753
mp 520 19974 14320
intro 19975
mp 19972 19973 19976
imp 17190 89
all 19978
imp 19979 89
spec 19978 14038 2753
= 13571 13448
imp 19982 89
all 19983
imp 19984 89
+ 13453 13569
= 17 19986
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
imp 19985 19991
imp 19992 89
imp 19993 89
imp 17179 19994
imp 19995 89
imp 19996 89
imp 466 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
all 20003
imp 20004 89
imp 1208 20005
= 13643 1014
imp 20007 89
all 20008
imp 20009 89
+ 1019 13641
= 17 20011
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 20010 20016
imp 20017 89
imp 20018 89
imp 17202 20019
imp 20020 89
imp 20021 89
imp 466 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 1280 20030
all 20031
spec 1042 17 2753
spec 20032 5 20033
spec 20006 1 20034
mp 1000 20035 2753
mp 1039 19981 20036
intro 20037
mp 19980 2753 20038
intro 20039
gen 20040
mp 1045 2753 20041
intro 20042
dne 20043
intro 20044
gen 20045
mp 19969 19977 20046
gen 20047
mp 1048 19964 20048
intro 20049
* 127 750
s 20051
+ 20052 1
= 20053 13448
imp 20054 89
all 20055
imp 20056 89
+ 13453 20051
= 17 20058
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 20057 20063
imp 20064 89
imp 20065 89
imp 17179 20066
imp 20067 89
imp 20068 89
imp 466 20069
imp 20070 89
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
* 359 757
s 20078
+ 20079 1
= 20080 10017
imp 20081 89
all 20082
imp 20083 89
+ 10022 20078
= 17 20085
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
imp 20084 20090
imp 20091 89
imp 20092 89
imp 18790 20093
imp 20094 89
imp 20095 89
imp 466 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
= 7 627
imp 20105 89
all 20106
imp 20107 89
* 1 627
+ 20109 5
= 750 20110
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
imp 20108 20115
imp 20116 89
imp 20117 485
imp 10008 20118
all 20119
all 20120
imp 20121 89
imp 20092 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 766 485
imp 10092 20130
all 20131
all 20132
imp 20133 89
imp 10111 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
= 935 904
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 901 20147
imp 20148 89
imp 20149 485
imp 895 20150
all 20151
all 20152
imp 20153 89
imp 891 20154
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
all 20160
imp 20161 89
all 20162
all 20163
spec 927 5 2753
spec 20164 1 20165
spec 925 231 20166
spec 20142 17821 20167
* 750 902
s 20169
+ 20170 1
= 20171 10098
imp 20172 89
all 20173
imp 20174 89
+ 10103 20169
= 17 20176
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
imp 20175 20181
imp 20182 89
imp 20183 89
imp 18873 20184
imp 20185 89
imp 20186 89
imp 466 20187
imp 20188 89
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
all 20193
imp 20194 89
imp 12055 10557
all 20196
all 20197
* 757 935
s 20199
+ 20200 1
= 20201 12061
imp 20202 89
all 20203
imp 20204 89
+ 12066 20199
= 17 20206
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
imp 20205 20211
imp 20212 89
imp 20213 89
imp 20198 20214
imp 20215 89
imp 20216 89
imp 466 20217
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
= 112 459
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
imp 457 20230
imp 20231 89
= 359 2257
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 2256 20237
imp 20238 89
imp 19038 20239
imp 10092 20240
all 20241
all 20242
= 112 20176
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 20175 20248
imp 20249 89
imp 20250 89
imp 20243 20251
imp 20252 89
imp 20253 89
imp 20232 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
spec 20223 5 2753
spec 20257 1 2753
= 451 7702
imp 20262 89
all 20263
imp 20264 89
+ 19493 51
= 127 20266
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
imp 20265 20271
imp 20272 89
= 219 1001
imp 20274 89
all 20275
imp 20276 89
= 219 3524
imp 20278 89
all 20279
imp 20280 89
= 7 7680
imp 20282 89
all 20283
imp 20284 89
* 1 7680
+ 20286 5
= 359 20287
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20285 20292
imp 20293 89
imp 20294 19486
imp 20281 20295
spec 20120 0 2753
spec 20296 51 20297
spec 229 359 2753
mp 20277 20298 20299
mp 20273 20300 2753
mp 466 2753 20301
imp 6034 89
* 489 359
s 20304
= 1253 20305
imp 20306 89
all 20307
imp 20308 89
* 1 20305
+ 20310 1251
= 750 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
+ 489 1
= 20319 1414
imp 20320 89
all 20321
imp 20322 89
= 2097 1478
imp 20324 89
all 20325
imp 20326 89
* 2096 750
s 20328
= 7 20329
imp 20330 89
all 20331
imp 20332 89
* 1 20329
+ 20334 5
= 757 20335
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
imp 20333 20340
imp 20341 89
* 2096 127
s 20343
= 7 20344
imp 20345 89
all 20346
imp 20347 89
* 1 20344
+ 20349 5
= 359 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20348 20355
imp 20356 89
imp 20342 20357
imp 20327 20358
* 1 902
imp 911 20117
imp 12055 20361
all 20362
spec 20363 6 2753
spec 20359 20360 20364
= 2097 6
imp 20366 89
all 20367
imp 20368 89
imp 7428 20369
spec 175 6 2753
spec 20370 757 20371
mp 1585 20372 2753
mp 20323 20365 20373
* 231 750
s 20375
= 7 20376
imp 20377 89
all 20378
imp 20379 89
* 1 20376
+ 20381 5
= 757 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20380 20387
imp 20388 89
= 2252 20329
imp 20390 89
all 20391
imp 20392 89
+ 20334 2250
= 757 20394
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 20393 20399
imp 20400 89
imp 20389 20401
imp 19674 20402
* 489 757
s 20404
= 10544 20405
imp 20406 89
all 20407
imp 20408 89
* 1 20405
+ 20410 10542
= 902 20411
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 20409 20416
imp 20417 89
imp 911 20418
imp 9687 20419
all 20420
spec 20421 5 2753
spec 20403 1 20422
mp 1585 20423 2753
all 20363
imp 12106 945
all 20426
all 20427
= 380 1478
imp 20429 89
all 20430
imp 20431 89
imp 837 20389
imp 20432 20433
imp 20428 20434
= 169 9089
imp 20436 89
all 20437
imp 20438 89
* 168 935
s 20440
= 7 20441
imp 20442 89
all 20443
imp 20444 89
* 1 20441
+ 20446 5
= 1416 20447
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 20445 20452
imp 20453 89
imp 20454 911
imp 20439 20455
all 20456
all 20457
imp 20117 911
imp 12055 20459
imp 20458 20460
all 20461
* 168 1416
s 20463
= 7 20464
imp 20465 89
all 20466
imp 20467 89
* 1 20464
+ 20469 5
= 1469 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20468 20475
imp 20476 89
imp 20477 944
imp 749 20478
all 20479
all 20480
imp 766 944
imp 952 20482
imp 20481 20483
all 20484
all 20485
* 168 1469
s 20487
= 7 20488
imp 20489 89
all 20490
imp 20491 89
* 1 20488
+ 20493 5
= 1390 20494
imp 20495 89
all 20496
imp 20497 89
imp 20498 89
imp 20492 20499
imp 20500 89
= 1416 759
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 756 20506
imp 20507 89
imp 20501 20508
imp 749 20509
all 20510
all 20511
= 902 856
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 854 20517
imp 20518 89
imp 20519 20454
imp 952 20520
imp 20512 20521
all 20522
all 20523
all 20524
* 168 1390
s 20526
= 7 20527
imp 20528 89
all 20529
imp 20530 89
* 1 20527
+ 20532 5
= 1648 20533
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
imp 20531 20538
imp 20539 89
imp 20540 766
imp 749 20541
all 20542
all 20543
imp 959 20477
imp 952 20545
imp 20544 20546
all 20547
all 20548
all 20549
all 20550
= 3002 937
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 934 20556
imp 20557 89
imp 20558 766
imp 749 20559
all 20560
all 20561
= 1390 759
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
imp 756 20567
imp 20568 89
imp 959 20569
imp 952 20570
imp 20562 20571
all 20572
all 20573
all 20574
all 20575
all 20576
spec 968 359 2753
spec 20577 127 20578
spec 20551 112 20579
spec 20525 17 20580
spec 20486 3524 20581
spec 20462 5 20582
spec 20435 1 20583
mp 20425 20584 2753
mp 10008 20585 2753
mp 485 20586 2753
mp 20117 20424 20587
mp 20318 20374 20588
intro 20589
= 25 902
imp 20591 89
all 20592
imp 20593 89
imp 403 7428
imp 121 20595
spec 210 5 2753
spec 20596 757 20597
spec 8798 757 8799
mp 10008 20599 2753
mp 20594 20598 20600
mp 20303 20601 2753
mp 1585 20590 20602
mp 1265 2753 20603
intro 20604
* 17 1416
s 20606
+ 20607 1
* 13224 127
s 20609
= 20608 20610
imp 20611 89
all 20612
imp 20613 89
* 1 20610
+ 20615 20606
= 359 20616
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
imp 20614 20621
imp 20622 89
subst 331 5 757 2753 6776
* 12110 127
s 20625
= 2252 20626
imp 20627 89
all 20628
imp 20629 89
* 1 20626
+ 20631 2250
= 359 20632
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20630 20637
imp 20638 89
* 1414 112
s 20640
= 7 20641
imp 20642 89
all 20643
imp 20644 89
* 1 20641
+ 20646 5
= 127 20647
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 20645 20652
imp 20653 89
= 3525 20641
imp 20655 89
all 20656
imp 20657 89
+ 20646 757
= 127 20659
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
imp 20658 20664
imp 20665 89
* 1478 127
s 20667
= 1415 20668
imp 20669 89
all 20670
imp 20671 89
* 1 20668
+ 20673 902
= 359 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20672 20679
imp 20680 89
= 7 20668
imp 20682 89
all 20683
imp 20684 89
+ 20673 5
= 359 20686
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 20685 20691
imp 20692 89
imp 20693 7253
imp 20681 20694
* 1417 359
s 20696
= 169 20697
imp 20698 89
all 20699
imp 20700 89
* 1 20697
+ 20702 17
= 750 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20701 20708
imp 20709 89
= 7 20697
imp 20711 89
all 20712
imp 20713 89
+ 20702 5
= 750 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 104
imp 20710 20723
all 20724
= 169 20376
imp 20726 89
all 20727
imp 20728 89
+ 20381 17
= 757 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
imp 20389 104
imp 20737 20738
all 20739
all 20740
= 902 704
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
imp 702 20746
imp 20747 89
= 902 830
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
imp 829 20753
imp 20754 89
imp 20755 104
imp 20748 20756
all 20757
all 20758
all 20759
spec 843 112 2753
spec 20760 17 20761
spec 20741 757 20762
spec 20725 750 20763
spec 20695 1 20764
* 1414 359
s 20766
= 3525 20767
imp 20768 89
all 20769
imp 20770 89
* 1 20767
+ 20772 757
= 750 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 20771 20778
imp 20779 89
= 1415 1414
imp 20781 89
all 20782
imp 20783 89
= 4716 1478
imp 20785 89
all 20786
imp 20787 89
* 1478 750
s 20789
= 7 20790
imp 20791 89
all 20792
imp 20793 89
* 1 20790
+ 20795 5
= 757 20796
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
imp 20794 20801
imp 20802 89
imp 20803 20693
imp 20788 20804
spec 20363 757 2753
spec 20805 750 20806
spec 92 3524 2753
mp 20784 20807 20808
mp 20780 20809 2753
mp 20666 20765 20810
= 169 667
imp 20812 89
all 20813
imp 20814 89
* 1 667
+ 20816 17
= 359 20817
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 20815 20822
imp 20823 89
subst 20824 5 757 2753 2753
mp 20654 20811 20825
subst 20639 750 1 20826 2753
subst 20623 757 5 20624 20827
mp 1265 2753 20828
intro 20829
mp 20303 20605 20830
intro 20831
dne 20832
intro 20833
intro 20834
gen 20835
gen 20836
mp 18790 2753 20837
mp 20092 20838 2753
intro 20839
mp 20095 20302 20840
intro 20841
mp 20098 20261 20842
intro 20843
mp 20259 20260 20844
intro 20845
intro 20846
mp 20121 2753 2753
intro 20848
intro 20849
mp 20123 2753 20850
intro 20851
dne 20852
mp 20121 20847 20853
intro 20854
mp 20092 2753 2753
intro 20856
intro 20857
mp 20123 2753 20858
intro 20859
dne 20860
mp 20092 20855 20861
intro 20862
mp 20124 20863 2753
mp 20225 2753 20864
intro 20865
gen 20866
mp 20126 2753 20867
intro 20868
dne 20869
mp 20195 2753 20870
intro 20871
gen 20872
mp 20129 20168 20873
intro 20874
dne 20875
intro 20876
mp 891 2753 2753
intro 20878
intro 20879
mp 990 2753 20880
intro 20881
dne 20882
mp 891 20877 20883
intro 20884
mp 988 2753 2753
intro 20886
intro 20887
mp 990 2753 20888
intro 20889
dne 20890
mp 988 20885 20891
intro 20892
mp 991 2753 2753
intro 20894
intro 20895
mp 993 2753 20896
intro 20897
dne 20898
mp 991 20893 20899
intro 20900
mp 993 2753 19438
intro 20902
dne 20903
mp 466 20901 20904
intro 20905
mp 994 20906 2753
mp 20104 2753 20907
intro 20908
gen 20909
mp 996 2753 20910
intro 20911
dne 20912
mp 20077 2753 20913
intro 20914
gen 20915
mp 999 2753 20916
intro 20917
dne 20918
intro 20919
gen 20920
gen 20921
gen 20922
mp 1043 20050 20923
intro 20924
* 231 757
s 20926
= 7 20927
imp 20928 89
all 20929
imp 20930 89
* 1 20927
+ 20932 5
= 902 20933
imp 20934 89
all 20935
imp 20936 89
imp 20937 89
imp 20931 20938
imp 20939 89
imp 20940 89
all 20941
imp 944 89
all 20943
imp 20944 89
= 1416 478
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
imp 476 20950
imp 20951 89
imp 20952 89
all 20953
imp 20954 89
all 20955
spec 589 750 2753
spec 20956 359 20957
spec 20945 5 20958
= 169 20927
imp 20960 89
all 20961
imp 20962 89
+ 20932 17
= 902 20964
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
imp 20963 20969
imp 20970 89
* 357 902
s 20972
= 7 20973
imp 20974 89
all 20975
imp 20976 89
* 1 20973
+ 20978 5
= 935 20979
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
imp 20977 20984
imp 20985 89
* 357 750
s 20987
= 169 20988
imp 20989 89
all 20990
imp 20991 89
* 1 20988
+ 20993 17
= 757 20994
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
imp 20992 20999
imp 21000 89
= 7 20988
imp 21002 89
all 21003
imp 21004 89
+ 20993 5
= 757 21006
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
imp 21005 21011
imp 21012 89
imp 21013 104
imp 21001 21014
* 360 757
s 21016
= 169 21017
imp 21018 89
all 21019
imp 21020 89
* 1 21017
+ 21022 17
= 902 21023
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
imp 21021 21028
imp 21029 89
= 7 21017
imp 21031 89
all 21032
imp 21033 89
+ 21022 5
= 902 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21034 21040
imp 21041 89
imp 21042 104
imp 21030 21043
all 21044
* 231 902
s 21046
= 169 21047
imp 21048 89
all 21049
imp 21050 89
* 1 21047
+ 21052 17
= 935 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 21051 21058
imp 21059 89
= 7 21047
imp 21061 89
all 21062
imp 21063 89
+ 21052 5
= 935 21065
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
imp 21064 21070
imp 21071 89
imp 21072 104
imp 21060 21073
all 21074
all 21075
= 1416 704
imp 21077 89
all 21078
imp 21079 89
imp 21080 89
imp 702 21081
imp 21082 89
= 1416 830
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 829 21088
imp 21089 89
imp 21090 104
imp 21083 21091
all 21092
all 21093
all 21094
spec 843 359 2753
spec 21095 127 21096
spec 21076 17 21097
spec 21045 1 21098
spec 21015 5 21099
imp 20986 21013
imp 19803 21101
imp 895 20455
all 21103
spec 21104 17 2753
spec 21102 1 21105
mp 19786 21106 2753
mp 20940 21107 2753
mp 19156 21100 21108
mp 19330 21109 2753
subst 20986 1 5 21110 2753
mp 20971 2753 21111
intro 21112
gen 21113
mp 20942 20959 21114
intro 21115
dne 21116
intro 21117
intro 21118
intro 21119
gen 21120
gen 21121
gen 21122
gen 21123
gen 21124
gen 21125
gen 21126
mp 969 20925 21127
intro 21128
imp 614 556
imp 223 21130
all 21131
+ 359 17
+ 21133 1
= 21134 5
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
imp 21132 21139
imp 21140 89
imp 21141 89
imp 223 21142
imp 21143 89
imp 21144 89
all 21145
+ 750 112
+ 21147 1
= 21148 5
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
imp 559 21153
imp 21154 89
imp 21155 89
imp 223 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
spec 569 113 2753
spec 21161 5 21162
imp 944 485
imp 1162 21164
all 21165
all 21166
imp 21167 89
imp 1232 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
imp 911 863
imp 895 21177
all 21178
all 21179
imp 21180 89
all 21181
imp 2296 556
imp 223 21183
all 21184
imp 944 863
imp 1162 21186
all 21187
all 21188
imp 21189 89
all 21190
imp 21191 89
imp 3317 21192
imp 21185 21193
imp 223 21194
imp 20454 863
imp 749 21196
all 21197
all 21198
imp 21199 89
all 21200
imp 21201 89
imp 7161 21202
imp 559 21203
imp 223 21204
all 21205
= 1469 759
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 756 21211
imp 21212 89
imp 21213 863
imp 749 21214
all 21215
all 21216
imp 21217 89
all 21218
imp 21219 89
imp 7248 21220
imp 559 21221
imp 223 21222
all 21223
all 21224
spec 876 127 2753
spec 21225 112 21226
spec 21206 17 21227
spec 21195 1 21228
mp 223 21229 2753
mp 21132 21230 2753
= 2244 21133
imp 21232 89
all 21233
imp 21234 89
= 2542 21147
imp 21236 89
all 21237
imp 21238 89
imp 21152 3317
imp 21239 21240
= 2537 17
imp 21242 89
all 21243
imp 21244 89
imp 108 7161
imp 21245 21246
all 21247
spec 125 127 2753
spec 21248 11579 21249
spec 21241 1 21250
= 11579 11579
spec 21233 5 2753
refl 11579
law 21254
mp 21252 21253 21255
intro 21256
mp 21235 21251 21257
mp 21138 21258 2753
mp 3357 21231 21259
imp 20454 485
imp 1585 21261
all 21262
all 21263
imp 21264 89
imp 1604 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
* 360 112
s 21274
= 358 21275
imp 21276 89
all 21277
imp 21278 89
* 1 21275
+ 21280 127
= 5 21281
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 21279 21286
imp 21287 89
= 127 20110
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 20108 21293
imp 21294 89
= 112 20110
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
imp 20108 21300
imp 21301 89
imp 21295 21302
imp 1162 21303
all 21304
all 21305
imp 21306 89
imp 21288 21307
imp 21308 89
imp 21309 89
all 21310
imp 2296 662
imp 223 21312
all 21313
imp 7104 735
imp 223 21315
all 21316
* 1001 127
s 21318
= 169 21319
imp 21320 89
all 21321
imp 21322 89
* 1 21319
+ 21324 17
= 5 21325
imp 21326 89
all 21327
imp 21328 89
imp 21329 89
imp 21323 21330
imp 21331 89
= 359 759
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
imp 756 21337
imp 21338 89
imp 21339 773
imp 1585 21340
all 21341
all 21342
imp 21343 89
imp 21332 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 552 21349
imp 21317 21350
imp 274 21351
imp 552 618
imp 223 21353
all 21354
= 5 19323
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
imp 19322 21360
imp 21361 89
= 750 904
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 901 21367
imp 21368 89
= 112 904
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
imp 901 21374
imp 21375 89
imp 21369 21376
imp 749 21377
all 21378
all 21379
imp 21380 89
imp 21362 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 614 21386
imp 21355 21387
imp 610 21388
all 21389
spec 789 1 2753
spec 788 5 21391
spec 21390 112 21392
spec 21352 17 21393
mp 301 21394 2753
mp 21314 21395 2753
= 21148 17
imp 21397 89
all 21398
imp 21399 89
= 113 21147
imp 21401 89
all 21402
imp 21403 89
+ 757 127
= 128 21405
imp 21406 89
all 21407
imp 21408 89
+ 21405 1
= 21410 5
imp 21411 89
all 21412
imp 21413 89
imp 21414 848
imp 21409 21415
spec 10471 21133 10472
spec 21416 5 21417
+ 17 359
= 21419 21133
spec 21402 359 2753
spec 11618 359 11619
mp 21420 21421 21422
intro 21423
mp 21404 21418 21424
mp 21400 21425 2753
mp 117 21396 21426
imp 20477 485
imp 8819 21428
all 21429
all 21430
imp 21431 89
imp 9645 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
spec 21438 1 2753
imp 944 21302
imp 1162 21442
all 21443
all 21444
imp 21445 89
imp 21288 21446
imp 21447 89
spec 21268 17 2753
mp 21288 2753 2753
= 359 20382
imp 21451 89
all 21452
imp 21453 89
imp 21454 89
imp 20380 21455
imp 21456 89
= 127 20382
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
imp 20380 21462
imp 21463 89
imp 21457 21464
imp 19201 21465
= 359 904
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 901 21471
imp 21472 89
imp 21369 21473
imp 8819 21474
all 21475
spec 21476 5 2753
spec 21466 1 21477
mp 1162 21478 2753
* 231 935
s 21480
= 7 21481
imp 21482 89
all 21483
imp 21484 89
* 1 21481
+ 21486 5
= 1416 21487
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
imp 21485 21492
imp 21493 89
imp 21494 21457
imp 19201 21495
imp 20477 21369
imp 8819 21497
all 21498
spec 21499 5 2753
spec 21496 1 21500
mp 1162 21501 2753
mp 944 21502 2753
mp 21295 21479 21503
intro 21504
intro 21505
gen 21506
gen 21507
mp 21445 21450 21508
intro 21509
mp 21448 21449 21510
intro 21511
mp 21270 21441 21512
intro 21513
intro 21514
mp 21306 2753 2753
intro 21516
intro 21517
mp 21308 2753 21518
intro 21519
dne 21520
mp 21306 21515 21521
intro 21522
intro 21450
intro 21524
mp 21308 2753 21525
intro 21526
dne 21527
mp 21288 21523 21528
intro 21529
mp 21309 21530 2753
mp 21440 2753 21531
intro 21532
gen 21533
mp 21311 21427 21534
intro 21535
dne 21536
mp 21273 2753 21537
intro 21538
gen 21539
mp 21182 21260 21540
intro 21541
dne 21542
intro 21543
mp 21138 2753 2753
intro 21545
intro 21546
mp 21140 2753 21547
intro 21548
dne 21549
mp 21138 21544 21550
intro 21551
mp 21132 2753 2753
intro 21553
intro 21554
mp 21140 2753 21555
intro 21556
dne 21557
mp 21132 21552 21558
intro 21559
mp 21141 2753 2753
intro 21561
intro 21562
mp 21143 2753 21563
intro 21564
dne 21565
mp 21141 21560 21566
intro 21567
intro 14252
intro 21569
mp 21143 2753 21570
intro 21571
dne 21572
mp 223 21568 21573
intro 21574
mp 21144 21575 2753
mp 21176 2753 21576
intro 21577
gen 21578
mp 21146 21163 21579
intro 21580
dne 21581
gen 21582
gen 21583
gen 21584
gen 21585
mp 928 21129 21586
intro 21587
imp 911 21302
imp 9562 21589
all 21590
all 21591
imp 21592 89
all 21593
imp 21594 89
imp 552 21595
all 21596
= 25 17
imp 21598 89
all 21599
imp 21600 89
spec 21596 5 2753
spec 92 5 2753
mp 21601 21602 21603
intro 21604
= 169 357
imp 21606 89
all 21607
imp 21608 89
imp 21609 21589
all 21610
all 21611
imp 21612 89
all 21613
imp 21614 89
imp 253 21615
imp 21596 21616
all 21617
= 2 17
imp 21619 89
all 21620
imp 21621 89
imp 470 864
all 21623
all 21624
imp 21625 89
all 21626
imp 21627 89
imp 21622 21628
ind 21596
= 0 478
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
imp 476 21635
imp 21636 89
imp 20117 21637
imp 470 21638
all 21639
all 21640
spec 21626 0 2753
= 169 17
imp 21643 89
all 21644
imp 21645 89
spec 181 5 2753
= 380 0
imp 21648 89
all 21649
imp 21650 89
imp 97 7428
imp 21651 21652
spec 19210 0 19211
spec 21653 5 21654
mp 470 21655 2753
spec 97 5 2753
mp 21622 21656 21657
mp 21646 21647 21658
intro 21659
dne 21660
intro 21661
intro 21662
gen 21663
gen 21664
mp 21641 21642 21665
intro 21666
intro 21667
mp 21629 21630 21668
= 169 360
imp 21670 89
all 21671
imp 21672 89
imp 944 773
imp 21673 21674
all 21675
all 21676
imp 21677 89
all 21678
imp 21679 89
imp 20389 89
all 21681
imp 911 89
all 21683
imp 21684 89
= 935 478
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
imp 476 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
all 21695
spec 589 359 2753
spec 21696 127 21697
spec 21685 5 21698
imp 20454 21376
imp 1005 21700
all 21701
all 21702
imp 21703 89
all 21704
imp 21705 89
* 357 359
s 21707
= 169 21708
imp 21709 89
all 21710
imp 21711 89
* 1 21708
+ 21713 17
= 5 21714
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 21712 21719
imp 21720 89
imp 21473 21376
imp 895 21722
all 21723
all 21724
imp 21725 89
imp 21721 21726
imp 21727 89
imp 21728 89
all 21729
= 59 750
imp 21731 89
all 21732
imp 21733 89
imp 2296 21734
imp 223 21735
all 21736
* 360 750
s 21738
= 169 21739
imp 21740 89
all 21741
imp 21742 89
* 1 21739
+ 21744 17
= 5 21745
imp 21746 89
all 21747
imp 21748 89
imp 21749 89
imp 21743 21750
imp 21751 89
= 750 937
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
imp 934 21757
imp 21758 89
= 112 937
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
imp 934 21764
imp 21765 89
imp 21759 21766
imp 1162 21767
all 21768
all 21769
imp 21770 89
imp 21752 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 2296 21776
imp 21737 21777
imp 2230 21778
= 59 757
imp 21780 89
all 21781
imp 21782 89
imp 552 21783
imp 223 21784
all 21785
= 5 20964
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
imp 20963 21791
imp 21792 89
= 757 20447
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
imp 20445 21798
imp 21799 89
= 112 20447
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 20445 21805
imp 21806 89
imp 21800 21807
imp 749 21808
all 21809
all 21810
imp 21811 89
imp 21793 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 7104 21817
imp 21786 21818
imp 1451 21819
all 21820
= 902 759
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 756 21826
imp 21827 89
imp 21828 773
imp 749 21829
all 21830
all 21831
imp 21832 89
imp 745 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 552 21838
imp 738 21839
imp 274 21840
all 21841
all 21842
spec 789 5 2753
spec 21843 112 21844
spec 21821 17 21845
spec 21779 1 21846
mp 610 21847 2753
imp 7165 21734
imp 223 21849
spec 21850 1 2753
mp 223 21851 2753
imp 3357 108
imp 10675 21853
spec 124 112 13832
spec 21854 359 21855
mp 614 21856 2753
mp 10462 21857 2753
mp 7104 21852 21858
intro 21859
intro 21860
gen 21861
mp 621 21848 21862
= 2537 127
imp 21864 89
all 21865
imp 21866 89
imp 7248 108
imp 20594 21868
spec 124 750 13832
spec 21869 112 21870
* 357 757
s 21872
= 7 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 5
= 902 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
imp 21886 7252
imp 944 10195
all 21888
= 8 1416
imp 21890 89
all 21891
imp 21892 89
imp 20952 21893
all 21894
all 21895
spec 794 750 2753
spec 21896 359 21897
spec 21889 17 21898
spec 21887 1 21899
mp 20389 21900 2753
mp 7165 21871 21901
mp 21867 21902 2753
mp 614 21863 21903
imp 20477 21766
imp 13443 21905
all 21906
all 21907
imp 21908 89
all 21909
imp 21910 89
spec 21909 1 2753
imp 8332 89
= 380 757
imp 21914 89
all 21915
imp 21916 89
= 750 21065
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 21064 21922
imp 21923 89
= 127 21065
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
imp 21064 21929
imp 21930 89
imp 21924 21931
imp 21917 21932
= 359 20447
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
imp 20445 21938
imp 21939 89
imp 21800 21940
imp 1585 21941
all 21942
spec 21943 5 2753
spec 21933 1 21944
mp 895 21945 2753
* 231 1416
s 21947
= 7 21948
imp 21949 89
all 21950
imp 21951 89
* 1 21948
+ 21953 5
= 1469 21954
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
imp 21952 21959
imp 21960 89
imp 21961 21924
imp 21917 21962
imp 20501 21800
imp 1585 21964
all 21965
spec 21966 5 2753
spec 21963 1 21967
mp 895 21968 2753
mp 20454 21969 2753
mp 21473 21946 21970
intro 21971
spec 20596 359 20597
spec 8798 359 8799
mp 1005 21974 2753
mp 10482 21973 21975
mp 21913 21976 2753
mp 895 21972 21977
mp 21376 2753 21978
intro 21979
* 6 902
s 21981
= 169 21982
imp 21983 89
all 21984
imp 21985 89
* 1 21982
+ 21987 17
= 127 21988
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
imp 21986 21993
imp 21994 89
subst 331 5 359 2753 6776
* 1001 935
s 21997
= 7 21998
imp 21999 89
all 22000
imp 22001 89
* 1 21998
+ 22003 5
= 1416 22004
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
imp 22002 22009
imp 22010 89
* 3524 902
s 22012
= 7 22013
imp 22014 89
all 22015
imp 22016 89
* 1 22013
+ 22018 5
= 127 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22017 22024
imp 22025 89
= 358 21998
imp 22027 89
all 22028
imp 22029 89
+ 22003 127
= 1416 22031
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
imp 22030 22036
imp 22037 89
* 3524 1416
s 22039
= 1589 22040
imp 22041 89
all 22042
imp 22043 89
* 1 22040
+ 22045 359
= 1469 22046
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
imp 22044 22051
imp 22052 89
= 7 22040
imp 22054 89
all 22055
imp 22056 89
+ 22045 5
= 1469 22058
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
imp 22057 22063
imp 22064 89
imp 22065 7636
imp 22053 22066
* 1414 1469
s 22068
= 169 22069
imp 22070 89
all 22071
imp 22072 89
* 1 22069
+ 22074 17
= 1390 22075
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
imp 22073 22080
imp 22081 89
= 7 22069
imp 22083 89
all 22084
imp 22085 89
+ 22074 5
= 1390 22087
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
imp 22086 22092
imp 22093 89
imp 22094 104
imp 22082 22095
all 22096
* 231 1390
s 22098
= 169 22099
imp 22100 89
all 22101
imp 22102 89
* 1 22099
+ 22104 17
= 1648 22105
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
imp 22103 22110
imp 22111 89
= 7 22099
imp 22113 89
all 22114
imp 22115 89
+ 22104 5
= 1648 22117
imp 22118 89
all 22119
imp 22120 89
imp 22121 89
imp 22116 22122
imp 22123 89
imp 22124 104
imp 22112 22125
all 22126
all 22127
= 3002 704
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 702 22133
imp 22134 89
= 3002 830
imp 22136 89
all 22137
imp 22138 89
imp 22139 89
imp 829 22140
imp 22141 89
imp 22142 104
imp 22135 22143
all 22144
all 22145
all 22146
spec 843 935 2753
spec 22147 902 22148
spec 22128 359 22149
spec 22097 112 22150
spec 22067 1 22151
mp 22038 22152 2753
mp 22011 22153 2753
subst 22026 112 1 22154 2753
intro 22155
* 6 1416
s 22157
= 169 22158
imp 22159 89
all 22160
imp 22161 89
* 1 22158
+ 22163 17
= 1469 22164
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
imp 22162 22169
imp 22170 89
refl 359
law 22172
subst 2685 359 5 21996 22173
subst 22171 5 359 22174 2753
mp 22011 22156 22175
subst 21995 359 5 21996 22176
mp 21376 2753 22177
intro 22178
mp 21913 21980 22179
intro 22180
dne 22181
intro 22182
intro 22183
gen 22184
gen 22185
mp 21703 21912 22186
intro 22187
intro 22188
mp 21725 2753 2753
intro 22190
intro 22191
mp 21727 2753 22192
intro 22193
dne 22194
mp 21725 22189 22195
intro 22196
mp 21721 2753 2753
intro 22198
intro 22199
mp 21727 2753 22200
intro 22201
dne 22202
mp 21721 22197 22203
intro 22204
mp 21728 22205 2753
mp 21911 2753 22206
intro 22207
gen 22208
mp 21730 21904 22209
intro 22210
dne 22211
mp 21706 2753 22212
intro 22213
gen 22214
mp 21682 21699 22215
intro 22216
dne 22217
mp 21680 2753 22218
intro 22219
gen 22220
mp 21594 14174 22221
intro 22222
dne 22223
intro 22224
= 25 168
imp 22226 89
all 22227
imp 22228 89
imp 186 108
imp 22229 22230
spec 124 193 13832
spec 22231 17 22232
spec 102 1 2753
mp 102 22233 22234
mp 253 22235 2753
mp 552 22225 22236
intro 22237
intro 22238
gen 22239
mp 21618 21669 22240
mp 21597 21605 22241
intro 22242
intro 22243
intro 22244
gen 22245
gen 22246
gen 22247
gen 22248
mp 877 21588 22249
intro 22250
+ 712 5
= 22252 359
imp 22253 89
all 22254
imp 22255 89
imp 22256 89
imp 829 22257
imp 22258 89
+ 712 17
= 22260 359
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 702 22265
imp 22266 89
= 380 21708
imp 22268 89
all 22269
imp 22270 89
* 21708 1
+ 22272 112
= 22273 750
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 22271 22278
imp 22279 89
= 7 21708
imp 22281 89
all 22282
imp 22283 89
+ 22272 5
= 22285 750
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
imp 22284 22290
imp 22291 89
imp 22292 402
imp 22280 22293
* 21739 1
+ 22295 17
= 22296 757
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
imp 21743 22301
imp 22302 89
= 7 21739
imp 22304 89
all 22305
imp 22306 89
+ 22295 5
= 22308 757
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
imp 22307 22313
imp 22314 89
imp 22315 104
imp 22303 22316
all 22317
= 800 902
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 799 22323
imp 22324 89
= 237 902
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
imp 235 22330
imp 22331 89
imp 22332 104
imp 22325 22333
all 22334
all 22335
spec 819 127 2753
spec 22336 471 22337
spec 22318 5 22338
spec 22294 1 22339
+ 21713 5
= 750 22341
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 22284 22346
imp 22347 89
imp 22348 22292
* 752 1
+ 22350 5
= 22351 757
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
imp 756 22356
imp 22357 89
imp 766 22358
all 22359
= 902 478
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
imp 476 22365
imp 22366 89
= 572 902
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 476 22372
imp 22373 89
imp 22367 22374
all 22375
all 22376
spec 824 127 2753
spec 22377 112 22378
spec 22360 17 22379
spec 22349 5 22380
mp 711 22381 2753
mp 22267 22340 22382
spec 22349 1 22380
mp 837 22384 2753
mp 22259 22383 22385
intro 22386
intro 22387
gen 22388
gen 22389
gen 22390
gen 22391
gen 22392
mp 844 22251 22393
intro 22394
mp 476 2753 2753
intro 22396
intro 22397
mp 484 2753 22398
intro 22399
dne 22400
mp 476 2753 22401
mp 482 2753 2753
intro 22403
intro 22404
mp 484 2753 22405
intro 22406
dne 22407
spec 22262 1 2753
* 670 5
+ 22410 17
= 22411 1
subst 2690 127 478 2753 10516
= 22411 42
= 712 703
spec 66 472 2753
spec 22415 1 22416
refl 572
law 22418
subst 22414 571 477 22417 22419
subst 22412 478 127 22413 22420
mp 573 22409 22421
intro 22422
mp 22264 2753 22423
intro 22424
gen 22425
mp 481 22408 22426
intro 22427
dne 22428
mp 576 22402 22429
intro 22430
intro 22431
gen 22432
gen 22433
gen 22434
gen 22435
mp 825 22395 22436
intro 22437
imp 370 89
all 22439
+ 365 17
= 366 22441
= 7714 11617
imp 22443 7507
= 18434 13
imp 22445 19649
all 22446
spec 46 112 2753
spec 22447 17 22448
spec 22444 365 22449
+ 19015 127
= 22451 1
* 360 1
+ 22453 112
+ 19015 112
= 22454 22455
spec 9856 1 9857
= 380 360
imp 22458 89
all 22459
imp 22460 89
= 358 1001
imp 22462 89
all 22463
imp 22464 89
+ 1182 112
= 22466 750
+ 22453 127
= 22468 750
imp 22469 204
imp 22467 22470
imp 22465 22471
= 1589 3524
imp 22473 89
all 22474
imp 22475 89
+ 1590 127
= 22477 757
* 1001 1
+ 22479 359
= 22480 757
imp 22481 204
imp 22478 22482
imp 22476 22483
all 22484
= 1477 1414
imp 22486 89
all 22487
imp 22488 89
+ 8823 359
= 22490 902
* 3524 1
+ 22492 17
= 22493 902
imp 22494 204
imp 22491 22495
imp 22489 22496
all 22497
all 22498
= 358 1478
imp 22500 89
all 22501
imp 22502 89
+ 9691 112
= 22504 935
* 1414 1
+ 22506 17
= 22507 935
imp 22508 204
imp 22505 22509
imp 22503 22510
all 22511
all 22512
all 22513
= 366 1416
= 369 1416
imp 22516 204
imp 22515 22517
imp 364 22518
all 22519
all 22520
all 22521
all 22522
spec 378 359 2753
spec 22523 127 22524
spec 22514 17 22525
spec 22499 112 22526
spec 22485 1 22527
spec 22472 5 22528
mp 22461 22529 2753
mp 370 22530 2753
mp 367 22531 2753
mp 108 22457 22532
= 1589 1001
imp 22534 89
all 22535
imp 22536 89
= 22451 750
= 22454 750
imp 22539 552
imp 22538 22540
imp 22537 22541
= 1477 3524
imp 22543 89
all 22544
imp 22545 89
+ 1590 359
= 22547 757
+ 22479 127
= 22549 757
imp 22550 204
imp 22548 22551
imp 22546 22552
all 22553
= 3525 1414
imp 22555 89
all 22556
imp 22557 89
+ 8823 750
= 22559 902
imp 22560 22495
imp 22558 22561
all 22562
all 22563
spec 22514 112 22525
spec 22564 17 22565
spec 22554 5 22566
spec 22542 1 22567
mp 364 22568 2753
mp 367 22569 2753
mp 370 22570 2753
mp 204 22533 22571
subst 331 5 1 22572 6776
subst 1748 1 5 22573 7033
refl 22441
law 22575
subst 22456 5 1 22574 22576
= 1 22466
refl 369
law 22579
subst 22578 369 359 2753 22580
subst 7166 369 22441 22577 22581
subst 22452 359 22441 22582 2753
mp 22442 22450 22583
mp 7474 2753 22584
intro 22585
gen 22586
mp 22440 2753 22587
intro 22588
dne 22589
mp 37 2753 22590
intro 22591
gen 22592
mp 803 2753 22593
intro 22594
dne 22595
intro 22596
mp 811 2753 2753
intro 22598
intro 22599
mp 813 2753 22600
intro 22601
dne 22602
mp 811 22597 22603
intro 22604
mp 235 2753 2753
intro 22606
intro 22607
mp 813 2753 22608
intro 22609
dne 22610
mp 235 22605 22611
intro 22612
mp 814 22613 2753
intro 22614
mp 804 2753 2753
intro 22616
intro 22617
mp 806 2753 22618
intro 22619
dne 22620
mp 804 22615 22621
intro 22622
mp 799 2753 2753
intro 22624
intro 22625
mp 806 2753 22626
intro 22627
dne 22628
mp 799 22623 22629
intro 22630
mp 807 22631 2753
intro 22632
intro 22633
gen 22634
gen 22635
gen 22636
gen 22637
mp 820 22438 22638
intro 22639
+ 5 477
= 22641 127
spec 10673 477 2753
* 5 670
+ 17 22644
= 22645 1
spec 11640 477 11641
subst 22646 478 127 22413 22647
mp 22642 22643 22648
intro 22649
mp 10675 2753 22650
intro 22651
gen 22652
mp 481 22408 22653
intro 22654
dne 22655
intro 22656
gen 22657
gen 22658
gen 22659
gen 22660
mp 795 22640 22661
intro 22662
* 6 359
s 22664
* 22665 1
* 21708 17
s 22667
= 22666 22668
imp 22669 89
all 22670
imp 22671 89
imp 278 22672
all 22673
imp 22674 89
all 22675
imp 204 618
imp 223 22677
all 22678
* 6 750
s 22680
* 22681 1
* 20376 17
s 22683
= 22682 22684
imp 22685 89
all 22686
imp 22687 89
imp 253 22688
all 22689
imp 22690 89
all 22691
imp 22692 89
imp 22679 22693
imp 610 22694
spec 684 17 2753
spec 22695 5 22696
mp 274 22697 2753
mp 738 22698 2753
+ 21713 112
= 5 22700
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 22271 22705
imp 22706 89
imp 911 21376
imp 895 22708
all 22709
all 22710
imp 22711 89
imp 22707 22712
imp 22713 89
imp 22714 89
all 22715
imp 22716 89
s 22410
* 669 359
+ 22719 17
* 22718 22720
+ 359 22721
= 22722 704
imp 22723 89
all 22724
imp 22725 89
imp 22726 89
imp 702 22727
imp 22728 89
* 21739 112
s 22730
* 21738 757
+ 22732 127
* 22731 22733
+ 757 22734
= 22735 759
imp 22736 89
all 22737
imp 22738 89
imp 22739 89
imp 756 22740
imp 22741 89
imp 766 22742
imp 749 22743
all 22744
all 22745
imp 22746 89
imp 22729 22747
imp 22748 89
s 571
* 471 127
+ 22751 5
* 22750 22752
+ 127 22753
spec 22715 22754 2753
= 25 669
imp 22756 89
all 22757
imp 22758 89
imp 121 8797
spec 175 5 2753
spec 22760 471 22761
= 128 669
imp 22763 89
all 22764
imp 22765 89
= 25 127
imp 22767 89
all 22768
imp 22769 89
imp 3357 121
imp 10415 22771
spec 11042 112 11043
spec 22772 471 22773
mp 22770 22774 2753
+ 3425 1
= 22776 669
imp 22777 89
all 22778
imp 22779 89
= 128 3425
imp 22781 89
all 22782
imp 22783 89
= 2244 3475
imp 22785 89
all 22786
imp 22787 89
= 8306 5
imp 22789 89
all 22790
imp 22791 89
imp 22792 3357
imp 22788 22793
= 2542 17
imp 22795 89
all 22796
imp 22797 89
imp 108 3317
imp 22798 22799
all 22800
spec 125 112 2753
spec 22801 3422 22802
spec 22794 471 22803
= 112 3422
imp 7636 3357
spec 110 112 2753
spec 22806 3422 22807
refl 3422
law 22809
subst 3473 3422 112 7738 22810
mp 22805 22808 22811
mp 22784 22804 22812
= 219 357
imp 22814 89
all 22815
imp 22816 89
= 8306 365
imp 22818 89
all 22819
imp 22820 89
imp 3357 22821
imp 22817 22822
= 219 360
imp 22824 89
all 22825
imp 22826 89
= 8419 1182
imp 22828 89
all 22829
imp 22830 89
imp 108 22831
imp 22827 22832
all 22833
= 8419 148
imp 22835 89
all 22836
imp 22837 89
imp 108 22838
imp 274 22839
all 22840
all 22841
spec 157 51 2753
spec 22842 168 22843
spec 22834 112 22844
spec 22823 112 22845
spec 229 17 2753
mp 13358 22846 22847
mp 7778 22848 7825
mp 22780 22813 22849
mp 22766 22775 22850
mp 22759 22762 22851
mp 702 2753 22852
* 1 22752
+ 22854 127
* 22855 472
+ 22856 5
= 22754 22857
spec 22724 22855 2753
s 712
* 22860 22720
+ 359 22861
* 1 22720
+ 22863 359
* 22864 670
+ 22865 17
= 22862 22866
s 22272
* 21707 750
+ 22869 5
* 22868 22870
+ 750 22871
* 1 22870
+ 22873 750
* 22874 21708
+ 22875 5
= 22872 22876
all 22877
s 22295
* 21738 17
+ 22880 5
* 22879 22881
+ 17 22882
* 1 22881
+ 22884 17
* 22885 21739
+ 22886 5
= 22883 22887
all 22888
all 22889
spec 697 471 2753
spec 22890 127 22891
spec 22878 5 22892
spec 22867 1 22893
mp 22858 22859 22894
intro 22895
mp 22726 22853 22896
intro 22897
mp 22729 2753 22898
= 22350 22734
imp 22900 89
all 22901
imp 22902 89
* 20927 1
= 22904 5
imp 22905 89
all 22906
imp 22907 89
+ 902 5
= 22909 20964
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
imp 20963 22914
imp 22915 89
imp 22908 22916
imp 20971 22917
+ 22869 112
* 22668 22919
= 169 20973
imp 22921 89
all 22922
imp 22923 89
+ 20978 17
= 935 22925
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
imp 22924 22930
imp 22931 89
* 20973 1
= 22933 5
imp 22934 89
all 22935
imp 22936 89
+ 935 5
= 22938 22925
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
imp 22924 22943
imp 22944 89
imp 22937 22945
imp 22932 22946
all 22947
= 169 21481
imp 22949 89
all 22950
imp 22951 89
+ 21486 17
= 1416 22953
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 22952 22958
imp 22959 89
* 21481 1
= 22961 5
imp 22962 89
all 22963
imp 22964 89
+ 1416 5
= 22966 22953
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 22952 22971
imp 22972 89
imp 22965 22973
imp 22960 22974
all 22975
all 22976
= 1469 704
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
imp 702 22982
imp 22983 89
+ 1469 5
= 22985 704
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
imp 702 22990
imp 22991 89
imp 716 22992
imp 22984 22993
all 22994
all 22995
all 22996
spec 730 750 2753
spec 22997 359 22998
spec 22977 5 22999
spec 22948 1 23000
spec 22918 22920 23001
mp 766 23002 2753
= 22350 22731
imp 23004 89
all 23005
imp 23006 89
* 1001 757
s 23008
* 23009 127
s 23010
= 22904 23011
imp 23012 89
all 23013
imp 23014 89
* 23011 5
= 22904 23016
imp 23017 89
all 23018
imp 23019 89
imp 23015 23020
= 22933 17
imp 23022 89
all 23023
imp 23024 89
= 22933 69
imp 23026 89
all 23027
imp 23028 89
imp 23025 23029
all 23030
spec 540 22665 2753
spec 23031 22668 23032
spec 23021 22919 23033
* 6 757
s 23035
* 23036 1
= 23037 23011
imp 23038 89
all 23039
imp 23040 89
imp 9010 23041
spec 23042 5 2753
mp 749 23043 2753
mp 23007 23034 23044
mp 22903 23003 23045
intro 23046
intro 23047
gen 23048
gen 23049
mp 22746 22899 23050
intro 23051
mp 22749 22755 23052
intro 23053
mp 22717 2753 23054
intro 23055
gen 23056
mp 22676 22699 23057
intro 23058
dne 23059
intro 23060
intro 23061
intro 23062
gen 23063
gen 23064
gen 23065
gen 23066
mp 790 22663 23067
intro 23068
mp 702 2753 2753
intro 23070
intro 23071
mp 710 2753 23072
intro 23073
dne 23074
mp 702 2753 23075
mp 708 2753 2753
intro 23077
intro 23078
mp 710 2753 23079
intro 23080
dne 23081
+ 750 17
= 23083 22700
imp 23084 89
all 23085
imp 23086 89
= 22272 17
imp 23088 89
all 23089
+ 757 112
+ 21744 127
= 23091 23092
imp 23093 89
all 23094
imp 23095 89
* 8 21708
+ 23097 112
= 23083 23098
spec 23094 8 2753
* 18 21739
+ 23101 127
= 11617 23102
* 5 21708
+ 23104 112
subst 2680 750 23105 2753 15455
* 17 21739
+ 23107 127
+ 23108 1
= 23109 23102
* 21739 5
= 1 23111
refl 22272
law 23113
subst 23112 22272 17 2753 23114
subst 311 17 22272 23115 6747
+ 23108 23111
= 23117 1
* 1 17788
* 5 17788
+ 486 112
+ 23120 23121
+ 5 23122
+ 11973 23123
+ 23119 23124
+ 1 23125
= 1 23102
= 23102 1
+ 23120 486
+ 5 23129
+ 11973 23130
+ 23119 23131
+ 1 23132
+ 23133 112
* 5 17795
* 17 17795
+ 23136 18905
+ 17 23137
+ 1088 23138
+ 23135 23139
+ 5 23140
+ 23141 127
= 23142 1
+ 23132 112
+ 1 23144
+ 23140 127
+ 5 23146
= 23147 8
= 23146 1
+ 23131 112
+ 23119 23150
+ 23139 127
+ 23135 23152
+ 23135 1
= 23153 23154
= 23152 1
+ 23130 112
+ 11973 23157
+ 23138 127
+ 1088 23159
= 23160 11956
= 23159 1
+ 23129 112
+ 5 23163
+ 23137 127
+ 17 23165
= 23166 25
+ 23137 1
+ 18905 1
+ 23136 23169
= 23168 23170
* 112 17919
+ 23172 5
+ 23173 1
+ 23172 8
= 23174 23175
all 23176
spec 23 23120 2753
spec 23177 486 23178
spec 23171 112 23179
refl 23164
law 23181
subst 23167 23163 23122 23180 23182
+ 23138 1
+ 17 23168
= 23184 23185
+ 112 8
= 159 23187
all 23188
spec 23 5 2753
spec 23189 23129 23190
spec 23186 112 23191
subst 23162 23164 23123 23183 23192
refl 23158
law 23194
subst 23161 23157 23123 23193 23195
+ 23139 1
+ 1088 23184
= 23197 23198
spec 17537 23130 17538
spec 23199 112 23200
subst 23156 23158 23124 23196 23201
refl 23151
law 23203
subst 23155 23150 23124 23202 23204
+ 23140 1
+ 23135 23197
= 23206 23207
* 17 17919
+ 23209 5
+ 23210 1
+ 23209 8
= 23211 23212
all 23213
spec 23 23119 2753
spec 23214 23131 23215
spec 23208 112 23216
subst 23149 23151 23125 23205 23217
refl 23145
law 23219
subst 23148 23144 23125 23218 23220
+ 23141 1
+ 5 23206
= 23222 23223
spec 23 1 2753
spec 22 23132 23225
spec 23224 112 23226
subst 23143 23145 23126 23221 23227
= 23102 7714
= 23101 1
+ 17788 359
+ 51 23231
* 13 23232
+ 5 17
+ 17795 750
+ 51 23235
* 23234 23236
= 23237 1
+ 23119 11973
+ 1 23239
+ 23240 23130
+ 23135 1088
+ 5 23242
+ 23243 23138
= 23244 1
+ 23239 23130
+ 1 23246
+ 23242 23138
+ 5 23248
= 23249 8
+ 23242 1
+ 23135 11956
= 23251 23252
spec 23214 11973 23215
spec 23253 23130 23254
refl 23247
law 23256
subst 23250 23246 23132 23255 23257
+ 23243 1
+ 5 23251
= 23259 23260
spec 22 23239 23225
spec 23261 23130 23262
subst 23245 23247 23133 23258 23263
* 1 23232
* 5 23232
+ 23265 23266
* 5 23236
* 17 23236
+ 23268 23269
= 23270 1
+ 23240 23266
+ 23243 23269
= 23273 23259
= 23269 1
* 5 51
* 5 23231
+ 23276 23277
* 17 23235
+ 9914 23279
= 23280 1
+ 5 23277
+ 17 23279
= 23283 25
+ 17795 1
* 17 23285
+ 23136 70
= 23286 23287
* 112 8
+ 148 313
= 23289 23290
all 23291
spec 74 5 2753
spec 23292 17788 23293
spec 23288 359 23294
refl 23282
law 23296
subst 23284 23277 23129 23295 23297
+ 1 23279
= 23280 23299
refl 23278
law 23301
subst 23300 23276 5 18181 23302
subst 23281 23282 23130 23298 23303
* 17 219
+ 9914 70
= 23305 23306
spec 23292 51 23293
spec 23307 23231 23308
subst 23275 23278 23130 23304 23309
refl 23272
law 23311
subst 23274 23266 23130 23310 23312
+ 1 23269
= 23270 23314
= 23268 1
* 1 23231
+ 52 23317
* 5 23235
+ 23276 23319
= 23320 1
+ 1 23317
+ 5 23319
= 23323 8
* 5 23285
+ 23135 59
= 23325 23326
spec 74 1 2753
spec 73 17788 23328
spec 23327 359 23329
refl 23322
law 23331
subst 23324 23317 23239 23330 23332
+ 1 23319
= 23320 23334
spec 53 1 2753
refl 23318
law 23337
subst 23335 52 1 23336 23338
subst 23321 23322 23240 23333 23339
* 5 219
+ 23276 59
= 23341 23342
spec 73 51 23328
spec 23343 23231 23344
subst 23316 23318 23240 23340 23345
refl 23267
law 23347
subst 23315 23265 23240 23346 23348
subst 23271 23272 23241 23313 23349
* 23234 1
+ 59 70
= 23351 23352
spec 80 1 2753
spec 79 5 23354
spec 23353 23232 23355
subst 23238 23267 23241 23350 23356
subst 23238 23241 23133 23264 23357
* 13 21708
* 23234 21739
= 23360 23351
= 21739 1
+ 23231 51
+ 23235 51
= 23364 1
+ 51 359
+ 17788 23366
+ 17795 219
+ 51 23285
= 23368 23369
+ 17919 8
+ 17919 1
+ 5 23372
= 23371 23373
all 23374
spec 34 17788 2753
spec 23375 51 23376
spec 23370 359 23377
+ 17788 18490
+ 750 51
+ 17795 23380
= 23381 23285
spec 17681 51 17682
refl 23379
law 23384
subst 23382 18490 23366 23383 23385
+ 23235 1
+ 17795 2542
= 23387 23388
+ 17919 5
+ 23390 1
= 23391 23371
all 23392
spec 23 17788 2753
spec 23393 359 23394
spec 23389 51 23395
subst 23365 23379 23367 23386 23396
subst 23365 23367 23232 23378 23397
s 23231
= 1 23364
+ 23231 0
s 23401
+ 23235 0
s 23403
= 23404 193
add0 23231
law 23406
refl 23402
law 23408
subst 23405 23401 23231 23407 23409
addS 23231 0
law 23411
subst 23365 23402 23399 23410 23412
refl 23363
law 23414
subst 23400 23363 23399 23413 23415
= 21739 193
= 21738 1
* 18477 359
* 23366 750
= 23420 1
+ 359 17788
spec 17681 17788 17682
+ 3475 17788
+ 3558 17795
+ 1 17795
= 23425 23426
refl 23424
law 23428
subst 23427 3475 359 8642 23429
* 23366 1
+ 55 12417
= 23431 23432
spec 9991 127 9992
spec 23433 359 23434
subst 23421 23424 23422 23430 23435
subst 23421 23422 23231 23423 23436
= 21738 17511
= 360 1
= 1 18490
= 18490 1
= 18106 193
refl 7724
law 23443
subst 23442 7723 127 8677 23444
addS 127 0
law 23446
subst 23441 7724 357 23445 23447
refl 7718
law 23449
subst 23440 7718 357 23448 23450
subst 23439 7718 18477 18493 23451
refl 21707
law 23453
subst 23438 357 18477 23452 23454
subst 23418 23419 23231 23437 23455
refl 21708
law 23457
subst 23417 21707 23231 23456 23458
subst 23362 23399 23363 23416 23459
subst 23362 23363 23232 23398 23460
refl 23359
law 23462
subst 23361 21708 23232 23461 23463
= 23101 21744
spec 11640 1 11641
refl 23097
law 23467
subst 23465 8 13 23466 23468
subst 23230 23359 23233 23464 23469
subst 23230 23233 23133 23358 23470
refl 23098
law 23472
subst 23229 23097 23133 23471 23473
subst 23128 23134 23126 23228 23474
subst 23127 23098 23126 23475 23473
+ 23123 23240
+ 18905 127
+ 23136 23478
+ 17 23479
+ 23480 23243
= 23481 1
+ 11973 23122
+ 23119 23483
+ 1 23484
+ 5 23485
+ 1088 23479
+ 23135 23487
+ 5 23488
+ 17 23489
= 23490 1
+ 5 23484
+ 1 23492
+ 17 23488
+ 5 23494
= 23495 8
= 23494 1
+ 5 23483
+ 23119 23498
+ 17 23487
+ 23135 23500
= 23501 23154
+ 17 11956
= 23503 17532
+ 5 113
= 23187 23505
all 23506
spec 34 5 2753
spec 23507 11973 23508
spec 23504 23122 23509
refl 23499
law 23511
subst 23502 23498 23124 23510 23512
+ 17 23154
+ 23135 25
= 23514 23515
spec 23507 23119 23508
spec 23516 23483 23517
subst 23497 23499 23125 23513 23518
refl 23493
law 23520
subst 23496 23492 23125 23519 23521
spec 23507 1 23508
spec 32 23484 23523
subst 23491 23493 23126 23522 23524
+ 23122 23240
+ 5 23526
+ 23479 23243
+ 17 23528
= 23529 25
= 23528 1
+ 11973 23121
+ 23119 23532
+ 1 23533
+ 23120 23534
+ 1088 23478
+ 23135 23536
+ 5 23537
+ 23136 23538
= 23539 1
+ 23120 23533
+ 1 23541
+ 23136 23537
+ 5 23543
= 23544 8
= 23543 1
+ 23120 23532
+ 23119 23547
+ 23136 23536
+ 23135 23549
= 23550 23154
+ 23136 11956
+ 23136 1
+ 1088 23553
= 23552 23554
+ 23172 1
+ 5 23556
= 23175 23557
all 23558
spec 34 23120 2753
spec 23559 11973 23560
spec 23555 23121 23561
refl 23548
law 23563
subst 23551 23547 23483 23562 23564
+ 23136 23154
+ 23135 23553
= 23566 23567
spec 23559 23119 23560
spec 23568 23532 23569
subst 23546 23548 23484 23565 23570
refl 23542
law 23572
subst 23545 23541 23484 23571 23573
+ 23136 8
+ 5 23553
= 23575 23576
spec 23559 1 23560
spec 23577 23533 23578
subst 23540 23542 23485 23574 23579
+ 23121 23240
+ 23120 23581
+ 23478 23243
+ 23136 23583
= 23584 23553
= 23583 1
+ 11973 112
+ 23119 23587
+ 1 23588
+ 486 23589
+ 1088 127
+ 23135 23591
+ 5 23592
+ 18905 23593
= 23594 1
+ 486 23588
+ 1 23596
+ 18905 23592
+ 5 23598
= 23599 8
= 23598 1
+ 486 23587
+ 23119 23602
+ 18905 23591
+ 23135 23604
= 23605 23154
+ 18905 11956
+ 1088 23169
= 23607 23608
+ 13641 8
+ 13641 1
+ 5 23611
= 23610 23612
all 23613
spec 34 486 2753
spec 23614 11973 23615
spec 23609 112 23616
refl 23603
law 23618
subst 23606 23602 23532 23617 23619
+ 18905 23154
+ 23135 23169
= 23621 23622
spec 23614 23119 23615
spec 23623 23587 23624
subst 23601 23603 23533 23620 23625
refl 23597
law 23627
subst 23600 23596 23533 23626 23628
+ 18905 8
+ 5 23169
= 23630 23631
spec 23614 1 23615
spec 23632 23588 23633
subst 23595 23597 23534 23629 23634
+ 112 23240
+ 486 23636
+ 127 23243
+ 18905 23638
= 23639 23169
= 23638 1
+ 112 23239
+ 1 23642
+ 127 23242
+ 5 23644
= 23645 8
= 23644 1
+ 112 11973
+ 23119 23648
+ 127 1088
+ 23135 23650
= 23651 23154
spec 7715 11973 7716
refl 23649
law 23654
subst 23652 23648 23587 23653 23655
+ 127 23154
+ 23135 128
= 23657 23658
+ 359 8
+ 5 2244
= 23660 23661
all 23662
spec 34 112 2753
spec 23663 23119 23664
spec 23659 11973 23665
subst 23647 23649 23588 23656 23666
refl 23643
law 23668
subst 23646 23642 23588 23667 23669
spec 23663 1 23664
spec 18484 23239 23671
subst 23641 23643 23589 23670 23672
refl 23637
law 23674
subst 23640 23636 23589 23673 23675
+ 23478 1
+ 18905 128
= 23677 23678
+ 13641 5
+ 23680 1
= 23681 23610
all 23682
spec 23 486 2753
spec 23683 112 23684
spec 23679 23240 23685
subst 23586 23637 23590 23676 23686
subst 23586 23590 23534 23635 23687
refl 23582
law 23689
subst 23585 23581 23534 23688 23690
+ 23479 1
+ 23136 23677
= 23692 23693
spec 23177 23121 23178
spec 23694 23240 23695
subst 23531 23582 23535 23691 23696
subst 23531 23535 23485 23580 23697
refl 23527
law 23699
subst 23530 23526 23485 23698 23700
+ 23480 1
+ 17 23692
= 23702 23703
spec 23189 23122 23190
spec 23704 23240 23705
subst 23482 23527 23486 23701 23706
subst 23482 23486 23126 23525 23707
+ 23123 22272
+ 23480 23111
= 23710 23702
= 23111 1
* 23232 1
* 23236 5
= 23714 1
* 23231 1
+ 55 23716
* 23235 5
+ 452 23718
= 23719 1
+ 1 23716
+ 5 23718
= 23722 8
= 23718 1
* 17788 1
+ 23725 12417
* 17795 5
+ 23727 17009
= 23728 1
+ 23119 12417
+ 23135 17009
= 23731 23154
refl 23730
law 23733
subst 23732 12417 11973 17514 23734
= 23728 17694
= 23727 1
* 127 11973
* 359 1088
= 23739 1
* 17191 359
* 486 1
* 5 12417
= 23742 23743
spec 85 127 18366
spec 23744 359 23745
* 9563 359
* 10343 750
= 23748 17511
spec 17900 1 17901
refl 23747
law 23751
subst 23749 9563 17191 23750 23752
= 1 23748
spec 17964 1 17965
spec 18379 359 23755
subst 23754 23747 23738 23756 23752
subst 23740 23747 23741 23753 23757
subst 23740 23741 23119 23746 23758
* 127 12417
* 359 17009
= 23761 12417
refl 23760
law 23763
subst 23762 12417 11973 17514 23764
spec 17979 1 17980
subst 23737 23760 23738 23765 23766
subst 23737 23738 23119 23759 23767
refl 23726
law 23769
subst 23736 23725 23119 23768 23770
subst 23729 23730 23239 23735 23771
* 23235 1
+ 17977 17510
= 23773 23774
* 23390 1
* 17919 1
+ 23777 59
= 23776 23778
all 23779
spec 80 17788 2753
spec 23780 359 23781
spec 23775 1 23782
subst 23724 23726 23239 23772 23783
refl 23721
law 23785
subst 23723 23716 23239 23784 23786
+ 1 23718
= 23719 23788
refl 23717
law 23790
subst 23789 55 1 14067 23791
subst 23720 23721 23240 23787 23792
* 23236 1
+ 55 23773
= 23794 23795
spec 9991 23231 9992
spec 23796 1 23797
subst 23715 23717 23240 23793 23798
= 23111 64
subst 23800 21708 23232 23461 23114
subst 23712 23713 23240 23799 23801
refl 23709
law 23803
subst 23711 22272 23240 23802 23804
+ 1 23111
= 23117 23806
= 23108 1
= 23108 7714
= 23107 1
= 23107 70
refl 23104
law 23812
subst 23811 21708 23232 23461 23813
subst 23810 23266 23130 23310 23814
refl 23105
law 23816
subst 23809 23104 23130 23815 23817
subst 23808 23157 23123 23193 23818
+ 23105 22272
refl 23820
law 23821
subst 23807 23105 23123 23819 23822
subst 23118 23709 23477 23805 23823
subst 23118 23477 23126 23708 23824
subst 23118 23126 23098 23476 23825
subst 23110 22272 17 23116 23826
subst 23103 23105 750 23106 23827
mp 23099 23100 23828
intro 23829
mp 23096 2753 23830
intro 23831
gen 23832
mp 23090 2753 23833
intro 23834
dne 23835
mp 23087 2753 23836
intro 23837
gen 23838
mp 707 23082 23839
intro 23840
dne 23841
mp 721 23076 23842
intro 23843
intro 23844
intro 23845
gen 23846
gen 23847
gen 23848
gen 23849
gen 23850
mp 731 23069 23851
intro 23852
* 878 386
+ 112 23854
= 23855 1
* 1 1921
* 1 11515
* 112 112
* 17 23859
* 1 23860
+ 17 11515
+ 5 23862
+ 23861 23863
+ 23858 23864
+ 23857 23865
+ 64 23866
* 5 386
+ 23868 112
* 23869 357
+ 23870 17
= 1 23871
= 23871 1
+ 23861 23862
+ 23858 23874
+ 23857 23875
+ 64 23876
+ 23877 5
* 5 17821
* 5 14289
* 127 127
* 112 23881
* 5 23882
+ 112 14289
+ 23883 23884
+ 23880 23885
+ 23879 23886
+ 2139 23887
+ 23888 17
= 23889 1
+ 23876 5
+ 64 23891
+ 23887 17
+ 2139 23893
= 23894 11514
= 23893 1
+ 23875 5
+ 23857 23897
+ 23886 17
+ 23879 23899
+ 23879 1
= 23900 23901
= 23899 1
+ 23874 5
+ 23858 23904
+ 23885 17
+ 23880 23906
+ 23880 1
= 23907 23908
= 23906 1
+ 23862 5
+ 23861 23911
+ 23884 17
+ 23883 23913
+ 23883 1
= 23914 23915
= 23913 1
+ 5 11515
+ 17 23918
+ 112 25
+ 17 113
= 23920 23921
spec 18485 5 18486
spec 23922 11515 23923
+ 11515 5
+ 17 23925
+ 14289 17
+ 112 23927
= 23928 113
+ 1 14289
= 16522 23930
spec 15 11515 2753
spec 23931 5 23932
refl 23926
law 23934
subst 23929 23925 23918 23933 23935
+ 23884 1
+ 112 16522
= 23937 23938
spec 18502 11515 18503
spec 23939 5 23940
subst 23917 23926 23919 23936 23941
subst 23917 23919 23863 23924 23942
refl 23912
law 23944
subst 23916 23911 23863 23943 23945
+ 23885 1
+ 23883 23937
= 23947 23948
* 359 359
* 127 23950
* 17 23951
+ 23952 5
+ 23953 1
+ 23952 8
= 23954 23955
all 23956
spec 23 23861 2753
spec 23957 23862 23958
spec 23949 5 23959
subst 23910 23912 23864 23946 23960
refl 23905
law 23962
subst 23909 23904 23864 23961 23963
+ 23886 1
+ 23880 23947
= 23965 23966
+ 17800 1
+ 17789 8
= 23968 23969
all 23970
spec 23 23858 2753
spec 23971 23874 23972
spec 23967 5 23973
subst 23903 23905 23865 23964 23974
refl 23898
law 23976
subst 23902 23897 23865 23975 23977
+ 23887 1
+ 23879 23965
= 23979 23980
* 17 1009
+ 23982 5
+ 23983 1
+ 23982 8
= 23984 23985
all 23986
spec 23 23857 2753
spec 23987 23875 23988
spec 23981 5 23989
subst 23896 23898 23866 23978 23990
refl 23892
law 23992
subst 23895 23891 23866 23991 23993
+ 23888 1
+ 2139 23979
= 23995 23996
+ 23925 1
+ 11515 8
= 23998 23999
all 24000
spec 23 64 2753
spec 24001 23876 24002
spec 23997 5 24003
subst 23890 23892 23867 23994 24004
= 23871 42
= 23870 1
+ 23858 17
+ 64 24008
* 24009 7710
+ 23880 112
+ 2139 24011
* 24012 18477
= 24013 1
+ 64 23857
+ 24015 23875
+ 2139 23879
+ 24017 1
+ 2139 23901
= 24018 24019
spec 24001 23857 24002
spec 24020 23875 24021
* 64 7710
* 24008 7710
+ 24023 24024
* 2139 18477
* 24011 18477
+ 24026 24027
= 24028 1
+ 24015 24024
+ 24017 24027
= 24031 24018
= 24027 1
+ 23858 23861
+ 24034 23862
+ 23880 23883
+ 24036 1
+ 23880 23915
= 24037 24038
spec 23971 23861 23972
spec 24039 23862 24040
* 23858 7710
* 17 7710
+ 24042 24043
* 23880 18477
* 112 18477
+ 24045 24046
= 24047 1
+ 24034 24043
+ 24036 24046
= 24050 24037
= 24046 1
+ 9914 11515
+ 9916 14289
= 24054 23930
refl 24053
law 24056
subst 24055 9914 17 9922 24057
spec 9934 112 9940
subst 24052 24053 23862 24058 24059
refl 24049
law 24061
subst 24051 24043 23862 24060 24062
+ 1 24046
= 24047 24064
= 24045 1
* 23858 51
* 23858 112
+ 24067 24068
* 23880 51
* 23880 127
+ 24070 24071
= 24072 1
+ 23858 24068
+ 23880 24071
= 24075 23908
= 24071 1
* 11515 112
* 1 24078
* 14289 127
* 5 24080
= 24081 59
* 14289 1
* 112 9563
= 24083 24084
spec 17850 112 17851
spec 24085 112 24086
refl 24079
law 24088
subst 24082 24078 23860 24087 24089
* 23880 1
* 5 24083
= 24091 24092
spec 85 11515 18366
spec 24093 112 24094
subst 24077 24079 23861 24090 24095
refl 24074
law 24097
subst 24076 24068 23861 24096 24098
+ 1 24071
= 24072 24100
spec 53 23858 2753
refl 24069
law 24103
subst 24101 24067 23858 24102 24104
subst 24073 24074 24034 24099 24105
* 23880 219
+ 24070 24091
= 24107 24108
* 17789 8
* 17789 5
* 17789 1
+ 24111 24112
= 24110 24113
all 24114
spec 74 23858 2753
spec 24115 51 24116
spec 24109 112 24117
subst 24066 24069 24034 24106 24118
refl 24044
law 24120
subst 24065 24042 24034 24119 24121
subst 24048 24049 24035 24063 24122
* 24011 1
+ 24091 313
= 24124 24125
* 17800 1
+ 24112 59
= 24127 24128
all 24129
spec 80 23858 2753
spec 24130 17 24131
spec 24126 7710 24132
subst 24033 24044 24035 24123 24133
subst 24033 24035 23875 24041 24134
refl 24030
law 24136
subst 24032 24024 23875 24135 24137
+ 1 24027
= 24028 24139
= 24026 1
* 64 51
* 64 112
+ 24142 24143
* 2139 51
* 2139 127
+ 24145 24146
= 24147 1
+ 64 24143
+ 2139 24146
= 24150 11514
* 2139 1
* 5 70
= 24152 24153
spec 85 5 18366
spec 24154 112 24155
refl 24149
law 24157
subst 24151 24143 23857 24156 24158
+ 1 24146
= 24147 24160
spec 53 64 2753
refl 24144
law 24163
subst 24161 24142 64 24162 24164
subst 24148 24149 24015 24159 24165
* 2139 219
+ 24145 24152
= 24167 24168
* 11515 8
* 11515 5
* 11515 1
+ 24171 24172
= 24170 24173
all 24174
spec 74 64 2753
spec 24175 51 24176
spec 24169 112 24177
subst 24141 24144 24015 24166 24178
refl 24025
law 24180
subst 24140 24023 24015 24179 24181
subst 24029 24030 24016 24138 24182
* 24012 1
+ 24152 24124
= 24184 24185
* 23925 1
+ 24172 59
= 24187 24188
all 24189
spec 80 64 2753
spec 24190 24008 24191
spec 24186 7710 24192
subst 24014 24025 24016 24183 24193
subst 24014 24016 23877 24022 24194
* 24009 231
* 24012 357
= 24197 24184
refl 24196
law 24199
subst 24198 231 7710 7745 24200
* 1 357
= 23870 24202
= 23869 1
+ 64 23858
+ 24205 17
+ 2139 23880
+ 24207 1
+ 2139 23908
= 24208 24209
spec 24001 23858 24002
spec 24210 17 24211
= 23869 11617
= 23868 1
* 1 23918
* 5 25
+ 2139 59
= 24216 24217
spec 73 5 23328
spec 24218 11515 24219
= 23868 59
= 386 1
= 386 42
spec 18370 17 18371
refl 687
law 24225
subst 24223 279 11515 24224 24226
subst 24222 23925 23918 23933 24227
refl 690
law 24229
subst 24221 687 23918 24228 24230
subst 24214 24215 24205 24220 24231
refl 691
law 24233
subst 24213 690 24205 24232 24234
subst 24204 24206 24009 24212 24235
refl 692
law 24237
subst 24203 691 24009 24236 24238
subst 24007 24196 24010 24201 24239
subst 24007 24010 23877 24195 24240
refl 693
law 24242
subst 24006 692 23877 24241 24243
subst 23873 23878 23867 24005 24244
subst 23872 693 23867 24245 24243
+ 23861 23918
+ 23858 24247
+ 23857 24248
+ 64 24249
+ 17 24250
+ 17 14289
+ 23883 24252
+ 23880 24253
+ 23879 24254
+ 2139 24255
+ 112 24256
= 24257 1
+ 17 24249
+ 64 24259
+ 112 24255
+ 2139 24261
= 24262 11514
= 24261 1
+ 17 24248
+ 23857 24265
+ 112 24254
+ 23879 24267
= 24268 23901
= 24267 1
+ 17 24247
+ 23858 24271
+ 112 24253
+ 23880 24273
= 24274 23908
= 24273 1
+ 23861 23919
+ 112 24252
+ 23883 24278
= 24279 23915
refl 24277
law 24281
subst 24280 23919 23863 23924 24282
+ 112 23915
+ 23883 113
= 24284 24285
spec 18485 23861 18486
spec 24286 23918 24287
subst 24276 24277 23864 24283 24288
refl 24272
law 24290
subst 24275 24271 23864 24289 24291
+ 112 23908
+ 23880 113
= 24293 24294
spec 18485 23858 18486
spec 24295 24247 24296
subst 24270 24272 23865 24292 24297
refl 24266
law 24299
subst 24269 24265 23865 24298 24300
+ 112 23901
+ 23879 113
= 24302 24303
spec 18485 23857 18486
spec 24304 24248 24305
subst 24264 24266 23866 24301 24306
refl 24260
law 24308
subst 24263 24259 23866 24307 24309
+ 112 11514
+ 2139 113
= 24311 24312
spec 18485 64 18486
spec 24313 24249 24314
subst 24258 24260 23867 24310 24315
= 23855 113
= 23854 1
+ 1 1209
+ 51 24319
* 24320 23918
+ 5 1969
+ 51 24322
* 24323 24252
= 24324 1
+ 23857 24034
+ 64 24326
+ 23918 24327
+ 23879 24036
+ 2139 24329
+ 24252 24330
= 24331 1
+ 23861 11515
+ 23858 24333
+ 23857 24334
+ 64 24335
+ 5 24336
+ 23883 14289
+ 23880 24338
+ 23879 24339
+ 2139 24340
+ 17 24341
= 24342 1
+ 5 24335
+ 64 24344
+ 17 24340
+ 2139 24346
= 24347 11514
= 24346 1
+ 5 24334
+ 23857 24350
+ 17 24339
+ 23879 24352
= 24353 23901
= 24352 1
+ 5 24333
+ 23858 24356
+ 17 24338
+ 23880 24358
= 24359 23908
+ 17 23915
+ 23883 25
= 24361 24362
spec 23507 23861 23508
spec 24363 11515 24364
refl 24357
law 24366
subst 24360 24356 24247 24365 24367
+ 17 23908
+ 23880 25
= 24369 24370
spec 23507 23858 23508
spec 24371 24333 24372
subst 24355 24357 24248 24368 24373
refl 24351
law 24375
subst 24354 24350 24248 24374 24376
+ 17 23901
+ 23879 25
= 24378 24379
spec 23507 23857 23508
spec 24380 24334 24381
subst 24349 24351 24249 24377 24382
refl 24345
law 24384
subst 24348 24344 24249 24383 24385
+ 17 11514
+ 2139 25
= 24387 24388
spec 23507 64 23508
spec 24389 24335 24390
subst 24343 24345 24250 24386 24391
+ 11515 24327
+ 5 24393
+ 14289 24330
+ 17 24395
= 24396 25
= 24395 1
+ 11515 24326
+ 64 24399
+ 14289 24329
+ 2139 24401
= 24402 11514
= 24401 1
+ 11515 24034
+ 23857 24405
+ 14289 24036
+ 23879 24407
= 24408 23901
= 24407 1
+ 11515 23861
+ 23858 24411
+ 14289 23883
+ 23880 24413
= 24414 23908
spec 23931 23861 23932
refl 24412
law 24417
subst 24415 24411 24333 24416 24418
+ 14289 23908
+ 23880 16522
= 24420 24421
+ 17788 8
+ 17788 1
+ 5 24424
= 24423 24425
all 24426
spec 34 11515 2753
spec 24427 23858 24428
spec 24422 23861 24429
subst 24410 24412 24334 24419 24430
refl 24406
law 24432
subst 24409 24405 24334 24431 24433
+ 14289 23901
+ 23879 16522
= 24435 24436
spec 24427 23857 24428
spec 24437 24034 24438
subst 24404 24406 24335 24434 24439
refl 24400
law 24441
subst 24403 24399 24335 24440 24442
+ 14289 11514
+ 2139 16522
= 24444 24445
spec 24427 64 24428
spec 24446 24326 24447
subst 24398 24400 24336 24443 24448
refl 24394
law 24450
subst 24397 24393 24336 24449 24451
+ 24252 1
+ 17 16522
= 24453 24454
spec 23189 11515 23190
spec 24455 24327 24456
subst 24332 24394 24337 24452 24457
subst 24332 24337 24250 24392 24458
* 51 23918
* 24319 23918
+ 24460 24461
* 51 24252
* 24322 24252
+ 24463 24464
= 24465 1
+ 23918 24461
+ 24252 24464
= 24468 24453
= 24464 1
+ 23857 23861
+ 24205 24471
+ 23879 23883
+ 24207 24473
= 24474 1
+ 23858 24471
+ 64 24476
+ 23880 24473
+ 2139 24478
= 24479 11514
+ 23880 23901
+ 23879 23908
= 24481 24482
+ 17789 1
+ 5 24484
= 23969 24485
all 24486
spec 34 23858 2753
spec 24487 23857 24488
spec 24483 23861 24489
refl 24477
law 24491
subst 24480 24476 24326 24490 24492
spec 24210 24471 24211
subst 24475 24477 24327 24493 24494
* 1209 23918
+ 24215 24496
* 5 24252
* 1969 24252
+ 24498 24499
= 24500 1
+ 24205 24496
+ 24207 24499
= 24503 24208
= 24499 1
* 1209 5
* 1209 11515
+ 24506 24507
* 1969 17
* 1969 14289
+ 24509 24510
= 24511 1
+ 23857 24507
+ 23879 24510
= 24514 23901
= 24510 1
* 112 11515
* 1 24517
* 127 14289
* 5 24519
= 24520 59
= 24519 1
* 279 112
* 385 127
= 24524 17191
refl 24523
law 24526
subst 24525 279 11515 24224 24527
= 1 24524
* 385 1
* 127 313
= 24530 24531
spec 18380 17 18381
spec 24532 112 24533
subst 24529 24523 24517 24534 24527
subst 24522 24523 24078 24528 24535
subst 24522 24078 23860 24087 24536
refl 24518
law 24538
subst 24521 24517 23860 24537 24539
spec 18365 11515 18367
subst 24516 24518 23861 24540 24541
refl 24513
law 24543
subst 24515 24507 23861 24542 24544
+ 1 24510
= 24511 24546
= 24509 1
* 1 148
* 5 146
= 24550 59
spec 18370 5 18371
refl 24549
law 24553
subst 24551 148 1921 24552 24554
spec 18365 5 18367
subst 24548 24549 23857 24555 24556
refl 24508
law 24558
subst 24547 24506 23857 24557 24559
subst 24512 24513 24471 24545 24560
* 1969 25
+ 24509 18363
= 24562 24563
* 13540 8
* 13540 5
* 13540 1
+ 24566 24567
= 24565 24568
all 24569
spec 74 1209 2753
spec 24570 5 24571
spec 24564 11515 24572
subst 24505 24508 24471 24561 24573
refl 24502
law 24575
subst 24504 24496 24471 24574 24576
+ 1 24499
= 24500 24578
refl 24497
law 24580
subst 24579 24215 24205 24220 24581
subst 24501 24502 24472 24577 24582
* 24322 1
+ 59 18363
= 24584 24585
spec 79 1209 23354
spec 24586 23918 24587
subst 24470 24497 24472 24583 24588
subst 24470 24472 24327 24495 24589
refl 24467
law 24591
subst 24469 24461 24327 24590 24592
+ 1 24464
= 24465 24594
= 24463 1
* 51 11515
+ 452 24597
* 51 14289
+ 3631 24599
= 24600 1
+ 5 24597
+ 17 24599
= 24603 25
spec 56 11515 2753
refl 24602
law 24606
subst 24604 24597 11515 24605 24607
+ 1 24599
= 24600 24609
refl 24598
law 24611
subst 24610 452 5 14253 24612
subst 24601 24602 23918 24608 24613
* 51 25
+ 3631 55
= 24615 24616
* 51 8
+ 452 55
= 24618 24619
all 24620
spec 74 51 2753
spec 24621 5 24622
spec 24617 11515 24623
subst 24596 24598 23918 24614 24624
refl 24462
law 24626
subst 24595 24460 23918 24625 24627
subst 24466 24467 24328 24593 24628
* 24323 1
+ 55 24584
= 24630 24631
spec 9991 24319 9992
spec 24632 23918 24633
subst 24325 24462 24328 24629 24634
subst 24325 24328 24250 24459 24635
* 24320 687
* 24323 386
= 24638 24630
refl 24637
law 24640
subst 24639 687 23918 24228 24641
* 1 386
= 23854 24643
= 878 1
+ 24319 51
+ 24322 51
= 24647 1
+ 51 1209
+ 1 24649
+ 5 219
+ 51 8
= 24651 24652
spec 34 1 2753
spec 33 51 24654
spec 24653 1209 24655
+ 1209 51
+ 1 24657
+ 1969 51
+ 5 24659
= 24660 8
+ 1 1969
= 13535 24662
spec 15 1209 2753
spec 24663 51 24664
refl 24658
law 24666
subst 24661 24657 24649 24665 24667
+ 24322 1
+ 5 13535
= 24669 24670
spec 22 1209 23225
spec 24671 51 24672
subst 24648 24658 24650 24668 24673
subst 24648 24650 24320 24656 24674
s 24319
= 1 24647
+ 24319 0
s 24678
+ 24322 0
s 24680
= 24681 193
add0 24319
law 24683
refl 24679
law 24685
subst 24682 24678 24319 24684 24686
addS 24319 0
law 24688
subst 24648 24679 24676 24687 24689
refl 24646
law 24691
subst 24677 24646 24676 24690 24692
= 878 193
= 365 1
* 7710 1
* 18477 5
= 24697 1
+ 55 313
+ 452 395
= 24700 1
+ 1 313
+ 5 395
= 24703 8
refl 24702
law 24705
subst 24704 313 1209 18372 24706
+ 1 395
= 24700 24708
refl 24699
law 24710
subst 24709 55 1 14067 24711
subst 24701 24702 24319 24707 24712
* 18477 1
+ 55 9563
= 24714 24715
spec 9991 112 9992
spec 24716 1 24717
subst 24698 24699 24319 24713 24718
= 365 64
refl 236
law 24721
subst 24720 231 7710 7745 24722
subst 24695 24696 24319 24719 24723
refl 686
law 24725
subst 24694 236 24319 24724 24726
subst 24645 24676 24646 24693 24727
subst 24645 24646 24320 24675 24728
refl 688
law 24730
subst 24644 686 24320 24729 24731
subst 24318 24637 24321 24642 24732
subst 24318 24321 24250 24636 24733
refl 689
law 24735
subst 24317 688 24250 24734 24736
subst 23856 24251 23867 24316 24737
subst 23856 23867 693 24246 24738
gen 24739
gen 24740
gen 24741
gen 24742
mp 698 23853 24743
intro 24744
imp 253 22672
all 24746
imp 24747 89
all 24748
imp 24749 89
imp 204 24750
all 24751
spec 24751 1 2753
mp 92 24753 14017
intro 24754
imp 235 22672
all 24756
imp 24757 89
all 24758
imp 24759 89
imp 336 24760
imp 24751 24761
all 24762
imp 7418 676
all 24764
imp 24765 89
all 24766
imp 24767 89
imp 97 24768
ind 24751
* 6 112
s 24771
* 24772 1
* 472 0
s 24774
= 24773 24775
imp 24776 89
all 24777
imp 24778 89
imp 7418 24779
all 24780
spec 24766 0 2753
mp 24781 24782 7442
intro 24783
intro 24784
mp 24769 24770 24785
spec 22231 5 22232
mp 102 24787 22234
mp 336 24788 2753
mp 204 2753 24789
= 7 357
imp 24791 89
all 24792
imp 24793 89
* 21739 17
s 24795
= 22682 24796
imp 24797 89
all 24798
imp 24799 89
imp 24794 24800
all 24801
imp 24802 89
all 24803
imp 24804 89
* 630 5
= 24806 22868
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
all 24811
* 752 5
= 24813 22879
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 278 24820
imp 7778 24821
imp 21737 24822
imp 2230 24823
imp 7104 21783
imp 223 24825
all 24826
* 897 5
s 22904
= 24828 24829
imp 24830 89
all 24831
imp 24832 89
imp 24833 89
all 24834
imp 24835 89
imp 336 24836
imp 10675 24837
imp 24827 24838
imp 1451 24839
all 24840
= 59 902
imp 24842 89
all 24843
imp 24844 89
imp 614 24845
imp 223 24846
all 24847
* 930 5
* 21047 1
s 24850
= 24849 24851
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
imp 336 24858
imp 625 24859
imp 24848 24860
imp 2760 24861
all 24862
all 24863
spec 646 112 2753
spec 24864 17 24865
spec 24841 17 24866
spec 24824 5 24867
mp 610 24868 2753
mp 621 24869 2753
mp 11310 24870 11337
mp 952 24871 2753
= 7 360
imp 24873 89
all 24874
imp 24875 89
* 23009 17
s 24877
= 23037 24878
imp 24879 89
all 24880
imp 24881 89
imp 24876 24882
all 24883
imp 24884 89
all 24885
imp 24886 89
= 7 1001
imp 24888 89
all 24889
imp 24890 89
* 21982 1
* 22013 17
s 24893
= 24892 24894
imp 24895 89
all 24896
imp 24897 89
imp 24891 24898
all 24899
imp 24900 89
all 24901
imp 24902 89
* 127 24878
+ 24904 17
* 23009 24905
s 24906
= 23037 24907
imp 24908 89
all 24909
imp 24910 89
imp 24876 24911
all 24912
* 17 22868
+ 24914 1
spec 24901 24915 2753
* 930 1
= 24917 5
imp 24918 89
all 24919
imp 24920 89
s 23111
* 22731 24922
* 112 24922
+ 24924 5
* 21739 24925
s 24926
= 1 24907
* 23009 1
s 24929
* 127 24930
+ 24931 1
* 23009 24932
s 24933
* 23011 24930
= 24934 24935
* 22013 1
s 24937
* 5 24938
+ 24939 1
* 22013 24940
s 24941
* 22013 5
s 24943
* 24944 24938
= 24942 24945
all 24946
spec 657 21739 2753
spec 24947 112 24948
spec 24936 5 24949
refl 24927
law 24951
subst 24928 24927 24923 24950 24952
imp 7475 89
* 23011 24878
= 23037 24955
imp 24956 89
all 24957
imp 24958 89
* 22013 359
s 24960
= 24917 24961
imp 24962 89
all 24963
imp 24964 89
* 24961 5
= 24917 24966
imp 24967 89
all 24968
imp 24969 89
imp 24965 24970
= 22961 17
imp 24972 89
all 24973
imp 24974 89
= 22961 69
imp 24976 89
all 24977
imp 24978 89
imp 24975 24979
all 24980
* 193 750
s 24982
spec 540 24983 2753
spec 24981 22731 24984
spec 24971 24922 24985
= 24892 24961
imp 24987 89
all 24988
imp 24989 89
imp 9010 24990
spec 24991 1 2753
spec 210 1 2753
spec 209 127 24993
spec 217 1 2753
spec 216 127 24995
mp 24876 24996 2753
mp 2296 24994 24997
mp 24954 24998 2753
mp 394 24992 24999
mp 23041 24986 25000
mp 24959 2753 25001
intro 25002
* 22013 112
s 25004
* 24961 25005
= 24892 25006
imp 25007 89
all 25008
imp 25009 89
subst 1748 1 127 2753 7033
* 1001 902
s 25012
* 25013 1
= 25014 5
imp 25015 89
all 25016
imp 25017 89
* 24922 22731
= 1 24955
* 23011 1
* 1 23011
= 25021 25022
spec 66 22731 2753
spec 25023 24922 25024
refl 24923
law 25026
subst 25020 24923 25019 25025 25027
* 21017 1
= 25029 24878
imp 25030 89
all 25031
imp 25032 89
= 25014 25005
imp 25034 89
all 25035
imp 25036 89
* 25005 5
= 25014 25038
imp 25039 89
all 25040
imp 25041 89
imp 25037 25042
* 3524 935
s 25044
* 25045 1
= 25046 17
imp 25047 89
all 25048
imp 25049 89
= 25046 69
imp 25051 89
all 25052
imp 25053 89
imp 25050 25054
all 25055
spec 540 20988 2753
spec 25056 24922 25057
spec 25043 22731 25058
* 20988 17
= 25060 24922
spec 25031 17 2753
mp 25061 25062 2753
intro 25063
mp 25033 25059 25064
subst 25018 25019 24923 25028 25065
subst 25010 127 1 25011 25066
mp 24959 2753 25067
intro 25068
mp 24954 25003 25069
intro 25070
dne 25071
subst 24921 24923 24927 24953 25072
intro 25073
gen 25074
mp 24913 24916 25075
intro 25076
mp 24903 2753 25077
intro 25078
gen 25079
mp 24809 2753 25080
intro 25081
dne 25082
mp 24887 2753 25083
intro 25084
gen 25085
mp 24812 24872 25086
intro 25087
dne 25088
mp 24805 2753 25089
intro 25090
gen 25091
mp 24749 24790 25092
intro 25093
dne 25094
intro 25095
intro 25096
gen 25097
mp 24763 24786 25098
mp 24752 24755 25099
intro 25100
intro 25101
gen 25102
gen 25103
mp 685 24745 25104
intro 25105
s 148
* 17 25107
+ 25108 5
* 112 25109
s 25110
= 25111 1
* 17 17
* 5 25113
* 1 25114
+ 14038 2139
+ 25115 25116
+ 51 25117
s 279
* 25119 25107
= 1 25120
= 25120 1
+ 51 2139
+ 51 14038
* 25123 25124
+ 51 11515
+ 51 1921
* 25126 25127
= 25128 1
+ 25115 2139
+ 25124 25130
* 5 23860
+ 25132 11515
+ 25127 25133
= 25134 1
+ 14038 25130
+ 51 25136
+ 1921 25133
+ 51 25138
= 25139 219
+ 25132 1
+ 1921 25141
+ 1921 1
+ 25132 25143
= 25142 25144
+ 17821 8
+ 5 17893
= 25146 25147
all 25148
spec 34 14038 2753
spec 25149 25115 25150
spec 25145 2139 25151
refl 25137
law 25153
subst 25140 25136 25117 25152 25154
+ 25127 1
+ 51 25143
= 25156 25157
+ 9987 1
= 25159 24652
all 25160
spec 23 51 2753
spec 25161 14038 25162
spec 25158 25130 25163
subst 25135 25137 25118 25155 25164
* 51 25124
* 2139 25124
+ 25166 25167
* 51 25127
* 11515 25127
+ 25169 25170
= 25171 1
+ 25124 25167
+ 25127 25170
= 25174 25156
= 25170 1
+ 2139 25115
spec 11518 25115 11519
* 2139 14038
+ 24145 25179
* 11515 51
* 11515 1921
+ 25181 25182
= 25183 1
+ 2139 25179
+ 11515 25182
= 25186 11516
= 25182 1
* 1 25113
* 5 25189
* 5 23859
* 17 25191
= 25192 1
* 64 25113
spec 24154 25113 24155
* 59 25113
* 69 23859
* 1 23859
= 25197 25198
spec 66 5 2753
spec 14129 1 25200
refl 25196
law 25202
subst 25199 59 64 25201 25203
= 1 25197
* 148 1
* 112 59
= 25206 25207
all 25208
spec 86 5 2753
spec 25209 1 25210
spec 84 25113 25211
subst 25205 25196 25190 25212 25203
subst 25193 25196 25194 25204 25213
subst 25193 25194 25115 25195 25214
* 17 14038
* 5 25216
* 112 1921
* 17 25218
= 25219 70
= 25218 1
* 14038 17
* 1921 1
* 5 313
= 25223 25224
spec 85 17 18366
spec 25225 17 25226
* 70 17
* 148 112
= 25229 1209
refl 25228
law 25231
subst 25230 70 14038 14131 25232
= 1 25229
spec 17850 1 17851
spec 25208 17 25235
subst 25234 25228 25216 25236 25232
subst 25221 25228 25222 25233 25237
subst 25221 25222 25189 25227 25238
refl 25217
law 25240
subst 25220 25216 25189 25239 25241
* 17 313
= 24172 25243
spec 25209 17 25210
spec 25244 14038 25245
subst 25188 25217 25190 25242 25246
subst 25188 25190 25115 25215 25247
refl 25185
law 25249
subst 25187 25179 25115 25248 25250
+ 1 25182
= 25183 25252
spec 53 2139 2753
refl 25180
law 25255
subst 25253 24145 2139 25254 25256
subst 25184 25185 25177 25251 25257
* 11515 219
+ 25181 24172
= 25259 25260
* 14289 8
* 14289 5
+ 25263 24083
= 25262 25264
all 25265
spec 74 2139 2753
spec 25266 51 25267
spec 25261 14038 25268
subst 25176 25180 25177 25258 25269
subst 25176 25177 25130 25178 25270
refl 25173
law 25272
subst 25175 25167 25130 25271 25273
+ 1 25170
= 25171 25275
= 25169 1
* 51 51
* 51 14038
+ 25278 25279
* 51 1921
+ 25278 25281
= 25282 1
+ 51 25279
+ 51 25281
= 25285 219
spec 56 14038 2753
refl 25284
law 25288
subst 25286 25279 14038 25287 25289
+ 1 25281
= 25282 25291
spec 56 51 2753
refl 25280
law 25294
subst 25292 25278 51 25293 25295
subst 25283 25284 25124 25290 25296
* 51 219
+ 25278 55
= 25298 25299
spec 24621 51 24622
spec 25300 14038 25301
subst 25277 25280 25124 25297 25302
refl 25168
law 25304
subst 25276 25166 25124 25303 25305
subst 25172 25173 25131 25274 25306
* 25126 1
+ 55 24172
= 25308 25309
spec 9991 2139 9992
spec 25310 25124 25311
subst 25129 25168 25131 25307 25312
subst 25129 25131 25118 25165 25313
* 25123 648
* 25126 25107
= 25316 25308
= 25107 1
+ 14038 51
+ 1 1921
= 25143 25320
spec 15 14038 2753
spec 25321 51 25322
s 14038
+ 1921 51
= 1 25325
= 25325 1
+ 14038 0
s 25328
+ 1921 0
s 25330
= 25331 193
add0 14038
law 25333
refl 25329
law 25335
subst 25332 25328 14038 25334 25336
addS 14038 0
law 25338
subst 25327 25329 25324 25337 25339
refl 25319
law 25341
subst 25326 25319 25324 25340 25342
= 25107 193
refl 648
law 25345
subst 25344 70 14038 14131 25346
subst 25318 25324 25319 25343 25347
subst 25318 25319 25124 25323 25348
refl 25315
law 25350
subst 25317 648 25124 25349 25351
* 1 25107
= 25120 25353
= 25119 1
+ 2139 51
spec 11518 51 11519
s 2139
+ 11515 51
= 1 25359
= 25359 1
+ 2139 0
s 25362
+ 11515 0
s 25364
= 25365 193
add0 2139
law 25367
refl 25363
law 25369
subst 25366 25362 2139 25368 25370
addS 2139 0
law 25372
subst 25361 25363 25358 25371 25373
refl 25356
law 25375
subst 25360 25356 25358 25374 25376
= 25119 193
refl 653
law 25379
subst 25378 69 2139 11509 25380
subst 25355 25358 25356 25377 25381
subst 25355 25356 25123 25357 25382
refl 654
law 25384
subst 25354 653 25123 25383 25385
subst 25122 25315 25125 25352 25386
subst 25122 25125 25118 25314 25387
subst 25121 654 25118 25388 25385
+ 25117 51
+ 1921 11515
+ 25132 25391
+ 25392 51
= 25393 1
+ 51 25116
+ 25115 25395
+ 25132 219
+ 51 25141
= 25397 25398
* 17 23882
+ 25400 8
+ 25400 1
+ 5 25402
= 25401 25403
all 25404
spec 34 25115 2753
spec 25405 51 25406
spec 25399 25116 25407
+ 25116 51
+ 25115 25409
+ 25391 51
+ 25132 25411
= 25412 25141
= 25411 1
+ 14038 25123
+ 1921 219
= 25416 25157
spec 25149 51 25150
spec 25417 2139 25418
+ 14038 25356
+ 1921 25359
= 25421 25143
refl 25420
law 25423
subst 25422 25356 25123 25357 25424
+ 25391 1
+ 1921 11516
= 25426 25427
+ 17821 5
+ 25429 1
= 25430 25146
all 25431
spec 23 14038 2753
spec 25432 2139 25433
spec 25428 51 25434
subst 25414 25420 25415 25425 25435
subst 25414 25415 25395 25419 25436
refl 25410
law 25438
subst 25413 25409 25395 25437 25439
+ 25392 1
+ 25132 25426
= 25441 25442
+ 25400 5
+ 25444 1
= 25445 25401
all 25446
spec 23 25115 2753
spec 25447 25116 25448
spec 25443 51 25449
subst 25394 25410 25396 25440 25450
subst 25394 25396 25118 25408 25451
s 25117
= 1 25393
+ 25117 0
s 25455
+ 25392 0
s 25457
= 25458 193
add0 25117
law 25460
refl 25456
law 25462
subst 25459 25455 25117 25461 25463
addS 25117 0
law 25465
subst 25394 25456 25453 25464 25466
refl 25390
law 25468
subst 25454 25390 25453 25467 25469
= 25111 193
= 25110 1
* 1 2139
+ 25473 5
+ 1 25474
* 17 25475
* 5 11515
+ 25477 17
+ 5 25478
* 112 25479
= 25480 1
* 17 25474
+ 70 25482
* 112 25478
+ 148 25484
= 25485 1
+ 14038 25482
+ 1921 25484
= 25488 25143
= 25484 1
* 17 25473
+ 25491 69
* 112 25477
+ 25493 279
= 25494 1
+ 25115 69
+ 25132 279
= 25497 25141
refl 25496
law 25499
subst 25498 69 2139 11509 25500
= 25494 11628
= 25493 1
* 17 2139
* 1 25504
* 5 24517
= 25506 59
= 24517 1
* 2139 17
spec 25244 17 25245
* 69 17
= 24523 1209
refl 25511
law 25513
subst 25512 69 2139 11509 25514
= 1 24523
* 279 1
* 112 70
= 25517 25518
spec 17850 5 17851
spec 25519 17 25520
subst 25516 25511 25504 25521 25514
subst 25508 25511 25509 25515 25522
subst 25508 25509 25114 25510 25523
refl 25505
law 25525
subst 25507 25504 25114 25524 25526
* 14038 2139
spec 25225 2139 25226
* 70 2139
* 148 11515
= 25531 23858
refl 25530
law 25533
subst 25532 70 14038 14131 25534
= 1 25531
spec 25208 2139 25235
subst 25536 25530 25491 25537 25534
subst 25503 25530 25528 25535 25538
subst 25503 25528 25505 25529 25539
subst 25503 25505 25115 25527 25540
refl 25492
law 25542
subst 25502 25491 25115 25541 25543
subst 25495 25496 25130 25501 25544
+ 25477 1
* 112 25546
+ 25493 313
= 25547 25548
spec 9938 25473 9939
spec 25549 5 25550
subst 25490 25492 25130 25545 25551
refl 25487
law 25553
subst 25489 25482 25130 25552 25554
+ 1 25484
= 25485 25556
refl 25483
law 25558
subst 25557 70 14038 14131 25559
subst 25486 25487 25136 25555 25560
spec 9938 1 9939
spec 23291 25474 25562
subst 25481 25483 25136 25561 25563
subst 25481 25136 25117 25152 25564
= 25110 313
= 25109 1
+ 25474 1
+ 25478 5
= 25569 1
+ 25473 13
+ 25477 8
+ 5 25546
= 25572 25573
* 17 14289
+ 25575 8
+ 25575 1
+ 5 25577
= 25576 25578
all 25579
spec 34 25473 2753
spec 25580 1 25581
spec 25574 5 25582
+ 25473 8
+ 25477 18
= 25585 25546
refl 25584
law 25587
subst 25586 8 13 23466 25588
+ 25478 1
+ 25477 25
= 25590 25591
+ 25575 5
+ 25593 1
= 25594 25576
all 25595
spec 23 25473 2753
spec 25596 5 25597
spec 25592 1 25598
subst 25570 25584 25571 25589 25599
subst 25570 25571 25475 25583 25600
= 25109 13
= 25108 1
* 5 25124
* 17 25127
= 25605 1
+ 5 25473
spec 11640 25473 11641
* 5 14038
+ 23276 25609
* 17 1921
+ 9914 25611
= 25612 1
+ 5 25609
+ 17 25611
= 25615 25
= 25611 1
* 64 17
spec 24154 17 24155
* 59 17
* 69 112
= 25621 1209
refl 25620
law 25623
subst 25622 59 64 25201 25624
= 1 25621
spec 84 17 25211
subst 25626 25620 25609 25627 25624
subst 25617 25620 25618 25625 25628
subst 25617 25618 25473 25619 25629
refl 25614
law 25631
subst 25616 25609 25473 25630 25632
+ 1 25611
= 25612 25634
refl 25610
law 25636
subst 25635 23276 5 18181 25637
subst 25613 25614 25607 25633 25638
spec 23307 14038 23308
subst 25606 25610 25607 25639 25640
subst 25606 25607 25474 25608 25641
= 25108 70
refl 649
law 25644
subst 25643 648 25124 25349 25645
subst 25603 25604 25474 25642 25646
refl 650
law 25648
subst 25602 649 25474 25647 25649
subst 25567 25568 25475 25601 25650
refl 651
law 25652
subst 25566 650 25475 25651 25653
subst 25472 25476 25117 25565 25654
refl 652
law 25656
subst 25471 651 25117 25655 25657
subst 25112 25453 25390 25470 25658
subst 25112 25390 25118 25452 25659
subst 25112 25118 654 25389 25660
gen 25661
gen 25662
gen 25663
mp 658 25106 25664
intro 25665
* 20376 5
* 20988 1
s 25668
= 25667 25669
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
= 58 359
imp 25677 89
all 25678
spec 21736 193 2753
spec 229 1 2753
mp 229 25680 25681
imp 848 186
imp 9562 25683
spec 7431 17 7432
spec 25684 112 25685
+ 193 5
= 25687 17
spec 251 5 2753
+ 6 17
= 25690 1
+ 51 13
+ 168 5
= 1 25693
= 25693 1
+ 11613 5
= 25696 1
+ 51 18
= 25698 219
refl 24652
law 25700
subst 25699 8 13 23466 25701
+ 11613 1
+ 51 25
= 25703 25704
spec 25161 5 25162
spec 25705 1 25706
subst 25697 24652 25692 25702 25707
= 25693 13
refl 7
law 25710
subst 25709 6 9987 11662 25711
subst 25695 25159 25692 25708 25712
subst 25694 7 25692 25713 25711
+ 219 5
spec 25161 1 25162
spec 25160 5 25716
= 25690 42
refl 25687
law 25719
subst 25718 193 219 14074 25720
subst 25691 25715 25692 25717 25721
subst 25691 25692 7 25714 25722
subst 25691 7 17 2753 25723
mp 25688 25689 25724
intro 25725
mp 253 25686 25726
mp 10596 25727 2753
mp 278 25682 25728
* 21873 5
s 25029
= 25730 25731
imp 25732 89
all 25733
imp 25734 89
imp 25735 89
all 25736
imp 25737 89
* 20376 1
* 20375 20375
* 20375 25740
s 25741
= 25739 25742
imp 25743 89
all 25744
= 219 20375
imp 25746 89
all 25747
imp 25748 89
spec 598 626 2753
= 219 365
imp 25751 89
all 25752
imp 25753 89
imp 223 25754
imp 22817 25755
spec 528 168 2753
spec 25756 359 25757
mp 13358 25758 22847
mp 1451 25759 2753
mp 25749 25750 25760
* 360 902
s 25762
* 25763 5
s 25014
= 25764 25765
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
* 357 17
* 357 21872
* 25773 25774
+ 25775 5
* 21873 25776
= 25777 25731
imp 25778 89
all 25779
imp 25780 89
* 231 20375
* 10901 25782
+ 25783 1
spec 25770 25784 2753
* 20376 25784
* 20988 25783
s 25787
= 25786 25788
spec 25779 25783 2753
= 25777 1
* 20376 25783
+ 25792 25739
* 21873 25775
+ 25794 25730
= 25795 1
+ 25792 25742
* 21872 21872
* 21872 25798
s 25799
+ 25794 25800
= 25801 1
* 751 25783
s 25803
+ 25792 25804
* 20926 25775
s 25806
+ 25794 25807
= 25808 1
+ 20376 751
* 25810 25783
s 25811
+ 21873 20926
* 25813 25775
s 25814
* 1 25775
s 25816
= 25815 25817
= 1 21017
= 21017 1
+ 231 168
* 25821 750
s 25822
+ 357 231
* 25824 757
s 25825
= 25826 1
+ 20375 751
s 25828
= 1 25813
+ 21873 1
+ 21872 1
s 25832
= 25831 25833
spec 11 20375 2753
spec 25834 751 25835
refl 25810
law 25837
subst 25830 25810 25829 25836 25838
= 25826 193
* 25824 1
+ 368 236
= 25841 25842
+ 360 5
* 25844 1
+ 22453 59
= 25845 25846
all 25847
spec 80 231 2753
spec 25848 168 25849
spec 25843 750 25850
refl 25823
law 25852
subst 25840 25822 25828 25851 25853
subst 25827 25829 25810 25839 25854
s 18260
= 21017 25856
+ 231 17
s 25858
= 1 25824
addS 231 17
law 25861
refl 25821
law 25863
subst 25860 25821 25859 25862 25864
= 360 193
+ 357 112
= 1 25867
refl 25858
law 25869
subst 25868 25858 127 2753 25870
refl 357
law 25872
subst 25866 127 25858 25871 25873
subst 23439 25859 25821 25865 25874
refl 20988
law 25876
subst 25857 357 25821 25875 25877
subst 25820 25823 25810 25855 25878
subst 25819 20988 25810 25879 25877
refl 25812
law 25881
subst 25818 25810 20988 25880 25882
+ 25792 25803
s 25884
+ 25794 25806
s 25886
= 25887 193
= 1 25814
* 25813 1
* 21873 1
* 20926 1
+ 25891 25892
= 25890 25893
+ 25763 5
* 25895 1
* 25763 1
+ 25897 59
= 25896 25898
all 25899
spec 80 20376 2753
spec 25900 751 25901
spec 25894 25783 25902
refl 25811
law 25904
subst 25889 25811 25884 25903 25905
refl 25885
law 25907
subst 25888 25884 25811 25906 25908
addS 25792 25803
law 25910
subst 25809 25885 25812 25909 25911
subst 25809 25812 25788 25883 25912
+ 25794 193
= 25801 25914
= 1 25806
= 25806 1
* 168 10901
* 750 25782
* 25918 25919
* 757 25774
* 1 25921
= 25922 25799
* 231 25773
= 1 25924
= 25924 1
* 168 5
* 231 25927
* 231 17
* 357 25929
= 25930 368
refl 25928
law 25932
subst 25931 25927 750 2753 25933
+ 25477 1921
+ 2139 25935
+ 5 25936
= 1 25930
= 25930 1
+ 5 2139
* 7710 25940
* 18477 23862
= 25942 1
+ 25940 25935
+ 23862 1
+ 17 11516
= 25945 25946
spec 23189 2139 23190
spec 25947 25935 25948
* 51 25940
* 112 25940
+ 25950 25951
* 51 23862
* 127 23862
+ 25953 25954
= 25955 1
+ 25940 25951
+ 23862 25954
= 25958 25945
= 25954 1
+ 1921 25477
= 17893 17822
spec 15 1921 2753
spec 25962 25477 25963
* 112 2139
+ 148 25965
* 127 11515
+ 146 25967
= 25968 1
+ 1921 25965
+ 17821 25967
= 25971 17893
= 25967 1
* 5 279
* 17 385
= 25975 70
refl 25974
law 25977
subst 25976 279 11515 24224 25978
* 1921 17
* 17821 1
* 17 9563
= 25981 25982
spec 25209 112 25210
spec 25983 17 25984
* 148 17
* 146 112
= 25987 1209
refl 25986
law 25989
subst 25988 148 1921 24552 25990
= 1 25987
* 146 1
* 127 70
= 25993 25994
spec 18380 5 18381
spec 25995 17 25996
subst 25992 25986 25965 25997 25990
subst 25973 25986 25980 25991 25998
subst 25973 25980 25974 25985 25999
subst 25973 25974 25477 25979 26000
refl 25970
law 26002
subst 25972 25965 25477 26001 26003
+ 1 25967
= 25968 26005
refl 25966
law 26007
subst 26006 148 1921 24552 26008
subst 25969 25970 25961 26004 26009
* 127 25
+ 146 9563
= 26011 26012
* 359 8
+ 10343 12417
= 26014 26015
all 26016
spec 74 112 2753
spec 26017 5 26018
spec 26013 2139 26019
subst 25960 25966 25961 26010 26020
subst 25960 25961 25935 25964 26021
refl 25957
law 26023
subst 25959 25951 25935 26022 26024
+ 1 25954
= 25955 26026
= 25953 1
* 51 2139
+ 452 26029
+ 3631 24597
= 26031 1
+ 5 26029
+ 17 24597
= 26034 25
spec 56 2139 2753
refl 26033
law 26037
subst 26035 26029 2139 26036 26038
+ 1 24597
= 26031 26040
refl 26030
law 26042
subst 26041 452 5 14253 26043
subst 26032 26033 25940 26039 26044
spec 24617 2139 24623
subst 26028 26030 25940 26045 26046
refl 25952
law 26048
subst 26027 25950 25940 26047 26049
subst 25956 25957 25944 26025 26050
spec 24716 25940 24717
subst 25943 25952 25944 26051 26052
subst 25943 25944 25937 25949 26053
* 7710 25927
* 18477 25929
= 26056 24714
= 25929 1
* 11613 5
* 7710 17
= 26060 1
+ 452 69
+ 3631 279
= 26063 1
+ 5 69
+ 17 279
= 26066 25
refl 26065
law 26068
subst 26067 69 2139 11509 26069
= 26063 11628
refl 26062
law 26072
subst 26071 452 5 14253 26073
subst 26064 26065 25940 26070 26074
= 24696 24699
spec 9991 17 9992
spec 26076 5 26077
subst 26061 26062 25940 26075 26078
= 25929 14038
refl 25927
law 26081
subst 26080 168 11613 18467 26082
subst 26058 26059 25940 26079 26083
refl 26055
law 26085
subst 26057 25927 25940 26084 26086
* 1 25929
= 25930 26088
subst 26089 231 7710 7745 25933
subst 25939 26055 25941 26087 26090
subst 25939 25941 25937 26054 26091
subst 25938 25928 25937 26092 25933
+ 5 1921
* 11613 26094
+ 17 17821
* 7710 26096
= 26097 1
+ 2139 25477
+ 26094 26099
+ 11515 25575
+ 26096 26101
= 26102 1
+ 1921 26099
+ 5 26104
+ 17821 26101
+ 17 26106
= 26107 25
= 26106 1
+ 2139 25961
+ 17821 25575
+ 11515 26111
= 26112 11516
refl 26110
law 26114
subst 26113 25961 25935 25964 26115
+ 17821 11516
+ 11515 17893
= 26117 26118
+ 1009 8
+ 5 17894
= 26120 26121
all 26122
spec 34 1921 2753
spec 26123 2139 26124
spec 26119 25477 26125
subst 26109 26110 25936 26116 26126
refl 26105
law 26128
subst 26108 26104 25936 26127 26129
+ 26096 1
+ 17 17893
= 26131 26132
spec 23189 1921 23190
spec 26133 26099 26134
subst 26103 26105 25937 26130 26135
* 51 26094
* 17 26094
+ 26137 26138
* 51 26096
* 112 26096
+ 26140 26141
= 26142 1
+ 26094 26138
+ 26096 26141
= 26145 26131
= 26141 1
+ 69 25611
* 112 17821
+ 279 26149
= 26150 1
+ 2139 25611
+ 11515 26149
= 26153 11516
= 26149 1
* 2139 112
spec 25244 112 25245
* 279 127
= 26158 17191
refl 25621
law 26160
subst 26159 69 2139 11509 26161
= 1 26158
spec 25519 112 25520
subst 26163 25621 25611 26164 26161
subst 26155 25621 26156 26162 26165
subst 26155 26156 25477 26157 26166
refl 26152
law 26168
subst 26154 25611 25477 26167 26169
+ 1 26149
= 26150 26171
refl 26148
law 26173
subst 26172 69 2139 11509 26174
subst 26151 26152 26099 26170 26175
* 112 25
+ 279 313
= 26177 26178
spec 9938 5 9939
spec 26179 1921 26180
subst 26147 26148 26099 26176 26181
refl 26144
law 26183
subst 26146 26138 26099 26182 26184
+ 1 26141
= 26142 26186
= 26140 1
+ 452 25281
* 51 17821
+ 3631 26190
= 26191 1
+ 5 25281
+ 17 26190
= 26194 25
spec 56 1921 2753
refl 26193
law 26197
subst 26195 25281 1921 26196 26198
+ 1 26190
= 26191 26200
refl 26189
law 26202
subst 26201 452 5 14253 26203
subst 26192 26193 26094 26199 26204
spec 24617 1921 24623
subst 26188 26189 26094 26205 26206
refl 26139
law 26208
subst 26187 26137 26094 26207 26209
subst 26143 26144 26100 26185 26210
spec 26076 26094 26077
subst 26098 26139 26100 26211 26212
subst 26098 26100 25937 26136 26213
* 11613 10901
* 7710 25773
= 26216 24696
= 25773 1
* 7710 5
* 18477 17
= 26220 1
+ 452 148
+ 3631 146
= 26223 1
+ 5 148
+ 17 146
= 26226 25
refl 26225
law 26228
subst 26227 148 1921 24552 26229
+ 1 146
= 26223 26231
refl 26222
law 26233
subst 26232 452 5 14253 26234
subst 26224 26225 26094 26230 26235
spec 24716 5 24717
subst 26221 26222 26094 26236 26237
= 25773 14038
refl 10901
law 26240
subst 26239 231 7710 7745 26241
subst 26218 26219 26094 26238 26242
refl 26215
law 26244
subst 26217 10901 26094 26243 26245
* 1 25773
= 25924 26247
refl 25918
law 26249
subst 26248 168 11613 18467 26250
subst 25926 26215 26095 26246 26251
subst 25926 26095 25937 26214 26252
subst 25926 25937 25928 26093 26253
subst 25926 25928 20375 25934 26254
subst 25925 25918 20375 26255 26250
* 21872 1
= 26257 25799
= 1 25921
= 25921 1
* 750 231
* 26261 20375
* 757 357
* 26263 21872
* 1 21872
= 26264 26265
= 6744 18260
spec 66 750 2753
spec 26267 231 26268
refl 26262
law 26270
subst 26266 26261 20375 26269 26271
= 1 26264
* 26263 1
* 757 368
= 26274 26275
* 2807 1
* 902 59
= 26277 26278
all 26279
spec 86 750 2753
spec 26280 231 26281
spec 26276 20375 26282
subst 26273 26262 25919 26283 26271
subst 26260 26262 25740 26272 26284
refl 25919
law 26286
subst 26259 25919 25740 26285 26287
refl 25741
law 26289
subst 26258 25740 25919 26288 26290
subst 25923 20375 25918 26256 26291
* 25773 1
* 20926 26293
* 25924 6744
= 26294 26295
* 20972 59
* 365 6773
= 26297 26298
all 26299
* 19015 59
* 1182 70
= 26301 26302
all 26303
all 26304
spec 605 168 2753
spec 26305 750 26306
spec 26300 10901 26307
spec 26296 25782 26308
subst 25917 25920 25741 26292 26309
refl 25803
law 26311
subst 25916 25803 25741 26310 26312
refl 25797
law 26314
subst 25915 25741 25803 26313 26315
subst 25802 25805 25788 25913 26316
+ 25794 1
= 25795 26318
refl 25793
law 26320
subst 26319 25739 25742 2753 26321
subst 25796 25797 25788 26317 26322
+ 25775 1
* 21873 26324
+ 25794 25891
= 26325 26326
* 25763 8
+ 25764 25897
= 26328 26329
all 26330
spec 74 20376 2753
spec 26331 25783 26332
spec 26327 1 26333
subst 25791 25793 25788 26323 26334
mp 25789 25790 26335
intro 26336
mp 25781 25785 26337
intro 26338
mp 25772 2753 26339
intro 26340
gen 26341
mp 25745 25761 26342
intro 26343
dne 26344
mp 25738 2753 26345
intro 26346
gen 26347
mp 25679 25729 26348
intro 26349
dne 26350
mp 25676 2753 26351
intro 26352
gen 26353
mp 335 2753 26354
intro 26355
dne 26356
intro 26357
intro 26358
intro 26359
intro 26360
gen 26361
gen 26362
gen 26363
gen 26364
mp 647 25666 26365
intro 26366
* 385 69
= 26368 1
* 112 83
* 112 69
* 127 26371
= 26372 1
* 112 24153
* 146 148
= 1 26375
spec 25995 70 25996
refl 601
law 26378
subst 26376 601 26374 26377 26379
= 26372 9563
= 26371 1
* 17 148
= 1 26383
= 26383 1
= 26383 70
refl 24153
law 26387
subst 26386 70 14038 14131 26388
subst 26385 25609 25473 25630 26389
subst 26384 24153 25473 26390 26388
* 17 64
= 25965 1
* 1 69
= 25974 59
refl 26394
law 26396
subst 26395 69 2139 11509 26397
* 14038 5
spec 25225 5 25226
* 70 5
= 25986 14038
refl 26401
law 26403
subst 26402 70 14038 14131 26404
= 1 25986
spec 25208 5 25235
subst 26406 26401 26392 26407 26404
subst 26393 26401 26399 26405 26408
subst 26393 26399 26394 26400 26409
subst 26393 26394 25473 26398 26410
= 26371 313
refl 83
law 26413
subst 26412 59 64 25201 26414
subst 26382 26392 25473 26411 26415
subst 26382 25473 24153 26391 26416
refl 26370
law 26418
subst 26381 83 24153 26417 26419
subst 26373 26374 601 26380 26420
spec 24532 59 24533
subst 26369 26370 601 26421 26422
gen 26423
gen 26424
gen 26425
gen 26426
mp 606 26367 26427
intro 26428
spec 224 1 2753
mp 223 26430 2753
* 168 1
* 17 25113
s 26433
= 26432 26434
imp 26435 89
all 26436
imp 26437 89
s 59
* 6 26439
= 26440 593
spec 26436 26439 2753
s 64
* 193 26443
* 1 1
* 1 26445
s 26446
= 26444 26447
* 6 5
s 26449
* 13224 26450
= 26451 1
+ 26445 26446
+ 26445 26453
+ 26445 26454
+ 1 26455
+ 1 26456
+ 1 26457
+ 51 26458
+ 51 26459
* 193 193
* 193 26461
s 26462
* 6 6
* 6 26464
s 26465
= 1 26466
= 26466 1
+ 26459 51
+ 591 592
+ 591 26470
+ 591 26471
+ 5 26472
+ 5 26473
+ 5 26474
+ 51 26475
+ 26476 51
= 26477 1
+ 26458 51
+ 51 26479
+ 26475 51
+ 51 26481
= 26482 219
= 26481 1
+ 51 26457
+ 1 26485
spec 24653 26457 24655
+ 26457 51
+ 1 26488
+ 26474 51
+ 5 26490
= 26491 8
= 26490 1
+ 51 26456
+ 1 26494
spec 24653 26456 24655
+ 26456 51
+ 1 26497
+ 26473 51
+ 5 26499
= 26500 8
= 26499 1
+ 51 26455
+ 1 26503
spec 24653 26455 24655
+ 26455 51
+ 1 26506
+ 26472 51
+ 5 26508
= 26509 8
= 26508 1
+ 51 26454
+ 26445 26512
+ 591 219
+ 591 1
+ 51 26515
= 26514 26516
+ 25113 8
+ 25113 1
+ 5 26519
= 26518 26520
all 26521
spec 34 26445 2753
spec 26522 51 26523
spec 26517 26454 26524
+ 26454 51
+ 26445 26526
+ 26471 51
+ 591 26528
= 26529 26515
= 26528 1
+ 51 26453
+ 26445 26532
spec 26517 26453 26524
+ 26453 51
+ 26445 26535
+ 26470 51
+ 591 26537
= 26538 26515
= 26537 1
+ 51 26446
+ 26445 26541
spec 26517 26446 26524
+ 26446 51
+ 26445 26544
+ 592 51
+ 591 26546
= 26547 26515
+ 592 1
+ 1 592
= 26549 26550
spec 15 26446 2753
spec 26551 51 26552
refl 26545
law 26554
subst 26548 26544 26541 26553 26555
+ 26470 1
+ 591 26549
= 26557 26558
+ 25113 5
+ 26560 1
= 26561 26518
all 26562
spec 23 26445 2753
spec 26563 26446 26564
spec 26559 51 26565
subst 26540 26545 26542 26556 26566
subst 26540 26542 26532 26543 26567
refl 26536
law 26569
subst 26539 26535 26532 26568 26570
+ 26471 1
+ 591 26557
= 26572 26573
spec 26563 26453 26564
spec 26574 51 26575
subst 26531 26536 26533 26571 26576
subst 26531 26533 26512 26534 26577
refl 26527
law 26579
subst 26530 26526 26512 26578 26580
+ 26472 1
+ 591 26572
= 26582 26583
spec 26563 26454 26564
spec 26584 51 26585
subst 26511 26527 26513 26581 26586
subst 26511 26513 26503 26525 26587
refl 26507
law 26589
subst 26510 26506 26503 26588 26590
+ 26473 1
+ 5 26582
= 26592 26593
spec 22 26455 23225
spec 26594 51 26595
subst 26502 26507 26504 26591 26596
subst 26502 26504 26494 26505 26597
refl 26498
law 26599
subst 26501 26497 26494 26598 26600
+ 26474 1
+ 5 26592
= 26602 26603
spec 22 26456 23225
spec 26604 51 26605
subst 26493 26498 26495 26601 26606
subst 26493 26495 26485 26496 26607
refl 26489
law 26609
subst 26492 26488 26485 26608 26610
+ 26475 1
+ 5 26602
= 26612 26613
spec 22 26457 23225
spec 26614 51 26615
subst 26484 26489 26486 26611 26616
subst 26484 26486 26459 26487 26617
refl 26480
law 26619
subst 26483 26479 26459 26618 26620
+ 26476 1
+ 51 26612
= 26622 26623
spec 25161 26458 25162
spec 26624 51 26625
subst 26478 26480 26460 26621 26626
s 26459
= 1 26477
+ 26459 0
s 26630
+ 26476 0
s 26632
= 26633 193
add0 26459
law 26635
refl 26631
law 26637
subst 26634 26630 26459 26636 26638
addS 26459 0
law 26640
subst 26478 26631 26628 26639 26641
refl 26469
law 26643
subst 26629 26469 26628 26642 26644
= 26466 193
= 26465 1
+ 1 26445
+ 1 26648
+ 51 26649
* 219 26650
+ 5 591
+ 5 26652
+ 51 26653
* 9987 26654
= 26655 1
+ 1 26454
+ 26650 26657
+ 5 26471
+ 26654 26659
= 26660 1
+ 26649 26657
+ 51 26662
+ 26653 26659
+ 51 26664
= 26665 219
= 26664 1
+ 26648 26657
+ 1 26668
+ 26652 26659
+ 5 26670
= 26671 8
= 26670 1
+ 26445 26657
+ 1 26674
+ 591 26659
+ 5 26676
= 26677 8
+ 591 8
+ 5 26515
= 26679 26680
spec 26522 1 26523
spec 26681 26454 26682
refl 26675
law 26684
subst 26678 26674 26456 26683 26685
+ 26652 1
= 26687 26680
spec 22 26445 23225
spec 26688 26657 26689
subst 26673 26675 26457 26686 26690
refl 26669
law 26692
subst 26672 26668 26457 26691 26693
+ 26653 1
+ 5 26687
= 26695 26696
spec 22 26648 23225
spec 26697 26657 26698
subst 26667 26669 26458 26694 26699
refl 26663
law 26701
subst 26666 26662 26458 26700 26702
+ 26654 1
+ 51 26695
= 26704 26705
spec 25161 26649 25162
spec 26706 26657 26707
subst 26661 26663 26459 26703 26708
* 51 26650
* 1 26650
+ 26710 26711
* 51 26654
* 5 26654
+ 26713 26714
= 26715 1
+ 26650 26711
+ 26654 26714
= 26718 26704
= 26714 1
* 1 26649
+ 52 26721
* 5 26653
+ 23276 26723
= 26724 1
+ 1 26721
+ 5 26723
= 26727 8
= 26723 1
* 1 26648
+ 26445 26730
* 5 26652
+ 591 26732
= 26733 26515
* 5 8
+ 591 59
= 26735 26736
spec 73 1 23328
spec 26737 26445 26738
refl 26731
law 26740
subst 26734 26730 26453 26739 26741
spec 26737 26648 26738
subst 26729 26731 26454 26742 26743
refl 26726
law 26745
subst 26728 26721 26454 26744 26746
+ 1 26723
= 26724 26748
refl 26722
law 26750
subst 26749 52 1 23336 26751
subst 26725 26726 26657 26747 26752
spec 23343 26649 23344
subst 26720 26722 26657 26753 26754
refl 26717
law 26756
subst 26719 26711 26657 26755 26757
+ 1 26714
= 26715 26759
= 26713 1
* 51 26649
+ 25278 26762
* 51 26653
+ 25278 26764
= 26765 1
+ 51 26762
+ 51 26764
= 26768 219
= 26764 1
* 51 26648
+ 55 26771
* 51 26652
+ 452 26773
= 26774 1
+ 1 26771
+ 5 26773
= 26777 8
= 26773 1
* 51 26445
+ 55 26780
* 51 591
+ 452 26782
= 26783 1
+ 1 26780
+ 5 26782
= 26786 8
spec 56 26445 2753
refl 26785
law 26789
subst 26787 26780 26445 26788 26790
+ 1 26782
= 26783 26792
refl 26781
law 26794
subst 26793 55 1 14067 26795
subst 26784 26785 26648 26791 26796
spec 24621 1 24622
spec 24620 26445 26798
subst 26779 26781 26648 26797 26799
refl 26776
law 26801
subst 26778 26771 26648 26800 26802
+ 1 26773
= 26774 26804
refl 26772
law 26806
subst 26805 55 1 14067 26807
subst 26775 26776 26649 26803 26808
spec 24620 26648 26798
subst 26770 26772 26649 26809 26810
refl 26767
law 26812
subst 26769 26762 26649 26811 26813
+ 1 26764
= 26765 26815
refl 26763
law 26817
subst 26816 25278 51 25293 26818
subst 26766 26767 26650 26814 26819
spec 25300 26649 25301
subst 26761 26763 26650 26820 26821
refl 26712
law 26823
subst 26760 26710 26650 26822 26824
subst 26716 26717 26658 26758 26825
spec 9991 1 9992
spec 9990 26650 26827
subst 26656 26712 26658 26826 26828
subst 26656 26658 26459 26709 26829
* 219 26461
* 9987 26464
= 26832 9988
= 26464 1
* 219 219
* 9987 9987
= 26836 1
+ 219 26648
spec 25160 26648 25716
* 1 219
+ 25298 26840
* 51 9987
* 5 9987
+ 26842 26843
= 26844 1
+ 219 26840
+ 9987 26843
= 26847 25159
= 26843 1
+ 52 26445
+ 23276 591
+ 1 591
= 26851 26852
refl 26850
law 26854
subst 26853 52 1 23336 26855
spec 23343 1 23344
subst 26849 26850 26648 26856 26857
refl 26846
law 26859
subst 26848 26840 26648 26858 26860
+ 1 26843
= 26844 26862
= 26842 1
+ 25278 452
= 26865 1
+ 51 55
+ 51 452
= 26868 219
refl 26867
law 26870
subst 26869 55 1 14067 26871
+ 1 452
= 26865 26873
refl 25299
law 26875
subst 26874 25278 51 25293 26876
subst 26866 26867 219 26872 26877
spec 25300 1 25301
subst 26864 25299 219 26878 26879
refl 26841
law 26881
subst 26863 25298 219 26880 26882
subst 26845 26846 26838 26861 26883
spec 9990 219 26827
subst 26837 26841 26838 26884 26885
subst 26837 26838 26650 26839 26886
* 219 193
* 9987 6
= 26889 9988
refl 26888
law 26891
subst 26890 193 219 14074 26892
* 1 6
= 26464 26894
refl 26461
law 26896
subst 26895 193 219 14074 26897
subst 26834 26888 26835 26893 26898
subst 26834 26835 26650 26887 26899
refl 26831
law 26901
subst 26833 26461 26650 26900 26902
* 1 26464
= 26465 26904
refl 26462
law 26906
subst 26905 193 219 14074 26907
subst 26647 26831 26651 26903 26908
subst 26647 26651 26459 26830 26909
refl 26463
law 26911
subst 26646 26462 26459 26910 26912
subst 26468 26628 26469 26645 26913
subst 26468 26469 26460 26627 26914
subst 26467 26463 26460 26915 26912
+ 51 219
+ 51 26648
* 26917 26918
+ 51 9987
+ 51 26652
* 26920 26921
= 26922 1
+ 1 26657
+ 51 26924
+ 26918 26925
+ 5 26659
+ 51 26927
+ 26921 26928
= 26929 1
+ 26648 26925
+ 51 26931
+ 26652 26928
+ 51 26933
= 26934 219
= 26933 1
+ 26445 26925
+ 1 26937
+ 591 26928
+ 5 26939
= 26940 8
= 26939 1
+ 26445 26924
+ 51 26943
+ 591 26927
+ 51 26945
= 26946 219
= 26945 1
spec 26681 26657 26682
subst 26948 26675 26457 26686 26949
refl 26944
law 26951
subst 26947 26943 26457 26950 26952
spec 26517 26924 26524
subst 26942 26944 26485 26953 26954
refl 26938
law 26956
subst 26941 26937 26485 26955 26957
spec 26688 26925 26689
subst 26936 26938 26486 26958 26959
subst 26936 26486 26459 26487 26960
refl 26932
law 26962
subst 26935 26931 26459 26961 26963
+ 26921 1
+ 51 26687
= 26965 26966
spec 25161 26648 25162
spec 26967 26925 26968
subst 26930 26932 26460 26964 26969
* 51 26918
* 219 26918
+ 26971 26972
* 51 26921
* 9987 26921
+ 26974 26975
= 26976 1
+ 26918 26972
+ 26921 26975
= 26979 26965
= 26975 1
+ 1 26453
+ 26918 26982
+ 5 26470
+ 26921 26984
= 26985 1
+ 26648 26982
+ 51 26987
+ 26652 26984
+ 51 26989
= 26990 219
= 26989 1
+ 26445 26982
+ 1 26993
+ 591 26984
+ 5 26995
= 26996 8
spec 26681 26453 26682
refl 26994
law 26999
subst 26997 26993 26657 26998 27000
spec 26688 26982 26689
subst 26992 26994 26924 27001 27002
refl 26988
law 27004
subst 26991 26987 26924 27003 27005
spec 26967 26982 26968
subst 26986 26988 26925 27006 27007
* 1 26918
+ 26971 27009
* 5 26921
+ 26974 27011
= 27012 1
+ 26918 27009
+ 26921 27011
= 27015 26965
= 27011 1
+ 52 26730
+ 23276 26732
= 27019 1
+ 1 26730
+ 5 26732
= 27022 8
refl 27021
law 27024
subst 27023 26730 26453 26739 27025
+ 1 26732
= 27019 27027
refl 27018
law 27029
subst 27028 52 1 23336 27030
subst 27020 27021 26982 27026 27031
spec 23343 26648 23344
subst 27017 27018 26982 27032 27033
refl 27014
law 27035
subst 27016 27009 26982 27034 27036
+ 1 27011
= 27012 27038
= 26974 1
+ 25278 26771
+ 25278 26773
= 27042 1
+ 51 26771
+ 51 26773
= 27045 219
refl 27044
law 27047
subst 27046 26771 26648 26800 27048
= 27042 26804
refl 27041
law 27051
subst 27050 25278 51 25293 27052
subst 27043 27044 26918 27049 27053
spec 25300 26648 25301
subst 27040 27041 26918 27054 27055
refl 27010
law 27057
subst 27039 26971 26918 27056 27058
subst 27013 27014 26983 27037 27059
spec 9990 26918 26827
subst 26981 27010 26983 27060 27061
subst 26981 26983 26925 27008 27062
refl 26978
law 27064
subst 26980 26972 26925 27063 27065
+ 1 26975
= 26976 27067
refl 26973
law 27069
subst 27068 26971 26918 27056 27070
subst 26977 26978 26926 27066 27071
* 26920 1
+ 55 9988
= 27073 27074
spec 9991 219 9992
spec 27075 26918 27076
subst 26923 26973 26926 27072 27077
subst 26923 26926 26460 26970 27078
* 193 1
s 27080
* 26917 27081
* 26920 26450
= 27083 27073
= 26450 1
+ 26648 51
+ 26652 51
= 27087 1
+ 51 26445
+ 1 27089
spec 24653 26445 24655
+ 26445 51
+ 1 27092
+ 591 51
+ 5 27094
= 27095 8
= 26515 26852
spec 15 26445 2753
spec 27097 51 27098
refl 27093
law 27100
subst 27096 27092 27089 27099 27101
spec 26688 51 26689
subst 27088 27093 27090 27102 27103
subst 27088 27090 26918 27091 27104
s 26648
= 1 27087
+ 26648 0
s 27108
+ 26652 0
s 27110
= 27111 193
add0 26648
law 27113
refl 27109
law 27115
subst 27112 27108 26648 27114 27116
addS 26648 0
law 27118
subst 27088 27109 27106 27117 27119
refl 27086
law 27121
subst 27107 27086 27106 27120 27122
= 26450 193
= 26449 1
* 219 1
* 9987 5
= 27127 1
+ 55 26445
+ 452 591
= 27130 26852
refl 27129
law 27132
subst 27131 55 1 14067 27133
spec 9990 1 26827
subst 27128 27129 26648 27134 27135
= 26449 64
refl 27080
law 27138
subst 27137 193 219 14074 27139
subst 27125 27126 26648 27136 27140
refl 27081
law 27142
subst 27124 27080 26648 27141 27143
subst 27085 27106 27086 27123 27144
subst 27085 27086 26918 27105 27145
refl 27082
law 27147
subst 27084 27081 26918 27146 27148
* 1 26450
= 26451 27150
s 193
= 13224 1
+ 219 51
+ 9987 51
= 27155 1
+ 51 12990
+ 51 11639
= 27158 219
refl 27157
law 27160
subst 27159 12990 219 14050 27161
spec 25160 51 25716
subst 27156 27157 26917 27162 27163
s 219
= 1 27155
+ 219 0
s 27167
+ 9987 0
s 27169
= 27170 193
add0 219
law 27172
refl 27168
law 27174
subst 27171 27167 219 27173 27175
addS 219 0
law 27177
subst 27156 27168 27165 27176 27178
refl 27154
law 27180
subst 27166 27154 27165 27179 27181
= 13224 193
refl 27152
law 27184
subst 27183 193 219 14074 27185
subst 27153 27165 27154 27182 27186
subst 27153 27154 26917 27164 27187
* 27152 27081
refl 27189
law 27190
subst 27151 27152 26917 27188 27191
subst 26452 27082 26919 27149 27192
subst 26452 26919 26460 27079 27193
subst 26452 26460 26463 26916 27194
subst 26448 193 5 13073 27195
mp 26441 26442 27196
intro 27197
mp 26438 2753 27198
intro 27199
gen 27200
mp 196 26431 27201
intro 27202
dne 27203
intro 27204
gen 27205
mp 599 26429 27206
intro 27207
imp 579 89
all 27209
= 22252 17
imp 27211 89
all 27212
imp 27213 89
imp 27214 89
imp 829 27215
imp 27216 89
imp 27217 89
all 27218
imp 27219 89
* 193 5
spec 248 27221 2753
spec 27220 17 27222
imp 837 89
all 27224
imp 27225 89
spec 27224 1 2753
imp 22259 837
* 627 1
+ 27229 5
= 27230 750
imp 27231 89
all 27232
imp 27233 89
imp 27234 89
imp 20108 27235
imp 27236 89
imp 27237 20117
all 27238
= 572 757
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
imp 476 27244
imp 27245 89
= 757 478
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
imp 476 27251
imp 27252 89
imp 27246 27253
all 27254
all 27255
spec 583 112 2753
spec 27256 17 27257
spec 27239 5 27258
spec 27228 1 27259
mp 579 27260 2753
mp 485 27227 27261
intro 27262
mp 27226 2753 27263
intro 27264
gen 27265
mp 27210 27223 27266
intro 27267
dne 27268
gen 27269
gen 27270
gen 27271
mp 590 27208 27272
intro 27273
mp 578 2753 22398
intro 27275
dne 27276
mp 476 2753 27277
mp 576 2753 2753
intro 27279
intro 27280
mp 578 2753 27281
intro 27282
dne 27283
spec 706 1 2753
= 1 22411
subst 27286 572 127 2753 22419
subst 7105 572 478 22420 27287
mp 479 27285 27288
intro 27289
mp 708 2753 27290
intro 27291
gen 27292
mp 575 27284 27293
intro 27294
dne 27295
mp 482 27278 27296
intro 27297
intro 27298
gen 27299
gen 27300
gen 27301
gen 27302
mp 584 27274 27303
intro 27304
imp 2095 556
imp 223 27306
all 27307
imp 27308 560
imp 27309 89
imp 27310 89
imp 223 27311
imp 27312 89
imp 27313 89
all 27314
imp 27315 89
imp 568 27316
all 27317
imp 2138 556
imp 223 27319
all 27320
imp 27321 200
imp 27322 89
imp 27323 89
imp 223 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
ind 568
= 59 168
imp 27331 89
all 27332
imp 27333 89
imp 2138 27334
imp 223 27335
all 27336
imp 102 89
imp 27337 27338
imp 27339 89
imp 27340 89
imp 229 27341
imp 27342 89
spec 27327 193 2753
mp 229 2753 25681
spec 11206 0 11921
mp 223 27346 2753
mp 2138 27347 2753
mp 2134 13200 27348
intro 27349
dne 27350
intro 27351
intro 27352
gen 27353
mp 27337 2753 27354
mp 102 27355 22234
intro 27356
mp 27340 27345 27357
intro 27358
mp 27343 27344 27359
intro 27360
mp 27329 27330 27361
imp 13364 556
imp 223 27363
all 27364
imp 27365 13100
imp 27366 89
imp 27367 89
imp 223 27368
imp 27369 89
imp 27370 89
all 27371
imp 27372 89
* 5 168
= 219 27374
imp 27375 89
all 27376
imp 27377 89
* 17 231
= 59 27379
imp 27380 89
all 27381
imp 27382 89
imp 2095 27383
imp 223 27384
all 27385
= 113 27374
imp 27387 89
all 27388
imp 27389 89
imp 27390 89
imp 27386 27391
imp 27392 89
imp 27393 89
imp 27378 27394
imp 27395 89
spec 27371 26894 2753
spec 527 6 17234
mp 223 27398 2753
mp 2091 27399 13398
mp 27378 2753 27400
= 1 168
imp 27402 89
= 70 112
imp 27404 89
all 27405
imp 27406 89
= 70 148
imp 27408 89
all 27409
imp 27410 89
imp 27407 27411
spec 540 1 2753
spec 539 5 27413
spec 27412 168 27414
imp 614 662
imp 223 27416
spec 27417 1 2753
mp 223 27418 2753
spec 216 17 24995
spec 209 168 24993
mp 2095 27421 2753
mp 27403 27422 2753
mp 235 27420 27423
mp 552 27419 27424
mp 556 27415 27425
mp 27383 2753 27426
intro 27427
= 64 27374
spec 27381 5 2753
= 14038 27379
subst 1748 1 168 2753 7033
* 1 231
= 236 27433
spec 66 168 2753
spec 27434 5 27435
subst 27431 168 1 27432 27436
mp 27429 27430 27437
intro 27438
mp 27383 2753 27439
intro 27440
mp 27403 27428 27441
intro 27442
dne 27443
intro 27444
intro 27445
gen 27446
mp 27386 2753 27447
= 8 27374
imp 27449 89
all 27450
imp 27451 89
spec 10471 1 10472
spec 11041 26894 27453
mp 121 27454 2753
spec 547 1 2753
spec 546 6 27456
mp 2091 27457 13398
mp 27452 27455 27458
mp 27390 27448 27459
intro 27460
mp 27393 27401 27461
intro 27462
mp 27396 27397 27463
intro 27464
intro 27465
mp 121 2753 2753
intro 27467
intro 27468
mp 561 2753 27469
intro 27470
dne 27471
mp 121 27466 27472
intro 27473
mp 559 2753 2753
intro 27475
intro 27476
mp 561 2753 27477
intro 27478
dne 27479
mp 559 27474 27480
intro 27481
mp 562 2753 2753
intro 27483
intro 27484
mp 564 2753 27485
intro 27486
dne 27487
mp 562 27482 27488
intro 27489
mp 564 2753 21570
intro 27491
dne 27492
mp 223 27490 27493
intro 27494
mp 565 27495 2753
mp 27373 2753 27496
intro 27497
gen 27498
mp 567 2753 27499
intro 27500
dne 27501
intro 27502
gen 27503
mp 27318 27362 27504
gen 27505
mp 570 27305 27506
intro 27507
+ 9914 1
= 27509 69
imp 27510 89
all 27511
imp 27512 89
= 25 9914
imp 27514 89
all 27515
imp 27516 89
= 113 9916
imp 27518 89
all 27519
imp 27520 89
= 10394 5
imp 27522 89
all 27523
imp 27524 89
imp 27525 121
imp 27521 27526
spec 11042 23276 11043
spec 27527 59 27528
= 5 23276
imp 402 121
spec 110 5 2753
spec 27531 23276 27532
= 1 9914
refl 23276
law 27535
subst 27534 23276 5 18181 27536
mp 27530 27533 27537
mp 27517 27529 27538
= 10394 148
imp 27540 89
all 27541
imp 27542 89
imp 223 27543
imp 11310 27544
all 11316
= 2244 112
imp 27547 89
all 27548
imp 27549 89
= 9719 148
imp 27551 89
all 27552
imp 27553 89
imp 108 27554
imp 27550 27555
all 27556
all 27557
spec 157 5 2753
spec 27558 5 27559
spec 27546 51 27560
spec 27545 1 27561
mp 21601 27562 21603
mp 223 27563 2753
mp 27513 27539 27564
intro 27565
gen 27566
gen 27567
mp 548 27508 27568
intro 27569
= 9563 279
imp 27571 89
all 27572
imp 27573 89
* 112 64
= 27575 69
spec 27572 64 2753
* 127 2139
= 27578 1
* 313 5
* 395 17
= 27581 14038
refl 27580
law 27583
subst 27582 313 17 2753 27584
= 1 27581
spec 17849 5 18382
subst 27586 27580 27575 27587 27584
subst 27579 27580 69 27585 27588
mp 27576 27577 27589
intro 27590
mp 27574 2753 27591
intro 27592
gen 27593
mp 532 2753 27594
intro 27595
dne 27596
intro 27597
gen 27598
gen 27599
gen 27600
mp 541 27570 27601
intro 27602
+ 25278 1
= 27604 69
imp 27605 89
all 27606
imp 27607 89
= 219 25278
imp 27609 89
all 27610
imp 27611 89
= 27604 5
imp 27613 89
all 27614
imp 27615 89
imp 27616 223
imp 27612 27617
spec 11207 25278 11208
spec 27618 59 27619
= 51 25278
= 51 1
imp 27622 223
spec 110 51 2753
spec 27623 25278 27624
= 1 25278
refl 25278
law 27627
subst 27626 25278 51 25293 27628
mp 27621 27625 27629
mp 27612 27620 27630
= 27604 148
imp 27632 89
all 27633
imp 27634 89
imp 223 27635
imp 274 27636
= 8419 395
imp 27638 89
all 27639
imp 27640 89
imp 108 27641
imp 610 27642
all 27643
spec 22842 5 22843
spec 27644 51 27645
spec 27637 1 27646
mp 301 27647 2753
mp 223 27648 2753
mp 27608 27631 27649
intro 27650
intro 27651
gen 27652
gen 27653
mp 529 27603 27654
intro 27655
= 51 459
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 457 27661
imp 27662 89
= 51 478
imp 27664 89
all 27665
imp 27666 89
imp 27667 89
imp 476 27668
imp 27669 89
s 1969
+ 27671 1
= 27672 491
imp 27673 89
all 27674
imp 27675 89
+ 496 1969
= 51 27677
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
imp 27676 27682
imp 27683 89
imp 27670 27684
imp 470 27685
all 27686
all 27687
imp 27663 89
imp 27688 27689
imp 27690 89
imp 27691 89
imp 27663 27692
imp 27693 89
imp 27694 89
all 27695
imp 27696 89
spec 518 51 2753
s 25278
= 451 27699
imp 27700 89
all 27701
imp 27702 89
* 1 27699
+ 27704 51
= 51 27705
imp 27706 89
all 27707
imp 27708 89
imp 27709 89
imp 27703 27710
imp 27711 89
* 168 51
s 27713
= 7 27714
imp 27715 89
all 27716
imp 27717 89
* 1 27714
+ 27719 5
= 51 27720
imp 27721 89
all 27722
imp 27723 89
imp 27724 89
imp 27718 27725
imp 27726 89
s 1921
+ 27728 1
* 489 51
s 27730
= 27729 27731
imp 27732 89
all 27733
imp 27734 89
* 1 27731
+ 27736 1921
= 51 27737
imp 27738 89
all 27739
imp 27740 89
imp 27741 89
imp 27735 27742
imp 27743 89
imp 27727 27744
imp 470 27745
all 27746
all 27747
imp 27712 89
imp 27748 27749
imp 27750 89
imp 27751 89
imp 27712 27752
imp 27753 89
spec 27695 51 2753
+ 450 0
= 27756 27699
spec 27701 0 2753
= 27756 1
= 1 27699
= 27699 1
= 27699 193
refl 27699
law 27763
subst 27762 25278 51 25293 27764
subst 27761 450 9910 9959 27765
subst 27760 27699 9910 27766 27764
+ 9910 0
add0 9910
law 27769
= 27756 8640
refl 27756
law 27772
subst 27771 450 9910 9959 27773
subst 27759 27768 9910 27770 27774
subst 27759 9910 27699 27767 27775
mp 27757 27758 27776
intro 27777
mp 27703 2753 27778
* 0 27699
+ 27780 51
= 51 27781
spec 27707 0 2753
= 1 27781
= 27781 1
= 27781 12990
= 27780 1
* 0 9910
spec 49 9910 2753
= 27780 48
refl 27780
law 27791
subst 27790 27699 9910 27766 27792
subst 27787 27788 0 27789 27793
refl 27781
law 27795
subst 27786 27780 0 27794 27796
subst 27785 12988 51 12989 27797
subst 27784 27781 51 27798 27796
mp 27782 27783 27799
intro 27800
mp 27709 27779 27801
intro 27802
mp 27712 2753 27803
mp 27748 2753 21665
mp 27712 27805 27803
intro 27806
mp 27751 27804 27807
intro 27808
mp 27754 27755 27809
intro 27810
mp 27697 27698 27811
intro 27812
gen 27813
mp 521 27656 27814
intro 27815
imp 325 89
all 27817
imp 269 7475
= 337 359
imp 27820 89
all 27821
imp 27822 89
imp 27823 89
imp 336 27824
imp 27825 89
imp 301 27826
imp 27827 89
imp 27819 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
spec 352 17 2753
spec 27833 5 27834
spec 282 1 2753
imp 1328 7475
= 9576 359
imp 27838 89
all 27839
imp 27840 89
imp 27841 89
imp 278 27842
imp 27843 89
imp 610 27844
imp 27845 89
imp 27837 27846
imp 27847 89
imp 27848 281
imp 1518 27849
= 9719 750
imp 27851 89
imp 9010 27852
imp 27853 89
imp 27854 89
all 27855
imp 27856 89
imp 2230 27857
imp 27858 89
imp 2585 27859
imp 27860 89
imp 1446 2690
= 17340 750
imp 27863 89
all 27864
imp 27865 89
imp 27866 89
imp 394 27867
imp 27868 89
imp 2230 27869
imp 27870 89
imp 27862 27871
imp 27872 89
imp 27873 397
imp 27861 27874
all 27875
= 280 757
imp 27877 89
imp 278 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 274 27883
imp 27884 89
imp 270 27885
imp 27886 89
imp 268 2685
= 314 757
imp 27889 89
all 27890
imp 27891 89
imp 27892 89
imp 253 27893
imp 27894 89
imp 274 27895
imp 27896 89
imp 27888 27897
imp 27898 89
imp 27899 11351
imp 27887 27900
all 27901
all 27902
spec 425 112 2753
spec 27903 17 27904
spec 27876 5 27905
spec 27850 1 27906
mp 291 27907 2753
mp 325 27908 2753
mp 255 27836 27909
intro 27910
mp 11273 2753 27911
intro 27912
gen 27913
mp 27818 27835 27914
intro 27915
dne 27916
intro 27917
gen 27918
gen 27919
gen 27920
mp 449 27816 27921
intro 27922
+ 25773 1
= 27924 148
imp 27925 89
all 27926
imp 27927 89
= 432 25773
imp 27929 89
all 27930
imp 27931 89
= 1291 21274
imp 27933 89
all 27934
imp 27935 89
+ 21274 1
= 27937 5
imp 27938 89
all 27939
imp 27940 89
= 1291 5
imp 27942 89
all 27943
imp 27944 89
imp 27941 27945
imp 27936 27946
= 18283 17
imp 27948 89
all 27949
imp 27950 89
= 18283 5
imp 27952 89
all 27953
imp 27954 89
imp 108 27955
imp 27951 27956
all 27957
spec 125 25107 2753
spec 27958 10901 27959
spec 27947 70 27960
+ 146 51
+ 27962 1
= 27963 25773
imp 27964 89
all 27965
imp 27966 89
= 432 27962
imp 27968 89
all 27969
imp 27970 89
+ 1289 51
= 1291 27972
imp 27973 89
all 27974
imp 27975 89
+ 27972 1
= 27977 5
imp 27978 89
all 27979
imp 27980 89
imp 27981 27945
imp 27976 27982
+ 148 51
spec 27958 27984 27959
spec 27983 10901 27985
= 25107 27984
= 431 1
imp 27988 27945
spec 110 25107 2753
spec 27989 27984 27990
= 1 27962
= 27962 1
spec 25962 51 25963
= 27962 12990
refl 27984
law 27996
subst 27995 148 1921 24552 27997
subst 27993 25325 25127 27994 27998
subst 27992 27984 25127 27999 27997
+ 17821 51
= 1 28001
= 28001 1
+ 17821 0
s 28004
= 28005 193
add0 1921
law 28007
refl 25331
law 28009
subst 28006 25330 1921 28008 28010
addS 1921 0
law 28012
subst 28003 25331 27728 28011 28013
refl 25325
law 28015
subst 28002 25325 27728 28014 28016
= 431 193
refl 25107
law 28019
subst 28018 148 1921 24552 28020
subst 27988 27728 25325 28017 28021
subst 27988 25325 25127 27994 28022
subst 27988 25127 27984 28000 28023
mp 27987 27991 28024
mp 27971 27986 28025
+ 146 17
+ 28027 1
= 28028 25773
imp 28029 89
all 28030
imp 28031 89
= 27963 28027
imp 28033 89
all 28034
imp 28035 89
+ 1289 112
= 27977 28037
imp 28038 89
all 28039
imp 28040 89
+ 28037 1
= 28042 5
imp 28043 89
all 28044
imp 28045 89
imp 28046 27981
imp 28041 28047
+ 16970 51
+ 28049 1
= 28050 17
imp 28051 89
all 28052
imp 28053 89
= 28050 5
imp 28055 89
all 28056
imp 28057 89
imp 108 28058
imp 28054 28059
all 28060
+ 148 5
spec 125 27984 2753
spec 28061 28062 28063
spec 28048 10901 28064
= 147 146
imp 28066 89
all 28067
imp 28068 89
= 11292 1289
imp 28070 89
all 28071
imp 28072 89
= 27977 17778
imp 28074 89
all 28075
imp 28076 89
imp 223 28077
imp 28073 28078
+ 16970 1
= 28080 16970
imp 28081 89
all 28082
imp 28083 89
+ 16970 17
+ 28085 1
+ 16970 5
= 28086 28087
imp 28088 89
all 28089
imp 28090 89
imp 108 28091
imp 28084 28092
all 28093
= 4761 112
imp 28095 89
all 28096
imp 28097 89
+ 4760 17
+ 28099 1
= 28100 135
imp 28101 89
all 28102
imp 28103 89
imp 108 28104
imp 28098 28105
all 28106
all 28107
spec 144 148 2753
spec 28108 148 28109
spec 28094 51 28110
spec 28079 5 28111
spec 92 148 2753
mp 28069 28112 28113
mp 301 28114 2753
mp 28036 28065 28115
= 28062 10901
= 28027 1
imp 28118 28046
spec 110 28062 2753
spec 28119 10901 28120
= 1 25773
subst 28122 10901 26094 26243 26241
+ 1921 5
spec 25962 5 25963
= 28027 42
refl 28062
law 28127
subst 28126 148 1921 24552 28128
subst 28118 28124 26094 28125 28129
subst 28118 26094 10901 28123 28130
mp 28117 28121 28131
mp 28032 28116 28132
mp 27967 28026 28133
mp 27932 27961 28134
= 27937 395
imp 28136 89
all 28137
imp 28138 89
imp 121 28139
imp 11768 28140
* 1001 17
+ 28142 1
= 28143 10343
imp 28144 89
all 28145
imp 28146 89
imp 108 28147
imp 11778 28148
all 28149
* 3524 17
+ 28151 1
= 28152 148
imp 28153 89
all 28154
imp 28155 89
imp 108 28156
imp 11791 28157
all 28158
all 28159
spec 157 231 2753
spec 28160 17 28161
spec 28150 5 28162
spec 28141 1 28163
mp 430 28164 2753
mp 108 28165 2753
mp 27928 28135 28166
intro 28167
intro 28168
intro 28169
gen 28170
gen 28171
gen 28172
gen 28173
mp 443 27923 28174
intro 28175
imp 27848 284
imp 1518 28177
imp 610 28178
imp 27873 400
imp 27861 28180
imp 2230 28181
all 28182
imp 27899 11354
imp 27887 28184
imp 274 28185
all 28186
all 28187
spec 419 112 2753
spec 28188 17 28189
spec 28183 5 28190
spec 28179 1 28191
mp 274 28192 19610
mp 291 28193 2753
mp 325 28194 2753
mp 257 28195 11676
intro 28196
dne 28197
mp 255 2753 28198
intro 28199
spec 3 1 2753
= 279 1
* 0 5
spec 49 5 2753
= 279 14038
refl 69
law 28206
subst 28205 17 0 2753 28207
subst 28202 28203 0 28204 28208
subst 11521 69 0 28209 11523
subst 11503 2 1 28201 28210
subst 11503 1 112 19942 28211
mp 255 2753 28212
intro 28213
mp 19591 28200 28214
intro 28215
dne 28216
intro 28217
intro 28218
gen 28219
gen 28220
gen 28221
gen 28222
mp 426 28176 28223
intro 28224
mp 274 19597 2753
= 687 127
imp 28227 89
imp 9562 28228
imp 28229 89
= 9011 750
imp 28231 89
imp 9010 28232
imp 28233 89
imp 8942 89
imp 1766 28235
imp 16962 19844
imp 19627 28237
spec 19655 1 19705
spec 28238 17 28239
mp 19618 28240 2753
mp 19797 28241 2753
mp 8942 2753 2753
intro 28243
intro 28244
mp 28236 28242 28245
intro 28246
dne 28247
subst 28234 5 17 28248 2753
intro 28249
mp 19797 28250 19861
mp 390 2753 28251
intro 28252
gen 28253
mp 19791 2753 28254
intro 28255
dne 28256
intro 28257
mp 19792 28258 19875
intro 28259
mp 9562 28260 19883
intro 28261
mp 610 19895 2753
mp 19795 28262 28263
intro 28264
mp 281 28265 19734
intro 28266
mp 278 28267 19742
intro 28268
mp 284 28269 2753
mp 28230 2753 28270
intro 28271
gen 28272
mp 286 28226 28273
intro 28274
dne 28275
intro 28276
intro 28277
intro 28278
gen 28279
gen 28280
gen 28281
gen 28282
mp 420 28225 28283
intro 28284
= 359 193
imp 28286 89
all 28287
spec 224 127 2753
imp 2325 223
imp 22817 28290
spec 11207 168 11208
spec 28291 127 28292
imp 97 229
spec 175 0 2753
spec 28294 17 28295
mp 19603 28296 19605
mp 13358 28293 28297
intro 19859
intro 28299
mp 389 2753 28300
intro 28301
dne 28302
mp 384 28298 28303
mp 2230 28289 28304
= 127 17
imp 401 89
imp 28306 28307
imp 28308 89
* 193 127
+ 28310 112
= 28311 750
imp 28312 89
imp 3391 28313
imp 28314 89
* 193 17
+ 28316 5
= 28317 750
imp 28318 89
imp 173 28319
imp 28320 89
spec 7107 17 7108
= 380 168
imp 28323 89
all 28324
imp 28325 89
+ 24771 17
= 28327 757
+ 58 127
= 28329 757
imp 28330 614
imp 28328 28331
imp 28326 28332
= 358 231
imp 28334 89
all 28335
imp 28336 89
+ 25927 112
= 28338 902
+ 26432 359
= 28340 902
imp 28341 204
imp 28339 28342
imp 28337 28343
all 28344
= 1589 357
imp 28346 89
all 28347
imp 28348 89
+ 10901 127
= 28350 935
= 800 935
imp 28352 204
imp 28351 28353
imp 28349 28354
all 28355
all 28356
= 366 1469
= 369 1469
imp 28359 204
imp 28358 28360
imp 364 28361
all 28362
all 28363
all 28364
all 28365
spec 378 750 2753
spec 28366 1 28367
spec 22522 5 28368
spec 28357 112 28369
spec 28345 17 28370
spec 28333 127 28371
mp 173 28372 2753
mp 28318 28373 2753
mp 28312 28374 2753
mp 27550 28322 28375
= 1589 168
imp 28377 89
all 28378
imp 28379 89
+ 22664 127
= 28381 757
+ 58 17
= 28383 757
imp 28384 7104
imp 28382 28385
imp 28380 28386
= 1477 231
imp 28388 89
all 28389
imp 28390 89
+ 25927 359
= 28392 902
+ 26432 112
= 28394 902
imp 28395 204
imp 28393 28396
imp 28391 28397
all 28398
= 3525 357
imp 28400 89
all 28401
imp 28402 89
+ 10901 750
= 28404 935
imp 28405 28353
imp 28403 28406
all 28407
all 28408
spec 22522 112 28368
spec 28409 5 28410
spec 28399 127 28411
spec 28387 17 28412
mp 3391 28413 2753
mp 28312 28414 2753
mp 28318 28415 2753
mp 10415 28376 28416
mp 28306 2753 28417
+ 28310 5
= 28311 28419
= 7714 42
imp 28421 28306
spec 22447 5 22448
spec 28422 28310 28423
= 28381 1
= 28327 28383
subst 2690 127 17 28417 10516
refl 28317
law 28428
subst 28426 17 127 28427 28429
= 1 28327
subst 28431 28317 750 2753 28429
subst 7253 28317 28419 28430 28432
subst 28425 750 28419 28433 2753
mp 28420 28424 28434
mp 401 28418 28435
intro 28436
intro 28437
mp 28318 2753 2753
intro 28439
intro 28440
mp 28320 2753 28441
intro 28442
dne 28443
mp 28318 28438 28444
intro 28445
mp 173 2753 2753
intro 28447
intro 28448
mp 28320 2753 28449
intro 28450
dne 28451
mp 173 28446 28452
intro 28453
+ 1209 17
= 28455 757
imp 28456 89
imp 7428 28457
imp 28458 89
subst 28459 359 193 2753 2753
mp 28321 28454 28460
intro 28461
mp 28312 2753 2753
intro 28463
intro 28464
mp 28314 2753 28465
intro 28466
dne 28467
mp 28312 28462 28468
intro 28469
mp 3391 2753 2753
intro 28471
intro 28472
mp 28314 2753 28473
intro 28474
dne 28475
mp 3391 28470 28476
intro 28477
+ 11973 127
= 28479 757
imp 28480 89
imp 7663 28481
imp 28482 89
subst 28483 359 193 2753 2753
mp 28315 28478 28484
mp 28309 2753 28485
intro 28486
gen 28487
mp 28288 28305 28488
intro 28489
dne 28490
intro 28491
intro 28492
gen 28493
gen 28494
gen 28495
gen 28496
gen 28497
gen 28498
mp 413 28285 28499
intro 28500
s 22451
+ 28502 1
= 28503 22451
imp 28504 89
all 28505
imp 28506 89
spec 181 366 2753
+ 22466 1
= 28509 22451
imp 28510 89
all 28511
imp 28512 89
= 28503 22466
imp 28514 89
all 28515
imp 28516 89
+ 19364 359
s 28518
+ 28519 1
+ 28142 127
= 28520 28521
imp 28522 89
all 28523
imp 28524 89
+ 28521 1
= 28526 5
imp 28527 89
all 28528
imp 28529 89
= 28520 5
imp 28531 89
all 28532
imp 28533 89
imp 28530 28534
imp 28525 28535
* 3524 127
+ 28537 750
s 28538
+ 28539 1
= 28540 17
imp 28541 89
all 28542
imp 28543 89
= 28540 5
imp 28545 89
all 28546
imp 28547 89
imp 108 28548
imp 28544 28549
all 28550
s 366
spec 125 28552 2753
spec 28551 369 28553
spec 28536 366 28554
+ 19015 360
+ 28556 1
= 28557 22466
imp 28558 89
all 28559
imp 28560 89
= 28503 28556
imp 28562 89
all 28563
imp 28564 89
+ 19364 1001
= 28520 28566
imp 28567 89
all 28568
imp 28569 89
+ 28566 1
= 28571 5
imp 28572 89
all 28573
imp 28574 89
imp 28575 28534
imp 28570 28576
+ 365 357
spec 28551 28578 28553
spec 28577 369 28579
+ 19015 357
+ 28581 1
= 28582 28556
imp 28583 89
all 28584
imp 28585 89
= 28503 28581
imp 28587 89
all 28588
imp 28589 89
+ 19364 360
= 28520 28591
imp 28592 89
all 28593
imp 28594 89
+ 28591 1
= 28596 5
imp 28597 89
all 28598
imp 28599 89
imp 28600 28534
imp 28595 28601
+ 365 231
spec 28551 28603 28553
spec 28602 28578 28604
= 28552 28603
= 28502 1
imp 28607 28534
spec 110 28552 2753
spec 28608 28603 28609
= 1 28581
addS 365 112
law 28612
refl 28603
law 28614
subst 28611 28603 28552 28613 28615
mp 28606 28610 28616
mp 28590 28605 28617
+ 19015 1
= 28619 19015
imp 28620 89
all 28621
imp 28622 89
+ 19364 1
= 28624 19364
imp 28625 89
all 28626
imp 28627 89
+ 19364 5
= 28596 28629
imp 28630 89
all 28631
imp 28632 89
imp 7663 28633
imp 28628 28634
+ 28537 1
= 28636 28537
imp 28637 89
all 28638
imp 28639 89
+ 28537 17
+ 28641 1
+ 28537 5
= 28642 28643
imp 28644 89
all 28645
imp 28646 89
imp 108 28647
imp 28640 28648
all 28649
+ 20766 1
= 28651 112
imp 28652 89
all 28653
imp 28654 89
+ 20766 17
+ 28656 1
= 28657 135
imp 28658 89
all 28659
imp 28660 89
imp 108 28661
imp 28655 28662
all 28663
all 28664
spec 144 365 2753
spec 28665 365 28666
spec 28650 231 28667
spec 28635 357 28668
spec 92 365 2753
mp 28623 28669 28670
mp 364 28671 2753
mp 28586 28618 28672
mp 28565 28580 28673
+ 1182 1
= 28675 22466
imp 28676 89
all 28677
imp 28678 89
= 28557 1182
imp 28680 89
all 28681
imp 28682 89
= 28571 28142
imp 28684 89
all 28685
imp 28686 89
= 28143 5
imp 28688 89
all 28689
imp 28690 89
imp 28691 28575
imp 28687 28692
+ 28537 3524
+ 28694 1
= 28695 17
imp 28696 89
all 28697
imp 28698 89
= 28695 5
imp 28700 89
all 28701
imp 28702 89
imp 108 28703
imp 28699 28704
all 28705
spec 125 28578 2753
spec 28706 368 28707
spec 28693 369 28708
* 360 168
+ 28710 1
= 28711 1182
imp 28712 89
all 28713
imp 28714 89
= 28557 28710
imp 28716 89
all 28717
imp 28718 89
* 1001 231
= 28571 28720
imp 28721 89
all 28722
imp 28723 89
+ 28720 1
= 28725 5
imp 28726 89
all 28727
imp 28728 89
imp 28729 28575
imp 28724 28730
* 357 6
spec 28706 28732 28707
spec 28731 368 28733
= 28578 28732
= 28556 1
imp 28736 28575
spec 110 28578 2753
spec 28737 28732 28738
= 1 28710
mulS 357 5
law 28741
refl 28732
law 28743
subst 28740 28732 28578 28742 28744
mp 28735 28739 28745
mp 28719 28734 28746
= 28725 1590
imp 28748 89
all 28749
imp 28750 89
imp 7428 28751
imp 19363 28752
= 3525 3524
imp 28754 89
all 28755
imp 28756 89
= 28152 8823
imp 28758 89
all 28759
imp 28760 89
imp 108 28761
imp 28757 28762
all 28763
= 1415 112
imp 28765 89
all 28766
imp 28767 89
* 1414 17
+ 28769 1
= 28770 148
imp 28771 89
all 28772
imp 28773 89
imp 108 28774
imp 28768 28775
all 28776
all 28777
spec 157 357 2753
spec 28778 357 28779
spec 28764 6 28780
spec 28753 1 28781
mp 10088 28782 19397
mp 186 28783 2753
mp 28715 28747 28784
mp 28683 28709 28785
= 369 369
spec 28677 17 2753
mp 28787 28788 22580
intro 28789
mp 28679 28786 28790
mp 28561 28674 28791
mp 28517 28555 28792
= 369 366
= 22466 1
imp 28795 28530
spec 110 369 2753
spec 28796 366 28797
= 1 22451
refl 366
law 28800
subst 28799 366 359 2753 28801
subst 28795 359 366 28802 2753
mp 28794 28798 28803
mp 28513 28793 28804
mp 28507 28508 28805
intro 28806
mp 186 28807 11446
intro 28808
dne 28809
intro 28810
intro 28811
intro 28812
gen 28813
gen 28814
gen 28815
gen 28816
gen 28817
gen 28818
mp 379 28501 28819
intro 28820
imp 1748 89
spec 209 5 24993
imp 560 552
spec 206 5 2753
spec 28824 1 28825
mp 200 28826 2753
mp 204 28823 28827
spec 27531 1 27532
subst 1748 1 5 2753 7033
mp 104 28829 28830
mp 108 2753 28831
intro 28832
mp 28822 28828 28833
intro 28834
gen 28835
gen 28836
mp 356 28821 28837
intro 28838
imp 7464 89
all 28840
imp 28841 89
imp 223 28842
spec 266 5 2753
spec 28843 1 28844
mp 223 28845 12852
imp 27818 89
imp 27848 89
all 28848
imp 28849 89
spec 28848 1 2753
imp 284 27848
imp 400 27873
all 28853
imp 11354 27899
all 28855
all 28856
spec 329 112 2753
spec 28857 17 28858
spec 28854 5 28859
spec 28852 1 28860
mp 258 28861 2753
mp 325 28851 28862
intro 28863
mp 28850 2753 28864
intro 28865
gen 28866
mp 260 2753 28867
intro 28868
dne 28869
mp 28847 2753 28870
intro 28871
gen 28872
mp 263 28846 28873
intro 28874
dne 28875
mp 351 2753 28876
intro 28877
= 5 5
imp 191 28879
+ 59 17
= 28881 17
imp 28882 89
all 28883
imp 28884 89
imp 28885 89
imp 186 28886
imp 28887 89
imp 223 28888
imp 28889 89
imp 28880 28890
imp 28891 89
spec 349 5 2753
intro 6776
mp 28880 2753 28894
mp 223 12384 2753
mp 2531 28896 12391
intro 28897
dne 28898
intro 28899
mp 28889 28895 28900
intro 28901
mp 28892 28893 28902
intro 28903
mp 351 2753 28904
intro 28905
mp 192 28878 28906
intro 28907
dne 28908
gen 28909
gen 28910
mp 353 28839 28911
intro 28912
spec 6824 17 6825
imp 186 223
imp 2091 28915
spec 11207 193 11208
spec 28916 17 28917
spec 28294 1 28295
mp 97 28919 7436
mp 229 28918 28920
mp 253 28921 11687
mp 274 28914 28922
mp 19598 28923 6748
intro 28924
dne 28925
intro 28926
mp 312 2753 28927
mp 253 2753 11687
spec 316 5 2753
mp 255 28930 11679
intro 28931
mp 318 28929 28932
intro 28933
intro 28934
mp 322 28928 28935
intro 28936
intro 28937
gen 28938
gen 28939
gen 28940
gen 28941
mp 330 28913 28942
intro 28943
imp 1081 89
all 28945
imp 28946 89
imp 11347 89
all 28948
imp 28949 89
spec 28948 5 2753
imp 284 1518
imp 400 27861
all 28953
imp 11354 27887
all 28955
all 28956
spec 295 112 2753
spec 28957 17 28958
spec 28954 5 28959
spec 28952 1 28960
mp 258 28961 2753
mp 291 28951 28962
intro 28963
mp 28950 2753 28964
intro 28965
gen 28966
mp 260 2753 28967
intro 28968
dne 28969
mp 28947 2753 28970
intro 28971
gen 28972
mp 263 28846 28973
intro 28974
dne 28975
mp 308 2753 28976
intro 28977
+ 9490 1
= 28979 17
imp 28980 89
imp 336 28981
imp 28982 89
imp 28983 89
all 28984
imp 28985 89
imp 223 28986
imp 28987 89
imp 1902 28988
imp 28989 89
spec 306 0 2753
mp 28987 13172 28900
intro 28992
mp 28990 28991 28993
intro 28994
mp 308 2753 28995
intro 28996
mp 192 28978 28997
intro 28998
dne 28999
gen 29000
gen 29001
mp 310 28944 29002
intro 29003
mp 270 2753 28927
spec 285 1 2753
mp 258 29006 2753
intro 29007
intro 29008
mp 288 29005 29009
intro 29010
intro 29011
gen 29012
gen 29013
gen 29014
gen 29015
mp 296 29004 29016
intro 29017
imp 1077 89
all 29019
imp 29020 89
imp 9624 89
all 29022
imp 29023 89
+ 26432 5
= 29025 127
imp 29026 89
all 29027
imp 29028 89
imp 29029 89
imp 7404 29030
imp 29031 89
imp 29032 89
all 29033
spec 248 1 2753
spec 247 17 29035
+ 10901 1
= 29037 359
imp 29038 89
imp 24794 29039
imp 29040 89
imp 29041 89
all 29042
imp 29043 89
imp 29044 89
all 29045
imp 29046 89
+ 365 1
= 29048 750
imp 29049 89
imp 24876 29050
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
all 29056
imp 29057 89
spec 29056 1 2753
imp 799 29027
imp 29060 89
spec 29042 5 2753
mp 29026 22624 2753
intro 29063
mp 29061 29062 29064
intro 29065
mp 29044 29059 29066
intro 29067
mp 29058 2753 29068
intro 29069
gen 29070
mp 29028 2753 29071
intro 29072
dne 29073
intro 29074
mp 29029 2753 2753
intro 29076
intro 29077
mp 29031 2753 29078
intro 29079
dne 29080
mp 29029 29075 29081
intro 29082
mp 7404 2753 2753
intro 29084
intro 29085
mp 29031 2753 29086
intro 29087
dne 29088
mp 7404 29083 29089
intro 29090
mp 29032 29091 2753
mp 29047 2753 29092
intro 29093
gen 29094
mp 29034 29036 29095
intro 29096
dne 29097
subst 29024 193 5 13073 29098
mp 29021 2753 29099
intro 29100
gen 29101
mp 196 26431 29102
intro 29103
dne 29104
intro 29105
gen 29106
gen 29107
mp 267 29018 29108
intro 29109
= 237 168
imp 29111 89
all 29112
imp 29113 89
imp 29114 89
imp 235 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
imp 247 29120
all 29121
= 29025 0
imp 29123 89
all 29124
imp 29125 89
imp 29126 89
imp 7404 29127
imp 29128 89
imp 29129 89
all 29130
imp 29131 89
ind 247
+ 58 0
= 29134 0
imp 29135 89
all 29136
imp 29137 89
imp 29138 89
imp 229 29139
imp 29140 89
spec 29130 0 2753
* 193 0
+ 29143 0
= 29144 0
spec 29136 0 2753
* 6 0
+ 29147 0
= 29148 1
mul0 193
law 29150
add0 29143
law 29152
subst 29149 29143 0 29151 29153
mp 29145 29146 29154
intro 29155
mp 29138 27345 29156
intro 29157
mp 29141 29142 29158
intro 29159
mp 29132 29133 29160
+ 368 5
= 29162 231
imp 29163 89
all 29164
imp 29165 89
imp 29166 89
imp 24794 29167
imp 29168 89
imp 29169 89
all 29170
imp 29171 89
mp 241 2753 2753
intro 29173
intro 29174
mp 243 2753 29175
intro 29176
dne 29177
+ 22453 5
= 29179 357
imp 29180 89
all 29181
imp 29182 89
imp 29183 89
imp 24876 29184
imp 29185 89
imp 29186 89
all 29187
imp 29188 89
= 6 231
imp 29190 89
= 20319 357
imp 29192 89
all 29193
imp 29194 89
+ 368 168
= 29196 231
imp 29197 89
all 29198
imp 29199 89
imp 29200 89
imp 29195 29201
imp 29202 89
spec 29187 6 2753
imp 11638 89
= 2097 5
imp 29206 89
all 29207
imp 29208 89
imp 29205 29209
imp 7428 29210
spec 210 6 2753
spec 29211 231 29212
mp 21609 29213 2753
mp 29191 29214 2753
mp 29195 2753 29215
+ 236 6
= 29217 168
spec 29198 1 2753
+ 365 168
= 29220 1
s 237
s 22441
= 29223 193
refl 29222
law 29225
subst 29224 237 17 2753 29226
addS 236 5
law 29228
subst 29221 29222 168 29227 29229
mp 29218 29219 29230
intro 29231
mp 29200 29216 29232
intro 29233
mp 29203 29204 29234
intro 29235
mp 29189 2753 29236
intro 29237
+ 368 0
= 29239 231
imp 29240 89
all 29241
imp 29242 89
imp 29243 89
imp 22817 29244
imp 29245 89
spec 29187 0 2753
spec 229 112 2753
mp 22817 2753 29248
* 231 193
+ 29250 0
= 29251 168
spec 29241 193 2753
+ 28732 0
= 29254 1
+ 236 231
= 28578 1
+ 64 1
+ 64 168
= 29258 29259
= 1 357
refl 6
law 29262
subst 27402 6 231 2753 29263
subst 29261 231 6 29264 11531
+ 58 6
refl 29266
law 29267
subst 29260 6 231 29265 29268
subst 29257 29217 168 29230 29269
mulS 231 1
law 29271
add0 29250
law 29273
subst 29255 29250 29256 29272 29274
subst 29255 29256 168 29270 29275
mp 29252 29253 29276
intro 29277
mp 29243 29249 29278
intro 29279
mp 29246 29247 29280
intro 29281
mp 29189 2753 29282
intro 29283
mp 29191 29238 29284
intro 29285
dne 29286
mp 29189 2753 29287
intro 29288
gen 29289
mp 240 29178 29290
intro 29291
dne 29292
intro 29293
mp 243 2753 22608
intro 29295
dne 29296
mp 235 29294 29297
mp 29172 2753 29298
intro 29299
gen 29300
mp 246 2753 29301
intro 29302
dne 29303
intro 29304
gen 29305
mp 29122 29161 29306
gen 29307
mp 249 29110 29308
intro 29309
gen 28920
mp 230 29310 29311
intro 29312
mp 192 13015 28898
intro 29314
gen 29315
mp 225 29313 29316
intro 29317
+ 11643 1
= 29319 11639
imp 29320 89
all 29321
imp 29322 89
= 18500 18
imp 29324 89
all 29325
imp 29326 89
imp 29327 11039
all 29328
spec 166 5 2753
spec 29329 1 29330
spec 164 51 29331
= 169 11639
imp 29333 89
all 29334
imp 29335 89
= 29319 168
imp 29337 89
all 29338
imp 29339 89
+ 7713 1
= 29341 231
imp 29342 89
all 29343
imp 29344 89
= 29341 5
imp 29346 89
all 29347
imp 29348 89
imp 7428 29349
imp 29345 29350
+ 7718 1
= 29352 17
imp 29353 89
all 29354
imp 29355 89
= 29352 5
imp 29357 89
all 29358
imp 29359 89
imp 108 29360
imp 29356 29361
all 29362
spec 125 11639 2753
spec 29363 6 29364
spec 29351 12990 29365
= 11639 6
imp 11645 29349
spec 110 11639 2753
spec 29368 6 29369
subst 27402 6 9987 11662 29263
subst 11645 9987 6 29371 11642
mp 29367 29370 29372
mp 29340 29366 29373
= 7 11639
imp 29375 89
all 29376
imp 29377 89
imp 186 7428
imp 28326 29379
spec 19210 193 19211
spec 29380 12990 29381
mp 173 29382 2753
= 193 12990
spec 14044 12990 14045
subst 14051 12990 219 14050 14064
subst 14043 219 12990 29386 14074
mp 29384 29385 29387
mp 29378 29383 29388
mp 29336 29374 29389
mp 29323 29332 29390
intro 29391
gen 29392
gen 29393
mp 218 29318 29394
intro 29395
spec 19210 1 19211
spec 7430 5 29397
spec 20596 1 20597
mp 108 29399 2753
mp 187 29400 2753
mp 186 29398 29401
mp 204 29402 2753
mp 21646 21647 29403
intro 29404
dne 29405
intro 29406
intro 29407
gen 29408
gen 29409
mp 215 29396 29410
intro 29411
spec 428 1 2753
+ 357 5
= 29414 1
= 1 133
refl 135
law 29417
subst 29416 135 17 2753 29418
subst 311 17 135 29419 6747
= 29414 128
+ 51 11617
+ 112 193
+ 127 6
= 1 29424
= 29424 1
+ 127 9987
= 29427 1
+ 51 11579
= 29429 219
spec 7715 1 7716
refl 18480
law 29432
subst 29430 113 11617 29431 29433
+ 127 219
+ 51 128
= 29435 29436
spec 23663 51 23664
spec 29437 1 29438
subst 29428 18480 29422 29434 29439
= 29424 128
refl 29423
law 29442
subst 29441 193 219 14074 29443
subst 29426 18479 29422 29440 29444
subst 29425 29423 29422 29445 29443
+ 7710 1
+ 18477 5
= 29448 1
+ 18477 1
= 29450 29436
spec 25161 112 25162
spec 29451 1 29452
subst 29449 18480 29422 29434 29453
= 29414 13
refl 380
law 29456
subst 29455 231 7710 7745 29457
subst 29415 29447 29422 29454 29458
subst 29415 29422 29423 29446 29459
subst 29421 193 5 13073 29460
subst 29415 135 17 29420 29461
mp 2318 29413 29462
intro 29463
mp 430 2753 29464
intro 29465
gen 29466
mp 196 13016 29467
intro 29468
dne 29469
mp 2321 2753 29470
intro 29471
= 112 113
subst 29473 0 1 12391 18218
subst 1766 25 5 2753 29474
mp 37 2753 29475
intro 29476
dne 29477
mp 2321 2753 29478
intro 29479
mp 192 29472 29480
intro 29481
dne 29482
mp 2321 2753 29483
intro 29484
gen 29485
mp 107 2753 29486
intro 29487
dne 29488
intro 29489
intro 29490
gen 29491
gen 29492
mp 211 29412 29493
intro 29494
= 8 168
imp 29496 89
all 29497
imp 29498 89
imp 1997 29499
all 29500
imp 206 29501
all 29502
imp 97 89
imp 29504 2138
all 29505
ind 206
mp 97 2753 7436
intro 29508
dne 29509
intro 29510
gen 29511
mp 29506 29507 29512
= 25 231
imp 29514 89
all 29515
imp 29516 89
spec 175 1 2753
spec 174 17 29518
imp 13100 614
spec 29520 1 2753
imp 848 3391
spec 175 17 2753
spec 29522 1 29523
mp 121 29524 2753
subst 2325 193 5 13073 29525
mp 2321 2753 29526
intro 29527
mp 560 29521 29528
mp 552 29519 29529
subst 13364 193 5 13073 29530
mp 29517 2753 29531
intro 29532
gen 29533
mp 196 13016 29534
intro 29535
dne 29536
mp 29499 2753 29537
intro 29538
spec 97 6 2753
subst 2095 0 1 12391 29540
mp 29499 2753 29541
intro 29542
mp 192 29539 29543
intro 29544
dne 29545
intro 29546
gen 29547
intro 29548
gen 29549
mp 29503 29513 29550
mp 207 29495 29551
intro 29552
= 193 0
imp 29554 89
= 6 193
imp 29556 89
all 29557
imp 29558 89
imp 29555 29559
imp 198 29560
all 29561
imp 1900 89
= 0 193
imp 29564 89
all 29565
imp 29566 89
imp 29563 29567
ind 198
mp 1900 2753 3839
intro 29570
dne 29571
intro 29572
mp 29568 29569 29573
= 193 193
spec 29557 1 2753
refl 193
law 29577
mp 29575 29576 29578
intro 29579
intro 29580
intro 29581
gen 29582
mp 29562 29574 29583
mp 199 29553 29584
intro 29585
mp 186 29398 2753
spec 110 1 2753
spec 109 5 29588
subst 331 5 1 2753 6776
mp 1748 29589 29590
mp 204 29587 29591
mp 21646 21647 29592
intro 29593
intro 29594
gen 29595
gen 29596
mp 190 29586 29597
intro 29598
nz 1
law 29600
+ 5 193
= 29602 11646
+ 1 6
= 29604 8640
imp 29605 2086
= 17508 13
= 168 5
imp 29607 29608
all 29609
spec 46 193 2753
spec 29610 0 29611
spec 29606 5 29612
+ 17 6
= 29614 1
= 1 11648
refl 11646
law 29617
subst 29616 11646 5 11652 29618
subst 25695 5 11646 29619 2753
+ 17 9987
= 29621 1
+ 17 219
= 29623 25704
spec 23507 51 23508
spec 29624 1 29625
subst 29622 24652 25692 25702 29626
= 29614 25
refl 29602
law 29629
subst 29628 193 219 14074 29630
subst 29615 24651 25692 29627 29631
subst 29615 25692 7 25714 29632
subst 29615 7 11646 29620 29633
mp 29603 29613 29634
mp 29554 29601 29635
mp 89 2753 29636
intro 29637
gen 29638
mp 179 2753 29639
intro 29640
dne 29641
intro 29642
gen 29643
mp 182 29599 29644
intro 29645
spec 28324 1 2753
= 11745 193
= 1 135
refl 25
law 29650
subst 29649 25 5 2753 29651
subst 331 5 25 29652 6776
= 11745 1
+ 51 42
s 25
= 1 11746
= 11746 1
+ 42 51
+ 5 112
+ 29660 51
= 29661 1
+ 1 11613
spec 24653 17 24655
+ 1 11643
+ 5 7713
= 29666 8
refl 29665
law 29668
subst 29667 11643 11613 18454 29669
+ 29660 1
= 29671 23505
spec 22 17 23225
spec 29672 51 29673
subst 29662 29665 29663 29670 29674
subst 29662 29663 29655 29664 29675
s 42
= 1 29661
+ 42 0
s 29679
+ 29660 0
s 29681
= 29682 193
add0 42
law 29684
refl 29680
law 29686
subst 29683 29679 42 29685 29687
addS 42 0
law 29689
subst 29662 29680 29677 29688 29690
refl 29659
law 29692
subst 29678 29659 29677 29691 29693
= 11746 193
spec 11618 1 11619
refl 29656
law 29697
subst 29695 25 42 29696 29698
subst 29658 29677 29659 29694 29699
subst 29658 29659 29655 29676 29700
subst 29657 29656 29655 29701 29698
+ 7710 5
= 29703 1
+ 51 135
= 29705 219
refl 25704
law 29707
subst 29706 25 42 29696 29708
= 29447 18480
spec 25161 17 25162
spec 29710 1 29711
subst 29704 25704 29655 29709 29712
= 11745 13
refl 169
law 29715
subst 29714 168 11613 18467 29716
subst 29654 25703 29655 29713 29717
subst 29654 29655 29656 29702 29718
subst 29648 25 5 29653 29719
mp 170 29647 29720
intro 29721
mp 28326 2753 29722
intro 29723
gen 29724
mp 107 2753 29725
intro 29726
dne 29727
intro 29728
gen 29729
gen 29730
mp 176 29646 29731
intro 29732
spec 130 1 2753
+ 113 5
= 29735 18
= 18500 113
= 11579 112
imp 29737 29738
= 21134 8
= 21133 5
imp 29740 29741
all 29742
spec 40 113 2753
spec 29743 17 29744
spec 29739 5 29745
+ 11579 17
= 29747 1
+ 1 29660
+ 133 5
= 1 29750
= 29750 1
+ 18423 5
= 29753 1
+ 5 11617
spec 32 112 23523
+ 17 11579
= 29757 25
refl 23505
law 29759
subst 29758 113 11617 29431 29760
+ 18423 1
+ 17 128
= 29762 29763
spec 23189 112 23190
spec 29764 1 29765
subst 29754 23505 29755 29761 29766
subst 29754 29755 29749 29756 29767
= 29750 13
spec 7715 5 7716
refl 159
law 29771
subst 29769 135 29660 29770 29772
subst 29752 29671 29749 29768 29773
subst 29751 159 29749 29774 29772
+ 11617 5
+ 5 127
+ 29777 17
= 29778 1
+ 1 135
+ 5 133
= 29781 8
refl 29780
law 29783
subst 29782 135 29660 29770 29784
+ 29777 1
= 29786 18483
spec 22 112 23225
spec 29787 5 29788
subst 29779 29780 29749 29785 29789
= 29747 42
refl 29735
law 29792
subst 29791 113 11617 29431 29793
subst 29748 29776 29749 29790 29794
subst 29748 29749 159 29775 29795
subst 29748 159 18 2753 29796
mp 29736 29746 29797
mp 114 29734 29798
intro 29799
mp 132 2753 29800
intro 29801
gen 29802
mp 162 2753 29803
intro 29804
dne 29805
intro 29806
gen 29807
gen 29808
gen 29809
mp 167 29733 29810
intro 29811
= 11292 146
imp 29813 89
all 29814
imp 29815 89
= 28080 1289
imp 29817 89
all 29818
imp 29819 89
+ 1921 9563
+ 1289 29821
= 29822 146
spec 29818 29821 2753
+ 17821 64
+ 16970 29825
= 29826 1209
= 1 23083
refl 717
law 29829
subst 29828 717 127 2753 29830
subst 2690 127 717 29831 10516
* 23083 5
+ 17821 29833
+ 16970 29834
* 23083 1
= 29835 29836
= 1 11579
refl 113
law 29839
subst 29838 113 17 2753 29840
subst 311 17 113 29841 6747
= 29835 1
+ 1921 1009
+ 11973 29844
+ 64 29845
* 717 113
* 23083 11579
= 1 29848
= 29848 1
+ 5 359
* 29851 11617
+ 17 750
* 29853 29777
= 29854 1
+ 64 1921
+ 11973 1009
+ 29856 29857
+ 2139 17821
+ 1088 20051
+ 29859 29860
= 29861 1
+ 1921 29857
+ 64 29863
+ 17821 29860
+ 2139 29865
= 29866 11514
+ 17821 11956
+ 1088 17893
= 29868 29869
spec 26123 11973 26124
spec 29870 1009 29871
refl 29864
law 29873
subst 29867 29863 29845 29872 29874
+ 29859 1
+ 2139 17893
= 29876 29877
spec 24001 1921 24002
spec 29878 29857 29879
subst 29862 29864 29846 29875 29880
* 5 11617
* 359 11617
+ 29882 29883
* 17 29777
* 750 29777
+ 29885 29886
= 29887 1
+ 29856 29883
+ 29859 29886
= 29890 29876
= 29886 1
+ 12417 1289
+ 17009 16970
= 29894 1
+ 11973 1289
+ 1088 16970
= 29897 11956
spec 17512 112 17513
refl 29896
law 29900
subst 29898 1289 1009 29899 29901
+ 1 16970
= 29894 29903
refl 29893
law 29905
subst 29904 12417 11973 17514 29906
subst 29895 29896 29857 29902 29907
spec 17887 112 17888
subst 29892 29893 29857 29908 29909
refl 29889
law 29911
subst 29891 29883 29857 29910 29912
+ 1 29886
= 29887 29914
= 29885 1
+ 59 1921
+ 69 17821
= 29918 17822
refl 29917
law 29920
subst 29919 59 64 25201 29921
spec 23292 1 23293
spec 72 112 29923
subst 29916 29917 29856 29922 29924
refl 29884
law 29926
subst 29915 29882 29856 29925 29927
subst 29888 29889 29858 29913 29928
* 29853 1
+ 70 17510
= 29930 29931
* 135 1
+ 313 59
= 29933 29934
all 29935
spec 80 5 2753
spec 29936 359 29937
spec 29932 11617 29938
subst 29855 29884 29858 29929 29939
subst 29855 29858 29846 29881 29940
* 29851 113
* 29853 11579
= 29943 29930
refl 29942
law 29945
subst 29944 113 11617 29431 29946
* 1 11579
= 29848 29948
spec 17681 5 17682
refl 29847
law 29951
subst 29949 717 29851 29950 29952
subst 29850 29942 29852 29947 29953
subst 29850 29852 29846 29941 29954
subst 29849 29847 29846 29955 29952
+ 11973 1921
+ 64 29957
+ 1009 29958
+ 1088 17821
+ 2139 29960
+ 20051 29961
= 29962 1
+ 1009 29957
+ 64 29964
+ 20051 29960
+ 2139 29966
= 29967 11514
= 29966 1
+ 1009 1921
+ 11973 29970
+ 20051 17821
+ 1088 29972
= 29973 11956
+ 20051 1
+ 1 20051
= 29975 29976
spec 15 1009 2753
spec 29977 1921 29978
refl 29971
law 29980
subst 29974 29970 29844 29979 29981
+ 20051 11956
+ 1088 29975
= 29983 29984
+ 20078 8
+ 20078 1
+ 5 29987
= 29986 29988
all 29989
spec 34 1009 2753
spec 29990 11973 29991
spec 29985 1921 29992
subst 29969 29971 29845 29982 29993
refl 29965
law 29995
subst 29968 29964 29845 29994 29996
+ 20051 11514
+ 2139 29975
= 29998 29999
spec 29990 64 29991
spec 30000 29957 30001
subst 29963 29965 29846 29997 30002
* 717 1
+ 1921 30004
+ 1009 30005
+ 20051 29834
= 30007 29975
= 29834 1
+ 64 11973
+ 1921 30010
+ 2139 1088
+ 17821 30012
= 30013 1
+ 1921 11973
+ 64 30015
+ 17821 1088
+ 2139 30017
= 30018 11514
spec 25962 11973 25963
refl 30016
law 30021
subst 30019 30015 29957 30020 30022
+ 17821 11514
= 30024 29877
spec 26123 64 26124
spec 30025 11973 30026
subst 30014 30016 29958 30023 30027
= 29834 17893
= 29833 1
* 29851 1
* 29853 5
= 30032 1
+ 59 12417
+ 69 17009
= 30035 1
+ 64 12417
+ 2139 17009
= 30038 11514
refl 30037
law 30040
subst 30039 12417 11973 17514 30041
= 30035 17694
refl 30034
law 30044
subst 30043 59 64 25201 30045
subst 30036 30037 30010 30042 30046
spec 29932 1 29938
subst 30033 30034 30010 30047 30048
= 29833 64
refl 30004
law 30051
subst 30050 717 29851 29950 30052
subst 30030 30031 30010 30049 30053
refl 30005
law 30055
subst 30029 30004 30010 30054 30056
subst 30009 30011 29958 30028 30057
refl 30006
law 30059
subst 30008 30005 29958 30058 30060
+ 1 29834
= 29835 30062
+ 1289 30005
refl 30064
law 30065
subst 30063 1289 1009 29899 30066
subst 29843 30006 29959 30061 30067
subst 29843 29959 29846 30003 30068
subst 29843 29846 29847 29956 30069
subst 29837 113 17 29842 30070
subst 29827 717 127 29832 30071
mp 29823 29824 30072
intro 30073
mp 29820 2753 30074
intro 30075
gen 30076
mp 116 2753 30077
intro 30078
dne 30079
mp 29816 2753 30080
intro 30081
gen 30082
mp 131 2753 30083
intro 30084
dne 30085
intro 30086
intro 30087
gen 30088
gen 30089
gen 30090
gen 30091
mp 158 29812 30092
intro 30093
+ 11714 1
= 30095 133
imp 30096 89
all 30097
imp 30098 89
+ 1292 1
= 30100 11714
imp 30101 89
all 30102
imp 30103 89
+ 11714 8
= 30105 133
spec 30102 8 2753
+ 1292 18
= 30108 11617
+ 23083 1
= 30108 30110
= 30108 1
+ 5 18474
+ 1 30113
+ 717 113
+ 23083 11579
= 1 30116
= 30116 1
+ 29851 11617
+ 29853 29777
= 30120 1
+ 1 18474
+ 5 30122
spec 32 18474 23523
+ 359 11617
+ 5 30125
+ 750 29777
+ 17 30127
= 30128 25
= 30127 1
+ 1 11714
+ 5 1292
= 30132 8
spec 17681 112 17682
refl 30131
law 30135
subst 30133 11714 18474 30134 30136
+ 757 8
+ 5 2537
= 30138 30139
all 30140
spec 34 359 2753
spec 30141 1 30142
spec 18446 112 30143
subst 30130 30131 30122 30137 30144
refl 30126
law 30146
subst 30129 30125 30122 30145 30147
+ 29853 1
+ 17 2542
= 30149 30150
spec 23189 359 23190
spec 30151 11617 30152
subst 30121 30126 30123 30148 30153
subst 30121 30123 30114 30124 30154
+ 29851 113
+ 29853 11579
= 30157 30149
refl 30156
law 30159
subst 30158 113 11617 29431 30160
+ 1 11579
= 30116 30162
refl 30115
law 30164
subst 30163 717 29851 29950 30165
subst 30118 30156 30119 30161 30166
subst 30118 30119 30114 30155 30167
subst 30117 30115 30114 30168 30165
+ 18474 13
+ 127 750
+ 30171 23234
= 30172 1
+ 1 29851
+ 112 30174
+ 5 29853
+ 127 30176
= 30177 1
+ 112 29851
+ 1 30179
+ 127 29853
+ 5 30181
= 30182 8
+ 127 25
= 30184 29763
spec 23663 5 23664
spec 30185 359 30186
refl 30180
law 30188
subst 30183 30179 30113 30187 30189
spec 18484 29851 23671
subst 30178 30180 30114 30190 30191
+ 359 13
+ 112 30193
+ 750 23234
+ 127 30195
= 30196 128
= 30195 1
+ 1 717
+ 5 23083
= 30200 8
refl 30199
law 30202
subst 30201 717 29851 29950 30203
spec 18446 5 30143
subst 30198 30199 30174 30204 30205
refl 30194
law 30207
subst 30197 30193 30174 30206 30208
+ 30171 1
+ 127 2542
= 30210 30211
+ 717 1
= 30213 23660
all 30214
spec 23 112 2753
spec 30215 359 30216
spec 30212 13 30217
subst 30173 30194 30175 30209 30218
subst 30173 30175 30114 30192 30219
+ 18474 8
+ 30171 18
= 30222 30210
refl 30221
law 30224
subst 30223 8 13 23466 30225
+ 1 18
= 30108 30227
refl 30105
law 30229
subst 30228 11714 18474 30134 30230
subst 30112 30221 30170 30226 30231
subst 30112 30170 30114 30220 30232
subst 30112 30114 30115 30169 30233
subst 30111 113 17 29842 30234
subst 30109 717 127 29832 30235
mp 30106 30107 30236
intro 30237
mp 30104 2753 30238
intro 30239
gen 30240
mp 116 2753 30241
intro 30242
dne 30243
mp 30099 2753 30244
intro 30245
gen 30246
mp 131 2753 30247
intro 30248
dne 30249
intro 30250
intro 30251
gen 30252
gen 30253
gen 30254
gen 30255
mp 145 30094 30256
intro 30257
= 18482 17
spec 27548 8 2753
+ 359 18
= 30261 1
= 30261 13
= 1 21133
subst 30264 11579 112 2753 21255
subst 7475 112 11579 30265 7876
+ 1 29777
+ 21133 5
= 1 30268
= 30268 1
+ 21419 5
= 30271 1
+ 5 7714
spec 32 127 23523
+ 17 717
= 30275 25
spec 18435 1 18436
refl 18483
law 30278
subst 30276 128 7714 30277 30279
+ 21419 1
+ 17 2244
= 30281 30282
spec 23189 127 23190
spec 30283 1 30284
subst 30272 18483 30273 30280 30285
subst 30272 30273 30267 30274 30286
= 30268 13
spec 18435 5 18436
refl 18500
law 30290
subst 30288 11579 29777 30289 30291
subst 30270 29786 30267 30287 30292
subst 30269 18500 30267 30293 30291
+ 127 13
+ 359 23234
= 30296 1
+ 5 21133
= 30298 8
refl 30162
law 30300
subst 30299 11579 29777 30289 30301
spec 18447 1 18448
spec 23662 5 30303
subst 30297 30162 30267 30302 30304
= 30261 2244
refl 18482
law 30307
subst 30306 8 13 23466 30308
subst 30262 30295 30267 30305 30309
subst 30262 30267 18500 30294 30310
subst 30263 11579 112 30266 30311
subst 30262 113 17 29842 30312
mp 30259 30260 30313
intro 30314
mp 27550 2753 30315
intro 30316
gen 30317
mp 116 2753 30318
intro 30319
dne 30320
mp 11039 2753 30321
intro 30322
gen 30323
mp 116 2753 30324
intro 30325
dne 30326
intro 30327
intro 30328
gen 30329
gen 30330
gen 30331
mp 126 30258 30332
intro 30333
= 11646 1
spec 106 0 2753
= 11648 1
subst 30337 5 1 2753 11652
mp 30335 30336 30338
intro 30339
intro 30340
gen 30341
gen 30342
mp 111 30334 30343
intro 30344
= 12990 193
spec 100 51 2753
= 1 6
subst 30348 193 219 14074 29578
subst 14052 219 193 30349 14050
mp 30346 30347 30350
intro 30351
gen 30352
mp 103 30345 30353
intro 30354
spec 95 1 2753
mp 3 30356 28201
intro 30357
gen 30358
mp 98 30355 30359
intro 30360
= 8640 1
spec 90 0 2753
mp 30362 30363 14056
intro 30364
gen 30365
mp 93 30361 30366
intro 30367
* 69 193
* 5 193
* 17 30370
= 30369 30371
imp 84 30372
all 30373
* 59 0
* 5 12996
= 30375 30376
ind 84
* 69 0
= 30379 1
= 9441 70
= 1 9490
mul0 1
law 30383
refl 12996
law 30385
subst 30382 12996 0 30384 30386
refl 9490
law 30388
subst 30381 0 12996 30387 30389
= 1 9441
subst 30391 9490 0 9505 30389
subst 2531 9490 30376 30390 30392
mul0 59
law 30394
subst 30380 0 30376 30393 30395
mp 30377 30378 30396
* 279 6
= 30398 1
+ 82 69
* 279 5
+ 30401 279
= 30402 1
+ 83 69
+ 26371 279
= 30405 1
+ 59 5
* 17 30407
+ 69 17
* 112 30409
= 30410 313
= 1 2363
mulS 5 1
law 30413
refl 30370
law 30415
subst 30412 30370 30407 30414 30416
refl 30408
law 30418
subst 30411 30407 30370 30417 30419
= 1 30410
* 112 254
+ 26371 313
= 30422 30423
spec 9938 59 9939
spec 30424 5 30425
subst 30421 30408 30404 30426 30419
subst 30406 30408 30371 30420 30427
= 30402 11628
refl 30400
law 30430
subst 30429 82 83 2753 30431
subst 30403 30404 30371 30428 30432
mulS 69 1
law 30434
subst 30399 30400 30371 30433 30435
intro 30436
gen 30437
mp 30374 30397 30438
gen 30439
gen 30440
mp 87 30368 30441
intro 30442
* 11586 5
= 30444 1
* 1 18
* 5 11586
= 30447 1
+ 14038 64
+ 1921 2139
= 30450 1
+ 70 64
+ 148 2139
= 30453 1070
spec 66 1 2753
spec 65 5 30455
refl 30452
law 30457
subst 30454 64 59 30456 30458
= 30450 11504
spec 65 17 30455
refl 30449
law 30462
subst 30460 14038 70 30461 30463
subst 30451 30452 77 30459 30464
* 5 113
+ 1921 59
= 30466 30467
spec 73 17 23328
spec 30468 5 30469
subst 30448 30449 77 30465 30470
* 11586 1
* 1 11586
= 30472 30473
spec 66 18 2753
spec 30474 1 30475
subst 30445 30446 77 30471 30476
gen 30477
gen 30478
gen 30479
mp 81 30443 30480
intro 30481
* 17 29602
* 17 193
+ 69 30484
= 30483 30485
imp 72 30486
all 30487
* 5 8640
+ 59 9490
= 30489 30490
ind 72
* 17 11646
= 30493 1
= 69 1
+ 59 0
+ 69 0
= 30497 254
refl 30496
law 30499
subst 30498 0 9490 30392 30500
= 1 30497
add0 59
law 30503
subst 30502 30496 59 30504 30500
subst 30495 30496 30490 30501 30505
= 30493 70
refl 30489
law 30508
subst 30507 8640 1 14056 30509
subst 30494 59 30490 30506 30510
mp 30491 30492 30511
* 112 29614
= 30513 1
* 17 9
s 18
* 112 30516
= 30517 1
+ 68 17
* 112 18
+ 30520 112
= 30521 1
+ 71 17
+ 279 148
+ 30524 112
= 30525 1
+ 70 17
+ 69 30527
+ 148 112
+ 279 30529
= 30530 280
* 112 6
= 1 30532
mulS 17 1
law 30534
refl 30484
law 30536
subst 30533 30484 30527 30535 30537
refl 30528
law 30539
subst 30531 30527 30484 30538 30540
+ 30524 1
+ 279 1070
= 30542 30543
+ 19614 1
+ 385 8
= 30545 30546
all 30547
spec 23 69 2753
spec 30548 70 30549
spec 30544 17 30550
subst 30526 30528 30485 30541 30551
= 30521 11617
refl 30519
law 30554
subst 30553 68 71 2753 30555
subst 30522 30523 30485 30552 30556
mulS 17 8
law 30558
subst 30518 30519 30485 30557 30559
= 30513 313
addS 5 1
law 30562
refl 30483
law 30564
subst 30561 29602 9 30563 30565
subst 30514 30515 30485 30560 30566
intro 30567
gen 30568
mp 30488 30512 30569
gen 30570
gen 30571
mp 75 30482 30572
intro 30573
= 30370 27221
imp 65 30575
all 30576
= 12996 48
ind 65
= 9490 1
= 1 28203
spec 49 1 2753
refl 48
law 30583
subst 30581 48 0 30582 30584
subst 30580 0 48 30585 30384
mp 30578 30579 30586
= 2363 1
= 30409 1
+ 64 5
* 6 17
= 1 30591
spec 62 1 2753
spec 61 5 30593
refl 27221
law 30595
subst 30592 27221 30590 30594 30596
= 30409 42
refl 30407
law 30599
subst 30598 59 64 2753 30600
subst 30589 30590 27221 30597 30601
subst 30588 30407 27221 30602 30414
intro 30603
gen 30604
mp 30577 30587 30605
gen 30606
mp 67 30574 30607
intro 30608
* 6 193
+ 30370 193
= 30610 30611
imp 61 30612
all 30613
+ 12996 0
= 29143 30615
ind 61
= 29147 1
= 1 9491
add0 12996
law 30620
refl 30615
law 30622
subst 30619 30615 12996 30621 30623
subst 2531 12996 30615 30624 30387
subst 30618 0 30615 30625 29151
mp 30616 30617 30626
* 168 6
= 30628 1
+ 25927 168
= 30630 1
+ 60 6
+ 69 5
+ 30633 168
= 30634 1
+ 60 5
s 30636
+ 30633 17
s 30638
= 30639 1
+ 30407 1
s 30641
+ 30409 5
s 30643
= 30644 1
+ 30407 193
+ 30409 6
= 30647 29604
refl 30646
law 30649
subst 30648 30407 30370 30417 30650
= 1 30647
addS 30407 1
law 30653
subst 30652 30646 30642 30654 30650
subst 30645 30646 30611 30651 30655
= 30639 193
+ 30633 1
+ 254 5
= 30658 30659
+ 687 1
+ 280 5
= 30661 30662
all 30663
spec 29 59 2753
spec 30664 1 30665
spec 30660 5 30666
refl 30637
law 30668
subst 30657 30636 30641 30667 30669
subst 30640 30642 30611 30656 30670
addS 60 5
law 30672
subst 30635 30637 30611 30671 30673
= 30630 17508
subst 30675 58 60 2753 29268
subst 30631 30632 30611 30674 30676
mulS 6 1
law 30678
subst 30629 29266 30611 30677 30679
intro 30680
gen 30681
mp 30614 30627 30682
gen 30683
mp 63 30609 30684
intro 30685
* 51 193
= 30687 193
imp 56 30688
all 30689
* 51 0
= 30691 0
ind 56
mul0 51
law 30694
mp 30692 30693 30695
* 51 6
= 30697 1
+ 55 51
+ 452 51
= 30700 1
+ 55 0
s 30702
+ 452 0
s 30704
= 30705 1
subst 14066 55 1 2753 14069
= 30705 193
add0 55
law 30709
refl 30703
law 30711
subst 30708 30702 55 30710 30712
subst 30706 14039 193 30707 30713
addS 55 0
law 30715
subst 30701 30703 193 30714 30716
mulS 51 1
law 30718
subst 30698 30699 193 30717 30719
intro 30720
gen 30721
mp 30690 30696 30722
mp 57 30686 30723
intro 30724
= 23276 1
+ 12996 1
+ 9490 5
= 30728 1
= 30728 13
refl 30727
law 30731
subst 30730 12996 0 30384 30732
subst 30729 2 1 28201 30733
mulS 1 0
law 30735
subst 30726 30727 1 30734 30736
gen 30737
mp 54 30725 30738
intro 30739
* 0 193
= 30741 0
imp 49 30742
all 30743
* 0 0
= 30745 0
ind 49
mul0 0
law 30748
mp 30746 30747 30749
* 0 6
= 30751 1
+ 48 0
+ 28203 0
= 30754 1
add0 48
law 30756
subst 30755 48 0 2753 30757
mulS 0 1
law 30759
subst 30752 30753 0 30758 30760
intro 30761
gen 30762
mp 30744 30750 30763
mp 50 30740 30764
intro 30765
= 113 25
imp 30767 7474
= 128 8
imp 30769 2796
all 30770
spec 40 17 2753
spec 30771 5 30772
spec 30768 1 30773
= 135 1
= 29660 1
spec 14 5 14049
subst 30776 13 8 30777 2753
subst 30775 42 8 30778 29696
mp 36 30774 30779
intro 30780
gen 30781
gen 30782
gen 30783
mp 47 30766 30784
intro 30785
+ 17 193
= 30787 29602
imp 30788 37
imp 38 30789
all 30790
= 11646 8640
imp 30792 104
ind 38
subst 30337 8640 1 14056 2753
subst 402 11646 1 30795 29619
intro 30796
mp 30793 30794 30797
= 29656 9
inj 25 8
law 30800
+ 112 6
= 30802 1
subst 30803 29602 9 30563 2753
= 1 30802
addS 17 1
law 30806
refl 30787
law 30808
subst 30805 30787 29656 30807 30809
subst 29658 30787 9 30804 30810
mp 30799 30801 30811
mp 36 2753 30812
intro 30813
intro 30814
gen 30815
mp 30791 30798 30816
gen 30817
gen 30818
mp 41 30786 30819
intro 30820
+ 112 18
= 30822 1
+ 11586 5
= 30824 1
+ 23234 1
+ 17 112
+ 30827 1
= 30828 23921
spec 23189 17 23190
spec 30829 1 30830
= 30824 13
spec 11618 5 11619
refl 19
law 30834
subst 30832 18 23234 30833 30835
subst 30825 30826 31 30831 30836
= 1 30824
+ 11586 1
= 30839 23920
spec 18502 5 18503
spec 30840 1 30841
subst 30838 19 20 30842 30835
subst 30823 19 31 30837 30843
gen 30844
gen 30845
gen 30846
mp 35 30821 30847
intro 30848
+ 17 13
+ 135 17
= 1 30851
spec 18502 1 18503
spec 23188 5 30853
refl 26
law 30855
subst 30852 26 30850 30854 30856
= 30822 113
refl 20
law 30859
subst 30858 8 13 23466 30860
subst 30823 30850 26 30857 30861
subst 30825 20 26 30862 30842
gen 30863
gen 30864
gen 30865
mp 30 30849 30866
intro 30867
+ 18 193
+ 17 29602
= 30869 30870
imp 21 30871
all 30872
+ 8 0
+ 5 8640
= 30874 30875
ind 21
+ 18 0
= 30878 1
= 18 25
= 1 11646
refl 8640
law 30882
subst 30881 8640 1 14056 30883
refl 8
law 30885
subst 30880 1 8640 30884 30886
add0 8
law 30888
subst 30879 8 30875 30887 30889
mp 30876 30877 30890
+ 11586 6
= 30892 1
s 19
s 30824
= 30895 1
s 20
s 30822
= 30898 1
+ 17 9
+ 112 30516
= 30901 113
= 1 29614
subst 30903 29602 9 30563 29630
refl 30900
law 30905
subst 30902 9 29602 30904 30906
= 1 30901
addS 17 8
law 30909
subst 30908 30900 30897 30910 30906
subst 30899 30900 30870 30907 30911
= 30895 193
refl 30894
law 30914
subst 30913 19 20 2753 30915
subst 30896 30897 30870 30912 30916
addS 18 1
law 30918
subst 30893 30894 30870 30917 30919
intro 30920
gen 30921
mp 30873 30891 30922
gen 30923
gen 30924
mp 24 30868 30925
intro 30926
= 29602 25687
imp 14 30928
all 30929
= 8640 2
ind 14
+ 0 5
= 1 30933
refl 2
law 30935
subst 30934 2 1 28201 30936
subst 30335 1 2 30937 14056
mp 30931 30932 30938
= 30516 1
s 13
= 1 25690
spec 11 1 2753
spec 10 5 30943
subst 30942 25687 30941 30944 25720
= 30516 193
refl 9
law 30947
subst 30946 8 13 2753 30948
subst 30940 30941 25687 30945 30949
subst 29615 9 25687 30950 30563
intro 30951
gen 30952
mp 30930 30939 30953
gen 30954
mp 16 30927 30955
intro 30956
+ 6 193
s 29602
= 30958 30959
imp 10 30960
all 30961
+ 193 0
= 30963 14053
ind 10
+ 6 0
= 30966 1
subst 29556 1 8640 30884 29578
add0 193
law 30969
subst 30967 193 14053 30968 30970
mp 30964 30965 30971
+ 168 6
= 30973 1
s 7
s 25693
= 30976 1
s 9
s 30516
= 30979 193
refl 30978
law 30981
subst 30980 9 29602 30904 30982
= 30976 193
refl 30975
law 30985
subst 30984 7 9 2753 30986
subst 30977 30978 30959 30983 30987
addS 6 1
law 30989
subst 30974 30975 30959 30988 30990
intro 30991
gen 30992
mp 30962 30972 30993
gen 30994
mp 12 30957 30995
intro 30996
+ 0 193
= 30998 193
imp 3 30999
all 31000
= 9500 0
ind 3
mp 31002 31003 9502
+ 0 6
= 31005 1
s 2
s 30933
= 31008 193
refl 31007
law 31010
subst 31009 2 1 2753 31011
addS 0 1
law 31013
subst 31006 31007 193 31012 31014
intro 31015
gen 31016
mp 31001 31004 31017
mp 4 30997 31018"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n5 = n6)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n1))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n1))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n3))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n4))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → (n5 = n6)))))))))))) :=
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
