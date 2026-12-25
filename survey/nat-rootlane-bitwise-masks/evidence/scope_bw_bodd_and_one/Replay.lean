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
v n3
= 4 5
imp 3 6
+ 1 4
= 8 2
bot
imp 9 10
all 11
imp 12 10
v n1
s 14
+ 15 4
= 16 2
imp 17 10
all 18
imp 19 10
* 2 4
+ 21 14
v n4
= 22 23
imp 24 10
all 25
imp 26 10
imp 27 10
imp 20 28
imp 29 10
imp 13 30
imp 31 10
imp 7 32
imp 33 10
+ 2 4
* 1 14
s 36
= 35 37
imp 38 10
all 39
imp 40 10
v n2
* 4 37
+ 43 1
= 42 44
imp 45 10
all 46
imp 47 10
imp 48 10
imp 41 49
imp 50 10
s 42
+ 52 4
v n12
= 53 54
imp 55 10
all 56
imp 57 10
* 52 5
s 59
= 16 60
imp 61 10
all 62
imp 63 10
* 4 60
+ 65 14
= 23 66
imp 67 10
all 68
imp 69 10
imp 70 10
imp 64 71
imp 72 10
* 14 2
s 74
+ 75 4
s 52
* 77 5
s 78
= 76 79
imp 80 10
all 81
imp 82 10
* 4 79
+ 84 74
= 23 85
imp 86 10
all 87
imp 88 10
imp 89 10
imp 83 90
imp 91 10
imp 73 92
imp 58 93
all 94
all 95
v n9
s 97
+ 98 4
v n10
s 100
* 101 14
s 102
= 99 103
imp 104 10
all 105
imp 106 10
* 4 103
+ 108 97
= 42 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
imp 116 10
imp 96 117
imp 118 10
imp 119 10
imp 51 120
imp 121 10
imp 122 10
all 123
imp 124 10
imp 125 10
all 126
imp 127 10
v n6
= 129 0
v n5
= 131 0
imp 130 132
v n7
= 8 134
imp 135 10
all 136
imp 137 10
v n8
= 16 139
imp 140 10
all 141
imp 142 10
* 134 129
+ 144 4
= 145 54
imp 146 10
imp 143 147
imp 148 10
imp 149 10
all 150
imp 151 10
imp 138 152
imp 153 10
imp 133 154
imp 155 10
= 23 0
imp 130 157
* 134 131
+ 159 4
= 160 1
imp 161 10
imp 143 162
imp 163 10
imp 164 10
all 165
imp 166 10
imp 138 167
imp 168 10
imp 158 169
imp 170 10
= 5 0
imp 130 172
* 134 23
+ 174 4
= 175 100
imp 176 10
imp 143 177
imp 178 10
imp 179 10
all 180
imp 181 10
imp 138 182
imp 183 10
imp 173 184
imp 185 10
= 42 131
imp 3 187
s 5
+ 189 4
= 190 2
imp 191 10
all 192
imp 193 10
+ 21 5
= 195 129
imp 196 10
all 197
imp 198 10
imp 199 10
imp 194 200
imp 201 10
imp 13 202
imp 203 10
imp 188 204
imp 205 10
= 14 23
imp 3 207
= 53 2
imp 209 10
all 210
imp 211 10
+ 21 42
= 213 131
imp 214 10
all 215
imp 216 10
imp 217 10
imp 212 218
imp 219 10
imp 13 220
imp 221 10
imp 208 222
imp 223 10
* 0 14
= 4 225
imp 132 226
* 0 42
= 4 228
imp 157 229
imp 132 10
imp 157 10
= 42 0
= 14 0
= 4 0
imp 234 235
imp 233 236
imp 232 237
imp 231 238
= 14 1
imp 240 235
imp 233 241
imp 232 242
imp 231 243
= 42 1
imp 245 236
imp 232 246
imp 231 247
= 4 1
imp 240 249
imp 245 250
imp 232 251
imp 231 252
imp 253 10
imp 248 254
imp 255 10
imp 256 10
imp 244 257
imp 258 10
imp 259 10
imp 239 260
imp 261 10
imp 262 10
imp 230 263
imp 264 10
imp 265 10
imp 227 266
imp 267 10
imp 34 268
imp 224 269
imp 206 270
imp 186 271
imp 171 272
imp 156 273
imp 128 274
all 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
= 145 1
imp 284 10
imp 143 285
imp 286 10
imp 287 10
all 288
imp 289 10
imp 138 290
imp 291 10
imp 133 292
imp 293 10
= 160 54
imp 295 10
imp 143 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 138 301
imp 302 10
imp 158 303
imp 304 10
v n11
= 175 306
imp 307 10
imp 143 308
imp 309 10
imp 310 10
all 311
imp 312 10
imp 138 313
imp 314 10
imp 173 315
imp 316 10
imp 317 271
imp 305 318
imp 294 319
imp 128 320
all 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
= 42 4
imp 329 330
imp 283 331
imp 34 332
all 333
all 334
all 335
all 336"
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
= 902 757
* 902 17
= 5 2538
imp 1445 2539
* 757 112
= 5 2541
imp 1446 2542
imp 1445 89
imp 1446 89
= 5 935
imp 268 2546
imp 1328 2547
imp 2545 2548
imp 2544 2549
= 17 51
= 5 902
imp 2551 2552
imp 1328 2553
imp 2545 2554
imp 2544 2555
= 112 51
= 5 757
imp 268 2558
imp 2557 2559
imp 2545 2560
imp 2544 2561
= 5 750
imp 2551 2563
imp 2557 2564
imp 2545 2565
imp 2544 2566
imp 2567 89
imp 2562 2568
imp 2569 89
imp 2570 89
imp 2556 2571
imp 2572 89
imp 2573 89
imp 2550 2574
imp 2575 89
imp 2576 89
imp 2543 2577
imp 2578 89
imp 2579 89
imp 2540 2580
imp 2581 89
* 902 112
= 1 2583
imp 1446 2584
* 757 17
= 1 2586
imp 1445 2587
= 1 935
imp 1328 2589
imp 268 2590
imp 2544 2591
imp 2545 2592
= 1 902
imp 2557 2594
imp 268 2595
imp 2544 2596
imp 2545 2597
= 1 757
imp 1328 2599
imp 2551 2600
imp 2544 2601
imp 2545 2602
= 1 750
imp 2557 2604
imp 2551 2605
imp 2544 2606
imp 2545 2607
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
imp 2598 2612
imp 2613 89
imp 2614 89
imp 2593 2615
imp 2616 89
imp 2617 89
imp 2588 2618
imp 2619 89
imp 2620 89
imp 2585 2621
imp 2622 89
imp 2623 104
imp 2582 2624
imp 1953 2625
imp 2008 2626
imp 2537 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
all 2634
all 2635
all 2636
all 2637
= 750 359
+ 1478 1
= 2640 1419
imp 2641 89
all 2642
imp 2643 89
+ 1424 935
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
imp 2652 89
imp 1413 2653
imp 2654 89
imp 2655 89
imp 466 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 750 0
imp 2665 1445
= 219 757
imp 2667 89
all 2668
imp 2669 89
= 7 902
imp 2671 89
all 2672
imp 2673 89
* 757 750
+ 2675 1
= 2676 1390
imp 2677 89
imp 2674 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2670 2683
imp 2684 89
imp 2666 2685
imp 2686 89
imp 2665 1446
* 757 359
+ 2689 1
= 2690 1469
imp 2691 89
imp 2674 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2670 2697
imp 2698 89
imp 2688 2699
imp 2700 89
imp 2665 1328
* 757 127
+ 2703 1
= 2704 1416
imp 2705 89
imp 2674 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2670 2711
imp 2712 89
imp 2702 2713
imp 2714 89
= 17 359
imp 1689 2716
= 380 450
imp 2718 89
all 2719
imp 2720 89
+ 1700 112
= 2722 750
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 1695 2729
imp 2730 89
imp 2717 2731
imp 2732 89
= 5 127
imp 1689 2734
= 169 450
imp 2736 89
all 2737
imp 2738 89
+ 1700 17
= 2740 359
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 1695 2747
imp 2748 89
imp 2735 2749
imp 2750 89
imp 1689 311
= 1754 127
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 1753 2757
imp 2758 89
imp 1695 2759
imp 2760 89
imp 2752 2761
imp 2762 89
v n14
* 2764 5
= 1 2765
imp 1445 2766
* 1648 17
= 1 2768
imp 1446 2769
= 1 1639
imp 269 2771
imp 268 2772
imp 2545 2773
imp 2544 2774
= 5 51
= 1 2764
imp 2776 2777
imp 268 2778
imp 2545 2779
imp 2544 2780
= 1 1648
imp 269 2782
imp 2551 2783
imp 2545 2784
imp 2544 2785
= 1 1390
imp 2776 2787
imp 2551 2788
imp 2545 2789
imp 2544 2790
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 89
imp 2781 2795
imp 2796 89
imp 2797 89
imp 2775 2798
imp 2799 89
imp 2800 89
imp 2770 2801
imp 2802 89
imp 2803 89
imp 2767 2804
imp 2805 89
imp 2763 2806
imp 2751 2807
imp 2733 2808
imp 2715 2809
imp 2701 2810
imp 2687 2811
imp 2664 2812
all 2813
all 2814
all 2815
all 2816
all 2817
all 2818
all 2819
all 2820
= 2676 1469
imp 2822 89
imp 2674 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2670 2828
imp 2829 89
imp 2666 2830
imp 2831 89
= 2690 1390
imp 2833 89
imp 2674 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2670 2839
imp 2840 89
imp 2688 2841
imp 2842 89
= 2704 935
imp 2844 89
imp 2674 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2670 2850
imp 2851 89
imp 2702 2852
imp 2853 89
imp 2854 2809
imp 2843 2855
imp 2832 2856
imp 2664 2857
all 2858
all 2859
all 2860
all 2861
all 2862
all 2863
all 2864
all 2865
imp 2866 104
imp 2821 2867
imp 2639 2868
all 2869
all 2870
all 2871
all 2872
all 2873
all 2874
all 2875
all 2876
imp 268 297
imp 2776 191
imp 268 2879
imp 2551 297
imp 2776 1131
imp 2551 2882
imp 2883 89
imp 2881 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2878 2890
imp 2891 89
imp 2892 331
imp 2776 2893
imp 1953 2894
all 2895
all 2896
all 2897
= 169 1416
imp 2899 89
all 2900
imp 2901 89
imp 2902 1410
all 2903
all 2904
* 1414 5
s 2906
= 1477 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 750
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 89
imp 2905 2921
imp 2922 89
imp 2923 89
imp 466 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
= 169 935
imp 2933 89
all 2934
imp 2935 89
imp 2936 1410
all 2937
all 2938
s 757
* 2940 5
s 2941
= 1589 2942
imp 2943 89
all 2944
imp 2945 89
* 1 2942
+ 2947 359
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
imp 2955 89
imp 2939 2956
imp 2957 89
imp 2958 89
imp 466 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 359 127
imp 291 2464
imp 2968 2969
imp 2967 2970
imp 2932 2971
all 2972
all 2973
all 2974
all 2975
all 2976
all 2977
= 902 0
= 17 127
imp 1689 2980
= 2722 359
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2721 2986
imp 2987 89
imp 1695 2988
imp 2989 89
imp 2981 2990
imp 2991 89
imp 1689 1049
= 2740 127
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2739 2998
imp 2999 89
imp 1695 3000
imp 3001 89
imp 2993 3002
imp 3003 89
* 757 5
= 1 3005
imp 1446 3006
* 750 17
= 1 3008
imp 1328 3009
imp 1328 89
imp 269 2594
imp 268 3012
imp 3011 3013
imp 2545 3014
imp 2776 2599
imp 268 3016
imp 3011 3017
imp 2545 3018
imp 269 2604
imp 2551 3020
imp 3011 3021
imp 2545 3022
= 1 359
imp 2776 3024
imp 2551 3025
imp 3011 3026
imp 2545 3027
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 3019 3032
imp 3033 89
imp 3034 89
imp 3015 3035
imp 3036 89
imp 3037 89
imp 3010 3038
imp 3039 89
imp 3040 89
imp 3007 3041
imp 3042 89
imp 3026 89
imp 3021 3044
imp 3045 89
imp 3046 89
imp 3017 3047
imp 3048 89
imp 3049 89
imp 3013 3050
imp 3051 89
imp 3043 3052
imp 3004 3053
imp 2992 3054
imp 2979 3055
all 3056
all 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
all 3064
imp 2892 191
imp 269 3066
imp 1953 3067
all 3068
all 3069
all 3070
= 1589 112
imp 3072 89
all 3073
imp 3074 89
imp 3075 2475
imp 1616 3076
all 3077
all 3078
all 3079
all 3080
all 3081
imp 2023 186
imp 2218 3083
imp 430 3084
imp 2243 3085
all 3086
all 3087
all 3088
all 3089
all 3090
= 1477 359
imp 3092 89
all 3093
imp 3094 89
imp 291 2474
imp 3095 3096
imp 2967 3097
imp 2932 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
= 1589 750
imp 3106 89
all 3107
imp 3108 89
imp 3109 3096
imp 2967 3110
imp 2932 3111
all 3112
all 3113
all 3114
all 3115
all 3116
all 3117
= 127 359
imp 3119 89
imp 3120 3096
imp 2967 3121
imp 2932 3122
all 3123
all 3124
all 3125
all 3126
all 3127
all 3128
v n16
= 169 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 1410
all 3135
all 3136
s 1648
+ 3138 1
s 2764
* 3140 5
s 3141
= 3139 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 1648
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 89
imp 3137 3156
imp 3157 89
imp 3158 89
imp 466 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
v n19
= 169 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 1410
all 3173
all 3174
v n17
s 3176
* 3177 5
s 3178
= 1589 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 359
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3192 89
imp 3175 3193
imp 3194 89
imp 3195 89
imp 466 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
= 280 3130
imp 3205 89
imp 278 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 274 3211
imp 3212 89
imp 270 3213
imp 3214 89
= 1 1469
imp 1765 3216
imp 3215 3217
imp 3204 3218
all 3219
all 3220
all 3221
v n21
= 2676 3223
imp 3224 89
imp 2674 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 2670 3230
imp 3231 89
imp 2666 3232
imp 3233 89
= 2690 3168
imp 3235 89
imp 2674 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 2670 3241
imp 3242 89
imp 2688 3243
imp 3244 89
v n18
= 2704 3246
imp 3247 89
imp 2674 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 2670 3253
imp 3254 89
imp 2702 3255
imp 3256 89
* 0 5
= 1 3258
imp 1445 3259
* 0 17
= 1 3261
imp 1446 3262
imp 2545 2878
imp 2544 3264
imp 2545 2880
imp 2544 3266
imp 2545 2881
imp 2544 3268
imp 2545 2883
imp 2544 3270
imp 3271 89
imp 3269 3272
imp 3273 89
imp 3274 89
imp 3267 3275
imp 3276 89
imp 3277 89
imp 3265 3278
imp 3279 89
imp 3280 89
imp 3263 3281
imp 3282 89
imp 3283 89
imp 3260 3284
imp 3285 89
imp 2763 3286
imp 2751 3287
imp 2733 3288
imp 3257 3289
imp 3245 3290
imp 3234 3291
imp 2664 3292
all 3293
all 3294
all 3295
all 3296
all 3297
all 3298
all 3299
all 3300
= 2676 1648
imp 3302 89
imp 2674 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 2670 3308
imp 3309 89
imp 2666 3310
imp 3311 89
= 757 1469
imp 3313 2594
imp 3313 89
imp 3315 191
imp 3316 89
imp 3314 3317
imp 3318 89
imp 2763 3319
imp 2751 3320
imp 2733 3321
imp 2715 3322
imp 2701 3323
imp 3312 3324
imp 2664 3325
imp 3301 3326
imp 3222 3327
imp 3167 3328
all 3329
all 3330
all 3331
all 3332
all 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
all 3340
all 3341
imp 1765 311
imp 1838 3343
imp 1827 3344
all 3345
all 3346
all 3347
imp 2715 3289
imp 2701 3349
imp 3312 3350
imp 2664 3351
all 3352
all 3353
all 3354
all 3355
all 3356
all 3357
all 3358
all 3359
* 1 17
= 5 3361
imp 2128 3362
imp 3360 3363
imp 3348 3364
imp 1616 3365
all 3366
all 3367
all 3368
all 3369
all 3370
= 1477 2942
imp 3372 89
all 3373
imp 3374 89
+ 2947 750
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 89
imp 2939 3384
imp 3385 89
imp 3386 89
imp 466 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 1589 1419
imp 3396 89
all 3397
imp 3398 89
+ 1424 359
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 89
imp 1413 3408
imp 3409 89
imp 3410 89
imp 466 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
= 280 935
imp 3420 89
imp 278 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 274 3426
imp 3427 89
imp 270 3428
imp 3429 89
imp 3430 3343
imp 3419 3431
all 3432
all 3433
all 3434
= 2676 2764
imp 3436 89
imp 2674 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 2670 3442
imp 3443 89
imp 2666 3444
imp 3445 89
imp 2843 3349
imp 3446 3447
imp 2664 3448
all 3449
all 3450
all 3451
all 3452
all 3453
all 3454
all 3455
all 3456
= 2690 2764
imp 3458 89
imp 2674 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 2670 3464
imp 3465 89
imp 2688 3466
imp 3467 89
= 2704 1469
imp 3469 89
imp 2674 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 2670 3475
imp 3476 89
imp 2702 3477
imp 3478 89
imp 3479 3289
imp 3468 3480
imp 2687 3481
imp 2664 3482
all 3483
all 3484
all 3485
all 3486
all 3487
all 3488
all 3489
all 3490
= 17 1209
imp 2128 3492
imp 3491 3493
imp 3457 3494
imp 3435 3495
imp 3395 3496
all 3497
all 3498
all 3499
all 3500
all 3501
all 3502
= 51 0
imp 3504 191
= 219 51
imp 3506 89
all 3507
imp 3508 89
= 7 51
imp 3510 89
all 3511
imp 3512 89
+ 452 1
= 3514 17
imp 3515 89
imp 3513 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3509 3521
imp 3522 89
imp 3505 3523
imp 3524 89
imp 3525 1748
all 3526
all 3527
hyp
spec 53 1 3529
= 2676 51
imp 3531 89
imp 2674 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 2670 3537
imp 3538 89
imp 2666 3539
imp 3540 89
imp 2843 3480
imp 3541 3542
imp 2664 3543
all 3544
all 3545
all 3546
all 3547
all 3548
all 3549
all 3550
all 3551
= 2690 51
imp 3553 89
imp 2674 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 2670 3559
imp 3560 89
imp 2688 3561
imp 3562 89
imp 3563 3349
imp 2687 3564
imp 2664 3565
all 3566
all 3567
all 3568
all 3569
all 3570
all 3571
all 3572
all 3573
imp 470 1410
all 3575
all 3576
= 1589 453
imp 3578 89
all 3579
imp 3580 89
+ 458 359
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3589 89
imp 3577 3590
imp 3591 89
imp 3592 89
imp 466 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
= 280 757
imp 3602 89
imp 278 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 274 3608
imp 3609 89
imp 270 3610
imp 3611 89
imp 3612 3343
imp 3601 3613
all 3614
all 3615
all 3616
imp 3577 509
imp 3618 89
imp 3619 89
imp 466 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3601 3344
all 3629
all 3630
all 3631
imp 3563 3480
imp 3312 3633
imp 2664 3634
all 3635
all 3636
all 3637
all 3638
all 3639
all 3640
all 3641
all 3642
= 2690 1648
imp 3644 89
imp 2674 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 2670 3650
imp 3651 89
imp 2688 3652
imp 3653 89
= 2704 1390
imp 3655 89
imp 2674 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 2670 3661
imp 3662 89
imp 2702 3663
imp 3664 89
imp 3665 3289
imp 3654 3666
imp 3541 3667
imp 2664 3668
all 3669
all 3670
all 3671
all 3672
all 3673
all 3674
all 3675
all 3676
= 112 52
imp 2128 3678
imp 3677 3679
imp 3643 3680
imp 3632 3681
imp 3628 3682
imp 3601 3431
all 3684
all 3685
all 3686
imp 3446 3564
imp 2664 3688
all 3689
all 3690
all 3691
all 3692
all 3693
all 3694
all 3695
all 3696
= 2704 1648
imp 3698 89
imp 2674 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 2670 3704
imp 3705 89
imp 2702 3706
imp 3707 89
imp 3708 3289
imp 3468 3709
imp 3541 3710
imp 2664 3711
all 3712
all 3713
all 3714
all 3715
all 3716
all 3717
all 3718
all 3719
= 127 52
imp 2128 3721
imp 3720 3722
imp 3697 3723
imp 3687 3724
imp 3628 3725
all 3726
= 280 1416
imp 3728 89
imp 278 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 274 3734
imp 3735 89
imp 270 3736
imp 3737 89
imp 3738 3343
imp 3601 3739
all 3740
all 3741
all 3742
= 2676 1639
imp 3744 89
imp 2674 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 2670 3750
imp 3751 89
imp 2666 3752
imp 3753 89
imp 3754 3564
imp 2664 3755
all 3756
all 3757
all 3758
all 3759
all 3760
all 3761
all 3762
all 3763
= 2690 1639
imp 3765 89
imp 2674 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 2670 3771
imp 3772 89
imp 2688 3773
imp 3774 89
imp 3775 3480
imp 3541 3776
imp 2664 3777
all 3778
all 3779
all 3780
all 3781
all 3782
all 3783
all 3784
all 3785
= 17 52
imp 2128 3787
imp 3786 3788
imp 3764 3789
imp 3743 3790
imp 3628 3791
all 3792
all 3793
= 1477 453
imp 3795 89
all 3796
imp 3797 89
+ 458 750
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 89
imp 3577 3807
imp 3808 89
imp 3809 89
imp 466 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
= 280 1469
imp 3819 89
imp 278 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 274 3825
imp 3826 89
imp 270 3827
imp 3828 89
imp 3829 3343
imp 3601 3830
all 3831
all 3832
all 3833
= 2676 3130
imp 3835 89
imp 2674 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 2670 3841
imp 3842 89
imp 2666 3843
imp 3844 89
imp 3845 3447
imp 2664 3846
all 3847
all 3848
all 3849
all 3850
all 3851
all 3852
all 3853
all 3854
= 2690 3130
imp 3856 89
imp 2674 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 2670 3862
imp 3863 89
imp 2688 3864
imp 3865 89
imp 3866 3480
imp 2687 3867
imp 2664 3868
all 3869
all 3870
all 3871
all 3872
all 3873
all 3874
all 3875
all 3876
imp 3877 3493
imp 3855 3878
imp 3834 3879
imp 3818 3880
all 3881
all 3882
all 3883
imp 1747 3343
imp 3419 3885
all 3886
all 3887
all 3888
= 2676 3176
imp 3890 89
imp 2674 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 2670 3896
imp 3897 89
imp 2666 3898
imp 3899 89
imp 3900 3447
imp 2664 3901
all 3902
all 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
= 2690 3176
imp 3911 89
imp 2674 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 2670 3917
imp 3918 89
imp 2688 3919
imp 3920 89
imp 3921 3480
imp 2687 3922
imp 2664 3923
all 3924
all 3925
all 3926
all 3927
all 3928
all 3929
all 3930
all 3931
imp 3932 3493
imp 3910 3933
imp 3889 3934
imp 3395 3935
all 3936
all 3937
all 3938
all 3939
spec 3502 112 3529
spec 3940 0 3941
spec 3884 51 3942
spec 3794 17 3943
spec 3727 5 3944
spec 3683 1 3945
spec 520 450 3529
mp 3628 3946 3947
= 112 750
imp 1689 3949
= 1701 757
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 1699 3955
imp 3956 89
imp 1695 3957
imp 3958 89
imp 3950 3959
imp 3960 89
imp 1689 2604
= 1754 757
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 1753 3967
imp 3968 89
imp 1695 3969
imp 3970 89
imp 3962 3971
imp 3972 89
imp 1689 2558
= 2740 902
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 2739 3979
imp 3980 89
imp 1695 3981
imp 3982 89
imp 3974 3983
imp 3984 89
imp 1689 2599
= 1754 902
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 1753 3991
imp 3992 89
imp 1695 3993
imp 3994 89
imp 3986 3995
imp 3996 89
imp 3997 104
imp 3985 3998
imp 1689 2552
= 2740 935
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 2739 4005
imp 4006 89
imp 1695 4007
imp 4008 89
imp 4000 4009
imp 4010 89
imp 1689 2594
= 1754 935
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 1753 4017
imp 4018 89
imp 1695 4019
imp 4020 89
imp 4012 4021
imp 4022 89
imp 4023 104
imp 4011 4024
all 4025
= 1051 1416
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 952 4031
imp 4032 89
imp 274 4033
imp 4034 89
imp 2547 4035
imp 4036 89
imp 268 2589
= 314 1416
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 253 4043
imp 4044 89
imp 274 4045
imp 4046 89
imp 4038 4047
imp 4048 89
imp 4049 104
imp 4037 4050
all 4051
all 4052
spec 1067 750 3529
spec 4053 450 4054
spec 4026 1 4055
spec 3999 112 4056
imp 1689 104
= 2740 5
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 2739 4063
imp 4064 89
imp 1695 4065
imp 4066 89
imp 4058 4067
imp 4068 89
imp 3504 269
* 51 17
+ 4071 1
= 4072 757
imp 4073 89
imp 3513 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 3509 4079
imp 4080 89
imp 4070 4081
imp 4082 89
= 3514 902
imp 4084 89
imp 3513 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3509 4090
imp 4091 89
imp 3505 4092
imp 4093 89
imp 4094 2599
spec 3527 750 3529
spec 4095 5 4096
imp 191 268
+ 1921 1
= 4099 902
imp 4100 89
imp 336 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 223 4106
imp 4107 89
imp 4098 4108
imp 4109 89
imp 3577 1119
imp 4111 89
imp 4112 89
imp 466 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 1131
spec 1133 450 3529
spec 4122 17 4123
mp 3601 4124 3529
subst 4110 17 51 4125 3529
mp 4083 4097 4126
subst 4069 5 750 4127 3529
mp 3973 4057 4128
mp 3961 4129 3529
intro 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
mp 3617 3948 4136
mp 3574 4137 3529
mp 3552 4138 3529
spec 217 1 3529
spec 216 51 4140
mp 2760 3529 3529
intro 4142
intro 4143
mp 2762 3529 4144
intro 4145
dne 4146
spec 229 51 3529
mp 1695 4147 4148
mp 1753 3529 3529
intro 4150
intro 4151
mp 2758 4149 4152
intro 4153
dne 4154
mp 1753 4141 4155
mp 2128 4139 4156
subst 1766 52 1 3530 4157
intro 4158
intro 4159
intro 4160
gen 4161
gen 4162
gen 4163
gen 4164
intro 4165
= 4072 17
imp 4167 89
imp 3513 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3509 4173
imp 4174 89
imp 4070 4175
imp 4176 89
= 4072 112
imp 4178 89
imp 3513 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 3509 4184
imp 4185 89
imp 4070 4186
imp 4187 89
= 3514 112
imp 4189 89
imp 3513 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 3509 4195
imp 4196 89
imp 3505 4197
imp 4198 89
imp 4199 104
imp 4188 4200
= 4072 127
imp 4202 89
imp 3513 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 3509 4208
imp 4209 89
imp 4070 4210
imp 4211 89
= 3514 127
imp 4213 89
imp 3513 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 3509 4219
imp 4220 89
imp 3505 4221
imp 4222 89
imp 4223 104
imp 4212 4224
all 4225
imp 1638 104
imp 2463 4227
all 4228
all 4229
spec 1086 5 3529
spec 4230 51 4231
spec 4226 1 4232
spec 4201 5 4233
mp 3525 4234 3529
+ 452 0
= 4236 5
imp 4237 89
imp 3509 4238
imp 4239 89
imp 3504 268
* 51 112
+ 4242 1
= 4243 112
imp 4244 89
imp 3513 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 3509 4250
imp 4251 89
imp 4241 4252
imp 4253 89
imp 4170 4254
imp 4192 4212
all 4256
= 254 127
imp 4258 89
imp 253 4259
imp 4260 89
imp 4261 2463
all 4262
all 4263
spec 295 5 3529
spec 4264 51 4265
spec 4257 5 4266
spec 4255 0 4267
spec 229 0 3529
mp 3509 3529 4269
+ 4071 0
= 4271 1
+ 5 0
add0 5
law 4274
+ 1 0
= 4271 4276
spec 56 5 3529
refl 4236
law 4279
subst 4277 452 5 4278 4280
subst 4272 4273 5 4275 4281
mp 4237 4270 4282
intro 4283
mp 4240 4268 4284
mp 4177 4235 4285
intro 4286
gen 4287
gen 4288
mp 3528 4166 4289
intro 4290
+ 2940 1
= 4292 2907
imp 4293 89
all 4294
imp 4295 89
+ 2912 757
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 89
imp 2905 4305
imp 4306 89
imp 4307 89
imp 466 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
= 169 1648
imp 4317 89
all 4318
imp 4319 89
imp 4320 1410
all 4321
all 4322
s 1469
* 4324 5
s 4325
= 1589 4326
imp 4327 89
all 4328
imp 4329 89
* 1 4326
+ 4331 359
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4330 4337
imp 4338 89
imp 4339 89
imp 4323 4340
imp 4341 89
imp 4342 89
imp 466 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 3739
all 4352
all 4353
all 4354
imp 3654 3480
imp 3754 4356
imp 2664 4357
all 4358
all 4359
all 4360
all 4361
all 4362
all 4363
all 4364
all 4365
* 1 127
= 17 4367
imp 2128 4368
imp 4366 4369
imp 4355 4370
imp 4316 4371
= 169 2764
imp 4373 89
all 4374
imp 4375 89
imp 4376 1410
all 4377
all 4378
s 1390
* 4380 5
s 4381
= 1589 4382
imp 4383 89
all 4384
imp 4385 89
* 1 4382
+ 4387 359
= 17 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4386 4393
imp 4394 89
imp 4395 89
imp 4379 4396
imp 4397 89
imp 4398 89
imp 466 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 3830
all 4408
all 4409
all 4410
imp 3468 3349
imp 3845 4412
imp 2664 4413
all 4414
all 4415
all 4416
all 4417
all 4418
all 4419
all 4420
all 4421
* 1 359
= 5 4423
imp 2128 4424
imp 4422 4425
imp 4411 4426
imp 1803 4427
all 4428
= 169 1639
imp 4430 89
all 4431
imp 4432 89
imp 4433 1410
all 4434
all 4435
* 3138 5
s 4437
= 1589 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 359
= 17 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 4451 89
imp 4436 4452
imp 4453 89
imp 4454 89
imp 466 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 3885
all 4464
all 4465
all 4466
imp 3900 3350
imp 2664 4468
all 4469
all 4470
all 4471
all 4472
all 4473
all 4474
all 4475
all 4476
imp 4477 3363
imp 4467 4478
imp 3419 4479
all 4480
all 4481
= 280 1648
imp 4483 89
imp 278 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 274 4489
imp 4490 89
imp 270 4491
imp 4492 89
imp 4493 3343
imp 1827 4494
all 4495
all 4496
all 4497
= 2676 3246
imp 4499 89
imp 2674 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 2670 4505
imp 4506 89
imp 2666 4507
imp 4508 89
imp 4509 3350
imp 2664 4510
all 4511
all 4512
all 4513
all 4514
all 4515
all 4516
all 4517
all 4518
imp 4519 3363
imp 4498 4520
imp 1616 4521
all 4522
all 4523
all 4524
spec 3370 359 3529
spec 4525 127 4526
spec 4482 112 4527
spec 4429 5 4528
spec 4372 1 4529
mp 3395 4530 3529
mp 3435 4531 3529
mp 3457 4532 3529
mp 2128 4533 3529
imp 3775 3666
imp 3312 4535
imp 2664 4536
all 4537
all 4538
all 4539
all 4540
all 4541
all 4542
all 4543
all 4544
imp 2854 3289
imp 3654 4546
imp 3754 4547
imp 2664 4548
all 4549
all 4550
all 4551
all 4552
all 4553
all 4554
all 4555
all 4556
imp 4557 1766
imp 4545 4558
imp 1900 4559
imp 3866 3349
imp 3446 4561
imp 2664 4562
all 4563
all 4564
all 4565
all 4566
all 4567
all 4568
all 4569
all 4570
imp 3468 4546
imp 3845 4572
imp 2664 4573
all 4574
all 4575
all 4576
all 4577
all 4578
all 4579
all 4580
all 4581
imp 4582 104
imp 4571 4583
imp 1900 4584
all 4585
imp 3754 3350
imp 2664 4587
all 4588
all 4589
all 4590
all 4591
all 4592
all 4593
all 4594
all 4595
imp 3775 4546
imp 2832 4597
imp 2664 4598
all 4599
all 4600
all 4601
all 4602
all 4603
all 4604
all 4605
all 4606
imp 4607 104
imp 4596 4608
imp 1900 4609
all 4610
all 4611
imp 2687 3350
imp 2664 4613
all 4614
all 4615
all 4616
all 4617
all 4618
all 4619
all 4620
all 4621
imp 2843 4546
imp 2832 4623
imp 2664 4624
all 4625
all 4626
all 4627
all 4628
all 4629
all 4630
all 4631
all 4632
imp 4633 104
imp 4622 4634
imp 1900 4635
all 4636
all 4637
all 4638
imp 3269 2792
imp 4640 89
imp 4641 89
imp 3267 4642
imp 4643 89
imp 4644 89
imp 3265 4645
imp 4646 89
imp 4647 89
imp 3263 4648
imp 4649 89
imp 4650 89
imp 3260 4651
imp 4652 89
imp 2763 4653
imp 2751 4654
imp 2733 4655
imp 2715 4656
imp 2701 4657
imp 2687 4658
imp 2664 4659
all 4660
all 4661
all 4662
all 4663
all 4664
all 4665
all 4666
all 4667
imp 2854 4656
imp 2843 4669
imp 2832 4670
imp 2664 4671
all 4672
all 4673
all 4674
all 4675
all 4676
all 4677
all 4678
all 4679
imp 4680 104
imp 4668 4681
imp 1900 4682
all 4683
all 4684
all 4685
all 4686
= 0 359
imp 3267 2795
imp 4689 89
imp 4690 89
imp 3265 4691
imp 4692 89
imp 4693 89
imp 2770 4694
imp 4695 89
imp 4696 89
imp 3260 4697
imp 4698 89
imp 2763 4699
imp 2751 4700
imp 2733 4701
imp 2715 4702
imp 2701 4703
imp 2687 4704
imp 2664 4705
all 4706
all 4707
all 4708
all 4709
all 4710
all 4711
all 4712
all 4713
imp 2854 4702
imp 2843 4715
imp 2832 4716
imp 2664 4717
all 4718
all 4719
all 4720
all 4721
all 4722
all 4723
all 4724
all 4725
imp 4726 104
imp 4714 4727
imp 4688 4728
all 4729
all 4730
all 4731
all 4732
all 4733
imp 3265 2798
imp 4735 89
imp 4736 89
imp 2770 4737
imp 4738 89
imp 4739 89
imp 2767 4740
imp 4741 89
imp 2763 4742
imp 2751 4743
imp 2733 4744
imp 2715 4745
imp 2701 4746
imp 2687 4747
imp 2664 4748
all 4749
all 4750
all 4751
all 4752
all 4753
all 4754
all 4755
all 4756
imp 2854 4745
imp 2843 4758
imp 2832 4759
imp 2664 4760
all 4761
all 4762
all 4763
all 4764
all 4765
all 4766
all 4767
all 4768
imp 4769 104
imp 4757 4770
imp 2639 4771
all 4772
all 4773
all 4774
all 4775
all 4776
all 4777
spec 2876 0 3529
spec 4778 0 4779
spec 4734 0 4780
spec 4687 51 4781
spec 4639 112 4782
spec 4612 359 4783
spec 4586 17 4784
spec 4560 5 4785
refl 0
law 4787
mp 1900 4786 4788
mp 3491 4789 3529
mp 3457 4790 3529
subst 1766 5 1209 4534 4791
intro 4792
intro 4793
intro 4794
intro 4795
intro 4796
gen 4797
gen 4798
gen 4799
gen 4800
gen 4801
gen 4802
mp 3503 4291 4803
intro 4804
= 112 1209
refl 1
law 4807
subst 1748 1 51 3529 4808
= 1 4242
spec 56 17 3529
refl 4071
law 4812
subst 4810 4071 17 4811 4813
subst 4806 51 1 4809 4814
imp 3738 1767
imp 1827 4816
imp 1712 4817
imp 1468 4818
imp 1803 4819
all 4820
all 4821
all 4822
all 4823
all 4824
all 4825
all 4826
= 1457 1416
imp 4828 89
imp 1455 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 1451 4834
imp 4835 89
imp 1447 4836
imp 4837 89
imp 4838 1841
imp 1803 4839
all 4840
all 4841
all 4842
all 4843
all 4844
all 4845
all 4846
imp 4847 402
spec 2535 5 3529
spec 4848 17 4849
imp 1445 269
+ 3008 1
= 4852 1416
imp 4853 89
imp 1455 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 1451 4859
imp 4860 89
imp 4851 4861
imp 4862 89
imp 2665 191
+ 3005 1
= 4865 1648
imp 4866 89
imp 2674 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 2670 4872
imp 4873 89
imp 4864 4874
imp 4875 89
imp 4876 89
all 4877
= 254 2764
imp 4879 89
imp 253 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 301 4885
imp 4886 89
imp 297 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
spec 309 1469 3529
spec 4892 359 4893
= 127 5
imp 1765 89
all 4896
spec 352 1 3529
spec 351 450 4898
= 359 17
= 902 1390
imp 4901 89
= 750 1
= 17 112
imp 1689 4904
= 2722 127
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 2721 4910
imp 4911 89
imp 1695 4912
imp 4913 89
imp 4905 4914
imp 4915 89
= 757 0
imp 4917 1328
= 219 902
imp 4919 89
all 4920
imp 4921 89
= 7 935
imp 4923 89
all 4924
imp 4925 89
* 902 127
+ 4927 1
= 4928 1390
imp 4929 89
imp 4926 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4922 4935
imp 4936 89
imp 4918 4937
imp 4938 89
+ 1417 1
= 4940 4326
imp 4941 89
all 4942
imp 4943 89
+ 4331 1416
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 4323 4953
imp 4954 89
imp 4955 89
imp 466 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
= 169 3176
imp 4965 89
all 4966
imp 4967 89
imp 4968 1410
all 4969
all 4970
+ 3140 1
s 1639
* 4973 5
s 4974
= 4972 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 2764
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4988 89
imp 4971 4989
imp 4990 89
imp 4991 89
imp 466 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
= 169 3246
imp 5001 89
all 5002
imp 5003 89
imp 5004 1410
all 5005
all 5006
+ 4973 1
s 3130
* 5009 5
s 5010
= 5008 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 1639
= 17 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
imp 5024 89
imp 5007 5025
imp 5026 89
imp 5027 89
imp 466 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
+ 4324 1
= 5037 4382
imp 5038 89
all 5039
imp 5040 89
+ 4387 1469
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4379 5050
imp 5051 89
imp 5052 89
imp 466 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
= 935 1648
imp 5062 89
imp 2979 1446
= 219 935
imp 5065 89
all 5066
imp 5067 89
= 7 1416
imp 5069 89
all 5070
imp 5071 89
* 935 359
+ 5073 1
= 5074 1648
imp 5075 89
imp 5072 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5068 5081
imp 5082 89
imp 5064 5083
imp 5084 89
= 1 127
imp 1689 5086
= 1754 359
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 1753 5092
imp 5093 89
imp 1695 5094
imp 5095 89
imp 5087 5096
imp 5097 89
imp 5098 191
imp 5085 5099
imp 5063 5100
imp 5061 5101
imp 5036 5102
+ 5009 1
= 5104 3179
imp 5105 89
all 5106
imp 5107 89
+ 3184 3130
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
imp 5116 89
imp 3175 5117
imp 5118 89
imp 5119 89
imp 466 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
+ 4380 1
= 5129 4438
imp 5130 89
all 5131
imp 5132 89
+ 4443 1390
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 4436 5142
imp 5143 89
imp 5144 89
imp 466 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
= 1416 2764
imp 5154 89
= 935 0
imp 5156 269
= 219 1416
imp 5158 89
all 5159
imp 5160 89
= 7 1469
imp 5162 89
all 5163
imp 5164 89
* 1416 17
+ 5166 1
= 5167 2764
imp 5168 89
imp 5165 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5161 5174
imp 5175 89
imp 5157 5176
imp 5177 89
imp 5178 2474
imp 5155 5179
imp 5153 5180
imp 5128 5181
all 5182
v n20
= 169 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 1410
all 5189
all 5190
+ 3177 1
s 3246
* 5193 5
s 5194
= 5192 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 3176
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 89
imp 5191 5209
imp 5210 89
imp 5211 89
imp 466 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
= 1589 3142
imp 5221 89
all 5222
imp 5223 89
+ 3147 359
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 3137 5233
imp 5234 89
imp 5235 89
imp 466 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
= 1469 1639
imp 5245 89
= 280 1639
imp 5247 89
imp 278 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 274 5253
imp 5254 89
imp 270 5255
imp 5256 89
imp 5257 2474
imp 5246 5258
imp 5244 5259
imp 5220 5260
all 5261
all 5262
= 169 3223
imp 5264 89
all 5265
imp 5266 89
imp 5267 1410
all 5268
all 5269
s 3168
* 5271 5
s 5272
= 1477 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 750
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
imp 5286 89
imp 5270 5287
imp 5288 89
imp 5289 89
imp 466 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
= 1589 4975
imp 5299 89
all 5300
imp 5301 89
+ 4980 359
= 17 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5302 5308
imp 5309 89
imp 5310 89
imp 4971 5311
imp 5312 89
imp 5313 89
imp 466 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
= 1390 3130
imp 5323 89
imp 5324 3096
imp 5322 5325
imp 5298 5326
all 5327
all 5328
all 5329
v n22
= 169 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 1410
all 5336
all 5337
s 5184
* 5339 5
s 5340
= 1477 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 750
= 17 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 5354 89
imp 5338 5355
imp 5356 89
imp 5357 89
imp 466 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
= 127 3176
imp 5367 89
imp 5368 3096
imp 2967 5369
imp 5366 5370
all 5371
all 5372
all 5373
all 5374
spec 3128 1390 3529
spec 5375 902 5376
spec 5330 1469 5377
spec 5263 757 5378
spec 5183 112 5379
spec 5103 17 5380
mp 5000 5381 3529
mp 4964 5382 3529
mp 4902 5383 3529
mp 4939 5384 3529
mp 4916 5385 3529
refl 17
law 5387
subst 311 17 0 5386 5388
= 359 935
imp 4901 5390
imp 4902 1445
imp 5392 89
imp 5391 5393
= 359 750
imp 1689 5395
= 1477 450
imp 5397 89
all 5398
imp 5399 89
+ 1700 750
= 5401 757
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5400 5406
imp 5407 89
imp 1695 5408
imp 5409 89
imp 5396 5410
imp 5411 89
imp 4917 2665
* 902 757
+ 5414 1
= 5415 1469
imp 5416 89
imp 4926 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 4922 5422
imp 5423 89
imp 5413 5424
imp 5425 89
imp 4917 269
+ 2538 1
= 5428 2764
imp 5429 89
imp 4926 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 4922 5435
imp 5436 89
imp 5427 5437
imp 5438 89
= 2676 5331
imp 5440 89
imp 2674 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 2670 5446
imp 5447 89
imp 2666 5448
imp 5449 89
= 2690 5184
imp 5451 89
imp 2674 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 2670 5457
imp 5458 89
imp 2688 5459
imp 5460 89
= 2704 3168
imp 5462 89
imp 2674 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 2670 5468
imp 5469 89
imp 2702 5470
imp 5471 89
imp 5472 3289
imp 5461 5473
imp 5450 5474
imp 2664 5475
all 5476
all 5477
all 5478
all 5479
all 5480
all 5481
all 5482
all 5483
= 1589 5195
imp 5485 89
all 5486
imp 5487 89
+ 5200 359
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
imp 5191 5497
imp 5498 89
imp 5499 89
imp 466 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 280 3176
imp 5509 89
imp 278 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 274 5515
imp 5516 89
imp 270 5517
imp 5518 89
imp 1765 2787
imp 5519 5520
imp 5508 5521
all 5522
all 5523
all 5524
= 1589 5273
imp 5526 89
all 5527
imp 5528 89
+ 5278 359
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 5270 5538
imp 5539 89
imp 5540 89
imp 466 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 280 3246
imp 5550 89
imp 278 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 274 5556
imp 5557 89
imp 270 5558
imp 5559 89
imp 1765 2782
imp 5560 5561
imp 5549 5562
all 5563
all 5564
all 5565
v n23
= 2676 5567
imp 5568 89
imp 2674 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 2670 5574
imp 5575 89
imp 2666 5576
imp 5577 89
= 2690 3223
imp 5579 89
imp 2674 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 2670 5585
imp 5586 89
imp 2688 5587
imp 5588 89
= 2704 5184
imp 5590 89
imp 2674 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 2670 5596
imp 5597 89
imp 2702 5598
imp 5599 89
imp 5600 3289
imp 5589 5601
imp 5578 5602
imp 2664 5603
all 5604
all 5605
all 5606
all 5607
all 5608
all 5609
all 5610
all 5611
imp 2979 268
* 935 112
+ 5614 1
= 5615 1639
imp 5616 89
imp 5072 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5068 5622
imp 5623 89
imp 5613 5624
imp 5625 89
imp 2979 4917
* 935 902
+ 5628 1
= 5629 1390
imp 5630 89
imp 5072 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5068 5636
imp 5637 89
imp 5627 5638
imp 5639 89
= 5 17
imp 1689 5641
= 2740 112
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 2739 5647
imp 5648 89
imp 1695 5649
imp 5650 89
imp 5642 5651
imp 5652 89
= 1 1416
imp 5062 5654
imp 5063 191
imp 5656 89
imp 5655 5657
imp 5658 89
imp 3997 5659
imp 1712 5660
imp 5653 5661
imp 5640 5662
imp 5085 5663
imp 5626 5664
imp 5061 5665
imp 5612 5666
imp 5566 5667
imp 5036 5668
= 1589 5341
imp 5670 89
all 5671
imp 5672 89
+ 5346 359
= 17 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 89
imp 5338 5682
imp 5683 89
imp 5684 89
imp 466 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
= 280 3168
imp 5694 89
imp 278 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 274 5700
imp 5701 89
imp 270 5702
imp 5703 89
imp 1765 2777
imp 5704 5705
imp 5693 5706
all 5707
all 5708
all 5709
v n24
= 2676 5711
imp 5712 89
imp 2674 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 2670 5718
imp 5719 89
imp 2666 5720
imp 5721 89
= 2690 5331
imp 5723 89
imp 2674 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 2670 5729
imp 5730 89
imp 2688 5731
imp 5732 89
= 2704 3223
imp 5734 89
imp 2674 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 2670 5740
imp 5741 89
imp 2702 5742
imp 5743 89
imp 5744 3289
imp 5733 5745
imp 5722 5746
imp 2664 5747
all 5748
all 5749
all 5750
all 5751
all 5752
all 5753
all 5754
all 5755
imp 5156 1328
* 1416 127
+ 5758 1
= 5759 3130
imp 5760 89
imp 5165 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5161 5766
imp 5767 89
imp 5757 5768
imp 5769 89
imp 5156 1445
* 1416 750
+ 5772 1
= 5773 2764
imp 5774 89
imp 5165 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5161 5780
imp 5781 89
imp 5771 5782
imp 5783 89
imp 5156 2979
* 1416 935
+ 5786 1
= 5787 1648
imp 5788 89
imp 5165 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5161 5794
imp 5795 89
imp 5785 5796
imp 5797 89
= 5 359
imp 1689 5799
= 2740 750
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 2739 5805
imp 5806 89
imp 1695 5807
imp 5808 89
imp 5800 5809
imp 5810 89
imp 5154 3216
imp 5155 191
imp 5813 89
imp 5812 5814
imp 5815 89
imp 4023 5816
imp 5811 5817
imp 4916 5818
imp 5798 5819
imp 5784 5820
imp 5770 5821
imp 5153 5822
imp 5756 5823
imp 5710 5824
imp 5128 5825
all 5826
= 169 5567
imp 5828 89
all 5829
imp 5830 89
imp 5831 1410
all 5832
all 5833
s 3223
* 5835 5
s 5836
= 1589 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 359
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
imp 5850 89
imp 5834 5851
imp 5852 89
imp 5853 89
imp 466 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
= 280 5184
imp 5863 89
imp 278 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 274 5869
imp 5870 89
imp 270 5871
imp 5872 89
imp 1765 2771
imp 5873 5874
imp 5862 5875
all 5876
all 5877
all 5878
v n25
= 2676 5880
imp 5881 89
imp 2674 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 2670 5887
imp 5888 89
imp 2666 5889
imp 5890 89
= 2690 5567
imp 5892 89
imp 2674 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 2670 5898
imp 5899 89
imp 2688 5900
imp 5901 89
= 2704 5331
imp 5903 89
imp 2674 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 2670 5909
imp 5910 89
imp 2702 5911
imp 5912 89
imp 5913 3289
imp 5902 5914
imp 5891 5915
imp 2664 5916
all 5917
all 5918
all 5919
all 5920
all 5921
all 5922
all 5923
all 5924
= 1416 0
imp 5926 1446
= 219 1469
imp 5928 89
all 5929
imp 5930 89
= 7 1390
imp 5932 89
all 5933
imp 5934 89
* 1469 359
+ 5936 1
= 5937 3176
imp 5938 89
imp 5935 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5931 5944
imp 5945 89
imp 5927 5946
imp 5947 89
imp 5926 2665
* 1469 757
+ 5950 1
= 5951 1639
imp 5952 89
imp 5935 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5931 5958
imp 5959 89
imp 5949 5960
imp 5961 89
imp 5926 5156
* 1469 1416
+ 5964 1
= 5965 2764
imp 5966 89
imp 5935 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5931 5972
imp 5973 89
imp 5963 5974
imp 5975 89
imp 1689 2563
= 2740 757
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 2739 5982
imp 5983 89
imp 1695 5984
imp 5985 89
imp 5977 5986
imp 5987 89
imp 1689 2589
= 1754 1416
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 1753 5994
imp 5995 89
imp 1695 5996
imp 5997 89
imp 5989 5998
imp 5999 89
imp 5245 2787
imp 5246 191
imp 6002 89
imp 6001 6003
imp 6004 89
imp 6000 6005
imp 5988 6006
imp 2992 6007
imp 5976 6008
imp 5962 6009
imp 5948 6010
imp 3167 6011
imp 5925 6012
imp 5879 6013
imp 5220 6014
all 6015
all 6016
+ 5193 1
= 6018 5273
imp 6019 89
all 6020
imp 6021 89
+ 5278 3246
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 6030 89
imp 5270 6031
imp 6032 89
imp 6033 89
imp 466 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
= 169 5711
imp 6043 89
all 6044
imp 6045 89
imp 6046 1410
all 6047
all 6048
s 5331
* 6050 5
s 6051
= 1589 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 359
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6049 6066
imp 6067 89
imp 6068 89
imp 466 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
= 280 3223
imp 6078 89
imp 278 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 274 6084
imp 6085 89
imp 270 6086
imp 6087 89
= 1 3130
imp 1765 6089
imp 6088 6090
imp 6077 6091
all 6092
all 6093
all 6094
v n26
= 2676 6096
imp 6097 89
imp 2674 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 2670 6103
imp 6104 89
imp 2666 6105
imp 6106 89
= 2690 5711
imp 6108 89
imp 2674 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 2670 6114
imp 6115 89
imp 2688 6116
imp 6117 89
= 2704 5567
imp 6119 89
imp 2674 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 2670 6125
imp 6126 89
imp 2702 6127
imp 6128 89
imp 6129 3289
imp 6118 6130
imp 6107 6131
imp 2664 6132
all 6133
all 6134
all 6135
all 6136
all 6137
all 6138
all 6139
all 6140
= 1469 0
imp 6142 1445
= 219 1390
imp 6144 89
all 6145
imp 6146 89
= 7 1648
imp 6148 89
all 6149
imp 6150 89
* 1390 750
+ 6152 1
= 6153 3246
imp 6154 89
imp 6151 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6147 6160
imp 6161 89
imp 6143 6162
imp 6163 89
imp 6142 4917
* 1390 902
+ 6166 1
= 6167 3130
imp 6168 89
imp 6151 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6147 6174
imp 6175 89
imp 6165 6176
imp 6177 89
imp 6142 1328
* 1390 127
+ 6180 1
= 6181 1639
imp 6182 89
imp 6151 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6147 6188
imp 6189 89
imp 6179 6190
imp 6191 89
imp 5323 2782
imp 5324 191
imp 6194 89
imp 6193 6195
imp 6196 89
imp 2763 6197
imp 3985 6198
imp 2733 6199
imp 6192 6200
imp 6178 6201
imp 6164 6202
imp 5000 6203
imp 6141 6204
imp 6095 6205
imp 6042 6206
all 6207
all 6208
all 6209
+ 5271 1
= 6211 5341
imp 6212 89
all 6213
imp 6214 89
+ 5346 3168
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
imp 6223 89
imp 5338 6224
imp 6225 89
imp 6226 89
imp 466 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
= 169 5880
imp 6236 89
all 6237
imp 6238 89
imp 6239 1410
all 6240
all 6241
s 5567
* 6243 5
s 6244
= 1589 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 359
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
imp 6258 89
imp 6242 6259
imp 6260 89
imp 6261 89
imp 466 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
= 280 5331
imp 6271 89
imp 278 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 274 6277
imp 6278 89
imp 270 6279
imp 6280 89
= 1 3176
imp 1765 6282
imp 6281 6283
imp 6270 6284
all 6285
all 6286
all 6287
v n27
= 2676 6289
imp 6290 89
imp 2674 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 2670 6296
imp 6297 89
imp 2666 6298
imp 6299 89
= 2690 5880
imp 6301 89
imp 2674 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 2670 6307
imp 6308 89
imp 2688 6309
imp 6310 89
= 2704 5711
imp 6312 89
imp 2674 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 2670 6318
imp 6319 89
imp 2702 6320
imp 6321 89
imp 6322 3289
imp 6311 6323
imp 6300 6324
imp 2664 6325
all 6326
all 6327
all 6328
all 6329
all 6330
all 6331
all 6332
all 6333
= 1390 0
imp 6335 2665
= 219 1648
imp 6337 89
all 6338
imp 6339 89
= 7 2764
imp 6341 89
all 6342
imp 6343 89
* 1648 757
+ 6345 1
= 6346 3168
imp 6347 89
imp 6344 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6340 6353
imp 6354 89
imp 6336 6355
imp 6356 89
imp 6335 1446
* 1648 359
+ 6359 1
= 6360 3176
imp 6361 89
imp 6344 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6340 6367
imp 6368 89
imp 6358 6369
imp 6370 89
imp 6335 1328
* 1648 127
+ 6373 1
= 6374 3130
imp 6375 89
imp 6344 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6340 6381
imp 6382 89
imp 6372 6383
imp 6384 89
= 17 750
imp 1689 6386
= 2722 757
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 2721 6392
imp 6393 89
imp 1695 6394
imp 6395 89
imp 6387 6396
imp 6397 89
= 1648 3176
imp 6399 2777
imp 6399 89
imp 6401 191
imp 6402 89
imp 6400 6403
imp 6404 89
imp 2763 6405
imp 2751 6406
imp 6398 6407
imp 6385 6408
imp 6371 6409
imp 6357 6410
imp 5036 6411
imp 6334 6412
imp 6288 6413
imp 6235 6414
all 6415
all 6416
all 6417
all 6418
+ 5339 1
= 6420 5837
imp 6421 89
all 6422
imp 6423 89
+ 5842 5184
= 17 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6424 6430
imp 6431 89
imp 6432 89
imp 5834 6433
imp 6434 89
imp 6435 89
imp 466 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
= 169 6096
imp 6445 89
all 6446
imp 6447 89
imp 6448 1410
all 6449
all 6450
s 5711
* 6452 5
s 6453
= 1589 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 359
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 89
imp 6451 6468
imp 6469 89
imp 6470 89
imp 466 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
= 280 5567
imp 6480 89
imp 278 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 274 6486
imp 6487 89
imp 270 6488
imp 6489 89
= 1 3246
imp 1765 6491
imp 6490 6492
imp 6479 6493
all 6494
all 6495
all 6496
v n28
= 2676 6498
imp 6499 89
imp 2674 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 2670 6505
imp 6506 89
imp 2666 6507
imp 6508 89
= 2690 6096
imp 6510 89
imp 2674 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 2670 6516
imp 6517 89
imp 2688 6518
imp 6519 89
= 2704 5880
imp 6521 89
imp 2674 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 2670 6527
imp 6528 89
imp 2702 6529
imp 6530 89
imp 6531 3289
imp 6520 6532
imp 6509 6533
imp 2664 6534
all 6535
all 6536
all 6537
all 6538
all 6539
all 6540
all 6541
all 6542
= 1648 0
imp 6544 1445
= 219 2764
imp 6546 89
all 6547
imp 6548 89
= 7 1639
imp 6550 89
all 6551
imp 6552 89
* 2764 750
+ 6554 1
= 6555 5184
imp 6556 89
imp 6553 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6549 6562
imp 6563 89
imp 6545 6564
imp 6565 89
imp 6544 1446
* 2764 359
+ 6568 1
= 6569 3246
imp 6570 89
imp 6553 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6549 6576
imp 6577 89
imp 6567 6578
imp 6579 89
imp 6544 1328
* 2764 127
+ 6582 1
= 6583 3176
imp 6584 89
imp 6553 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6549 6590
imp 6591 89
imp 6581 6592
imp 6593 89
= 2764 3246
imp 6595 2771
imp 6595 89
imp 6597 191
imp 6598 89
imp 6596 6599
imp 6600 89
imp 2763 6601
imp 2751 6602
imp 2733 6603
imp 6594 6604
imp 6580 6605
imp 6566 6606
imp 5128 6607
imp 6543 6608
imp 6497 6609
imp 6444 6610
all 6611
all 6612
all 6613
all 6614
all 6615
+ 5835 1
= 6617 6052
imp 6618 89
all 6619
imp 6620 89
+ 6057 3223
= 17 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
imp 6629 89
imp 6049 6630
imp 6631 89
imp 6632 89
imp 466 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
= 169 6289
imp 6642 89
all 6643
imp 6644 89
imp 6645 1410
all 6646
all 6647
s 5880
* 6649 5
s 6650
= 1589 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 359
= 17 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
imp 6664 89
imp 6648 6665
imp 6666 89
imp 6667 89
imp 466 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
= 280 5711
imp 6677 89
imp 278 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 274 6683
imp 6684 89
imp 270 6685
imp 6686 89
= 1 3168
imp 1765 6688
imp 6687 6689
imp 6676 6690
all 6691
all 6692
all 6693
v n29
= 2676 6695
imp 6696 89
imp 2674 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 2670 6702
imp 6703 89
imp 2666 6704
imp 6705 89
= 2690 6289
imp 6707 89
imp 2674 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 2670 6713
imp 6714 89
imp 2688 6715
imp 6716 89
= 2704 6096
imp 6718 89
imp 2674 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 2670 6724
imp 6725 89
imp 2702 6726
imp 6727 89
imp 6728 3289
imp 6717 6729
imp 6706 6730
imp 2664 6731
all 6732
all 6733
all 6734
all 6735
all 6736
all 6737
all 6738
all 6739
= 2640 5195
imp 6741 89
all 6742
imp 6743 89
+ 5200 935
= 17 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
imp 6752 89
imp 5191 6753
imp 6754 89
imp 6755 89
imp 466 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
= 1639 3168
imp 6765 6089
imp 6765 89
imp 6767 191
imp 6768 89
imp 6766 6769
imp 6770 89
imp 2763 6771
imp 2751 6772
imp 2733 6773
imp 3257 6774
imp 3245 6775
imp 3234 6776
imp 6764 6777
imp 6740 6778
imp 6694 6779
imp 6641 6780
all 6781
all 6782
all 6783
all 6784
all 6785
all 6786
+ 6050 1
= 6788 6245
imp 6789 89
all 6790
imp 6791 89
+ 6250 5331
= 17 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
imp 6800 89
imp 6242 6801
imp 6802 89
imp 6803 89
imp 466 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
= 169 6498
imp 6813 89
all 6814
imp 6815 89
imp 6816 1410
all 6817
all 6818
s 6096
* 6820 5
s 6821
= 1589 6822
imp 6823 89
all 6824
imp 6825 89
* 1 6822
+ 6827 359
= 17 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6826 6833
imp 6834 89
imp 6835 89
imp 6819 6836
imp 6837 89
imp 6838 89
imp 466 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
= 280 5880
imp 6848 89
imp 278 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 274 6854
imp 6855 89
imp 270 6856
imp 6857 89
= 1 5184
imp 1765 6859
imp 6858 6860
imp 6847 6861
all 6862
all 6863
all 6864
v n30
= 2676 6866
imp 6867 89
imp 2674 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 2670 6873
imp 6874 89
imp 2666 6875
imp 6876 89
= 2690 6498
imp 6878 89
imp 2674 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 2670 6884
imp 6885 89
imp 2688 6886
imp 6887 89
= 2704 6289
imp 6889 89
imp 2674 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 2670 6895
imp 6896 89
imp 2702 6897
imp 6898 89
imp 6899 3289
imp 6888 6900
imp 6877 6901
imp 2664 6902
all 6903
all 6904
all 6905
all 6906
all 6907
all 6908
all 6909
all 6910
= 757 5184
imp 6912 6282
imp 6912 89
imp 6914 191
imp 6915 89
imp 6913 6916
imp 6917 89
imp 2763 6918
imp 2751 6919
imp 2733 6920
imp 5472 6921
imp 5461 6922
imp 5450 6923
imp 2664 6924
imp 6911 6925
imp 6865 6926
imp 6812 6927
all 6928
all 6929
all 6930
all 6931
all 6932
all 6933
all 6934
+ 6243 1
= 6936 6454
imp 6937 89
all 6938
imp 6939 89
+ 6459 5567
= 17 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
imp 6948 89
imp 6451 6949
imp 6950 89
imp 6951 89
imp 466 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
= 169 6695
imp 6961 89
all 6962
imp 6963 89
imp 6964 1410
all 6965
all 6966
s 6289
* 6968 5
s 6969
= 1589 6970
imp 6971 89
all 6972
imp 6973 89
* 1 6970
+ 6975 359
= 17 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6974 6981
imp 6982 89
imp 6983 89
imp 6967 6984
imp 6985 89
imp 6986 89
imp 466 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
= 280 6096
imp 6996 89
imp 278 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 274 7002
imp 7003 89
imp 270 7004
imp 7005 89
imp 7006 3217
imp 6995 7007
all 7008
all 7009
all 7010
v n31
= 2676 7012
imp 7013 89
imp 2674 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 2670 7019
imp 7020 89
imp 2666 7021
imp 7022 89
= 2690 6695
imp 7024 89
imp 2674 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 2670 7030
imp 7031 89
imp 2688 7032
imp 7033 89
= 2704 6498
imp 7035 89
imp 2674 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 2670 7041
imp 7042 89
imp 2702 7043
imp 7044 89
imp 7045 3289
imp 7034 7046
imp 7023 7047
imp 2664 7048
all 7049
all 7050
all 7051
all 7052
all 7053
all 7054
all 7055
all 7056
= 757 3223
imp 7058 2594
imp 7058 89
imp 7060 191
imp 7061 89
imp 7059 7062
imp 7063 89
imp 2763 7064
imp 2751 7065
imp 2733 7066
imp 5600 7067
imp 5589 7068
imp 5578 7069
imp 2664 7070
imp 7057 7071
imp 7011 7072
imp 6960 7073
all 7074
all 7075
all 7076
all 7077
all 7078
all 7079
all 7080
all 7081
+ 6452 1
= 7083 6651
imp 7084 89
all 7085
imp 7086 89
+ 6656 5711
= 17 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7087 7093
imp 7094 89
imp 7095 89
imp 6648 7096
imp 7097 89
imp 7098 89
imp 466 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
= 169 6866
imp 7108 89
all 7109
imp 7110 89
imp 7111 1410
all 7112
all 7113
s 6498
* 7115 5
s 7116
= 1589 7117
imp 7118 89
all 7119
imp 7120 89
* 1 7117
+ 7122 359
= 17 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
imp 7130 89
imp 7114 7131
imp 7132 89
imp 7133 89
imp 466 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
= 280 6289
imp 7143 89
imp 278 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 274 7149
imp 7150 89
imp 270 7151
imp 7152 89
imp 7153 3217
imp 7142 7154
all 7155
all 7156
all 7157
v n32
= 2676 7159
imp 7160 89
imp 2674 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 2670 7166
imp 7167 89
imp 2666 7168
imp 7169 89
= 2690 6866
imp 7171 89
imp 2674 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 2670 7177
imp 7178 89
imp 2688 7179
imp 7180 89
imp 7181 3290
imp 7170 7182
imp 2664 7183
all 7184
all 7185
all 7186
all 7187
all 7188
all 7189
all 7190
all 7191
= 757 5331
imp 7193 2594
imp 7193 89
imp 7195 191
imp 7196 89
imp 7194 7197
imp 7198 89
imp 2763 7199
imp 2751 7200
imp 2733 7201
imp 2715 7202
imp 5733 7203
imp 5722 7204
imp 2664 7205
imp 7192 7206
imp 7158 7207
imp 7107 7208
all 7209
all 7210
all 7211
all 7212
all 7213
all 7214
all 7215
all 7216
all 7217
= 3139 6822
imp 7219 89
all 7220
imp 7221 89
+ 6827 1648
= 17 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7222 7228
imp 7229 89
imp 7230 89
imp 6819 7231
imp 7232 89
imp 7233 89
imp 466 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
= 169 7012
imp 7243 89
all 7244
imp 7245 89
imp 7246 1410
all 7247
all 7248
s 6695
* 7250 5
s 7251
= 1589 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 359
= 17 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
imp 7265 89
imp 7249 7266
imp 7267 89
imp 7268 89
imp 466 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
= 280 6498
imp 7278 89
imp 278 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 274 7284
imp 7285 89
imp 270 7286
imp 7287 89
imp 7288 3217
imp 7277 7289
all 7290
all 7291
all 7292
v n33
= 2676 7294
imp 7295 89
imp 2674 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 2670 7301
imp 7302 89
imp 2666 7303
imp 7304 89
imp 7305 3291
imp 2664 7306
all 7307
all 7308
all 7309
all 7310
all 7311
all 7312
all 7313
all 7314
= 757 5567
imp 7316 2594
imp 7316 89
imp 7318 191
imp 7319 89
imp 7317 7320
imp 7321 89
imp 2763 7322
imp 2751 7323
imp 2733 7324
imp 2715 7325
imp 2701 7326
imp 5891 7327
imp 2664 7328
imp 7315 7329
imp 7293 7330
imp 7242 7331
all 7332
all 7333
all 7334
all 7335
all 7336
all 7337
all 7338
all 7339
all 7340
all 7341
= 280 6695
imp 7343 89
imp 278 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 274 7349
imp 7350 89
imp 270 7351
imp 7352 89
imp 7353 3217
imp 3204 7354
all 7355
all 7356
all 7357
v n34
= 2676 7359
imp 7360 89
imp 2674 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 2670 7366
imp 7367 89
imp 2666 7368
imp 7369 89
imp 7370 3291
imp 2664 7371
all 7372
all 7373
all 7374
all 7375
all 7376
all 7377
all 7378
all 7379
imp 6107 3324
imp 2664 7381
imp 7380 7382
imp 7358 7383
imp 3167 7384
all 7385
all 7386
all 7387
all 7388
all 7389
all 7390
all 7391
all 7392
all 7393
all 7394
all 7395
spec 3341 1648 3529
spec 7396 1390 7397
spec 7342 1469 7398
spec 7218 1416 7399
spec 7082 935 7400
spec 6935 902 7401
spec 6787 757 7402
spec 6616 5 7403
spec 6419 112 7404
spec 6210 750 7405
spec 6017 1 7406
spec 5827 17 7407
spec 5669 359 7408
mp 5000 7409 3529
mp 5525 7410 3529
mp 5484 7411 3529
mp 4964 7412 3529
mp 5439 7413 3529
mp 4939 7414 3529
mp 5426 7415 3529
mp 1765 7416 3529
mp 4916 7417 3529
mp 5412 7418 3529
mp 5392 3529 3529
intro 7420
intro 7421
mp 5394 7419 7422
intro 7423
dne 7424
mp 4902 7425 3529
subst 4903 0 17 5389 7426
mp 4900 3529 7427
intro 7428
= 1416 1
= 1390 902
= 1648 935
imp 5098 1131
imp 5085 7433
imp 7432 7434
imp 5061 7435
imp 5036 7436
= 2764 1416
imp 5178 2464
imp 7438 7439
imp 5153 7440
imp 5128 7441
all 7442
= 1639 1469
imp 5257 2464
imp 7444 7445
imp 5244 7446
imp 5220 7447
all 7448
all 7449
= 3130 1390
imp 7451 2969
imp 5322 7452
imp 5298 7453
all 7454
all 7455
all 7456
= 3176 127
imp 7458 2969
imp 2967 7459
imp 5366 7460
all 7461
all 7462
all 7463
all 7464
spec 2977 1390 3529
spec 7465 902 7466
spec 7457 1469 7467
spec 7450 757 7468
spec 7443 112 7469
spec 7437 17 7470
mp 5000 7471 3529
mp 4964 7472 3529
refl 902
law 7474
subst 2589 902 1390 3529 7475
mp 7431 7473 7476
mp 4939 7477 3529
mp 4916 7478 3529
subst 311 17 51 7479 5388
subst 7430 51 17 7480 3529
mp 5391 3529 3529
intro 7482
intro 7483
mp 5394 7419 7484
intro 7485
dne 7486
mp 4901 7487 3529
subst 4903 935 17 7481 7488
mp 4900 3529 7489
intro 7490
mp 4902 7429 7491
intro 7492
dne 7493
mp 4900 3529 7494
intro 7495
gen 7496
mp 4897 4899 7497
intro 7498
dne 7499
mp 4895 3529 7500
intro 7501
gen 7502
mp 4878 4894 7503
intro 7504
dne 7505
intro 7506
= 4099 1469
imp 7508 89
imp 336 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 223 7514
imp 7515 89
imp 4098 7516
imp 7517 89
= 1477 1419
imp 7519 89
all 7520
imp 7521 89
+ 1424 750
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7522 7528
imp 7529 89
imp 7530 89
imp 1413 7531
imp 7532 89
imp 7533 89
imp 466 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
= 380 1419
imp 7543 89
all 7544
imp 7545 89
+ 1424 112
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
imp 7554 89
imp 1413 7555
imp 7556 89
imp 7557 89
imp 466 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 1766
imp 7542 7567
= 358 4326
imp 7569 89
all 7570
imp 7571 89
+ 4331 127
= 17 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
imp 7580 89
imp 4323 7581
imp 7582 89
imp 7583 89
imp 466 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
= 380 4326
imp 7593 89
all 7594
imp 7595 89
+ 4331 112
= 17 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7596 7602
imp 7603 89
imp 7604 89
imp 4323 7605
imp 7606 89
imp 7607 89
imp 466 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 104
imp 7592 7617
all 7618
imp 1162 1410
all 7620
all 7621
imp 7622 1233
imp 7623 89
imp 7624 89
imp 466 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7622 1197
imp 7634 89
imp 7635 89
imp 466 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 104
imp 7633 7645
all 7646
all 7647
spec 1249 450 3529
spec 7648 750 7649
spec 7619 17 7650
spec 7568 359 7651
mp 1827 7652 3529
mp 1803 7653 3529
subst 7518 17 359 7654 3529
mp 4863 7507 7655
intro 7656
intro 7657
intro 7658
intro 7659
intro 7660
intro 7661
gen 7662
gen 7663
gen 7664
gen 7665
gen 7666
gen 7667
gen 7668
mp 4827 4850 7669
subst 402 17 3361 4815 7670
intro 7671
spec 214 1 3529
spec 213 51 7673
mp 2128 7674 3529
imp 2531 89
imp 7676 223
imp 97 7677
spec 210 0 3529
spec 7678 1 7679
spec 97 1 3529
mp 97 7680 7681
subst 191 0 1 3529 4788
mp 191 3529 7683
intro 7684
mp 7676 7682 7685
mp 223 7675 7686
mp 1131 7672 7687
mp 3362 3529 7688
intro 7689
= 0 1209
subst 1748 1 0 3529 4808
* 0 112
= 1 7693
spec 49 17 3529
refl 3261
law 7696
subst 7694 3261 0 7695 7697
subst 7691 0 1 7692 7698
imp 1627 2474
imp 1616 7700
all 7701
all 7702
all 7703
all 7704
spec 2481 5 3529
imp 1328 191
= 396 1416
imp 7708 89
imp 394 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 610 7714
imp 7715 89
imp 7707 7716
imp 7717 89
imp 7718 89
all 7719
= 254 1469
imp 7721 89
imp 253 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 301 7727
imp 7728 89
imp 297 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
spec 309 902 3529
spec 7734 17 7735
imp 1446 191
= 7 750
imp 7738 89
all 7739
imp 7740 89
* 359 5
+ 7742 1
= 7743 935
imp 7744 89
imp 7741 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 2230 7750
imp 7751 89
imp 7737 7752
imp 7753 89
imp 7754 89
all 7755
= 254 1416
imp 7757 89
imp 253 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 301 7763
imp 7764 89
imp 297 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
spec 309 757 3529
spec 7770 112 7771
imp 1689 331
= 1754 112
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 1753 7778
imp 7779 89
imp 1695 7780
imp 7781 89
imp 7773 7782
imp 7783 89
imp 7784 89
all 7785
imp 269 311
= 337 127
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 336 7792
imp 7793 89
imp 301 7794
imp 7795 89
imp 7787 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
spec 352 5 3529
spec 7801 450 7802
= 127 902
imp 3313 7804
imp 3315 1446
imp 7806 89
imp 7805 7807
imp 1689 3119
= 1589 450
imp 7810 89
all 7811
imp 7812 89
+ 1700 359
= 7814 750
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 1695 7821
imp 7822 89
imp 7809 7823
imp 7824 89
= 2676 1416
imp 7826 89
imp 2674 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 2670 7832
imp 7833 89
imp 2666 7834
imp 7835 89
imp 2665 268
+ 2541 1
= 7838 1469
imp 7839 89
imp 2674 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 2670 7845
imp 7846 89
imp 7837 7847
imp 7848 89
imp 4917 1446
* 902 359
+ 7851 1
= 7852 2764
imp 7853 89
imp 4926 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 4922 7859
imp 7860 89
imp 7850 7861
imp 7862 89
imp 4901 2589
imp 4902 191
imp 7865 89
imp 7864 7866
imp 7867 89
imp 3973 7868
imp 3004 7869
imp 2992 7870
imp 5426 7871
imp 4939 7872
imp 7863 7873
imp 4964 7874
imp 5484 7875
imp 5525 7876
imp 5000 7877
imp 2979 1445
* 935 750
+ 7880 1
= 7881 1639
imp 7882 89
imp 5072 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 5068 7888
imp 7889 89
imp 7879 7890
imp 7891 89
= 112 359
imp 1689 7893
= 1701 750
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 1699 7899
imp 7900 89
imp 1695 7901
imp 7902 89
imp 7894 7903
imp 7904 89
imp 2751 5660
imp 7905 7906
imp 5640 7907
imp 5085 7908
imp 7892 7909
imp 5061 7910
imp 5612 7911
imp 5566 7912
imp 5036 7913
all 7914
imp 5156 2665
* 1416 757
+ 7917 1
= 7918 3130
imp 7919 89
imp 5165 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 5161 7925
imp 7926 89
imp 7916 7927
imp 7928 89
imp 6398 5818
imp 5798 7930
imp 5784 7931
imp 7929 7932
imp 5153 7933
imp 5756 7934
imp 5710 7935
imp 5128 7936
all 7937
all 7938
imp 5926 4917
* 1469 902
+ 7941 1
= 7942 3176
imp 7943 89
imp 5935 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 5931 7949
imp 7950 89
imp 7940 7951
imp 7952 89
imp 5926 1328
* 1469 127
+ 7955 1
= 7956 2764
imp 7957 89
imp 5935 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 5931 7963
imp 7964 89
imp 7954 7965
imp 7966 89
= 17 757
imp 1689 7968
= 2722 902
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 2721 7974
imp 7975 89
imp 1695 7976
imp 7977 89
imp 7969 7978
imp 7979 89
imp 2763 6005
imp 5988 7981
imp 7980 7982
imp 7967 7983
imp 5962 7984
imp 7953 7985
imp 3167 7986
imp 5925 7987
imp 5879 7988
imp 5220 7989
all 7990
all 7991
all 7992
imp 6142 2979
* 1390 935
+ 7995 1
= 7996 3246
imp 7997 89
imp 6151 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 6147 8003
imp 8004 89
imp 7994 8005
imp 8006 89
imp 6142 1446
* 1390 359
+ 8009 1
= 8010 3130
imp 8011 89
imp 6151 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 6147 8017
imp 8018 89
imp 8008 8019
imp 8020 89
= 17 902
imp 1689 8022
= 2722 935
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 2721 8028
imp 8029 89
imp 1695 8030
imp 8031 89
imp 8023 8032
imp 8033 89
imp 2751 6198
imp 8034 8035
imp 6192 8036
imp 8021 8037
imp 8007 8038
imp 5000 8039
imp 6141 8040
imp 6095 8041
imp 6042 8042
all 8043
all 8044
all 8045
all 8046
imp 6335 1445
* 1648 750
+ 8049 1
= 8050 3168
imp 8051 89
imp 6344 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 6340 8057
imp 8058 89
imp 8048 8059
imp 8060 89
imp 2733 6407
imp 6385 8062
imp 6371 8063
imp 8061 8064
imp 5036 8065
imp 6334 8066
imp 6288 8067
imp 6235 8068
all 8069
all 8070
all 8071
all 8072
all 8073
= 2640 3179
imp 8075 89
all 8076
imp 8077 89
+ 3184 935
= 17 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8078 8084
imp 8085 89
imp 8086 89
imp 3175 8087
imp 8088 89
imp 8089 89
imp 466 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
= 2676 5184
imp 8099 89
imp 2674 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 2670 8105
imp 8106 89
imp 2666 8107
imp 8108 89
= 2690 3246
imp 8110 89
imp 2674 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 2670 8116
imp 8117 89
imp 2688 8118
imp 8119 89
= 2704 3176
imp 8121 89
imp 2674 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 2670 8127
imp 8128 89
imp 2702 8129
imp 8130 89
imp 8131 6604
imp 8120 8132
imp 8109 8133
imp 8098 8134
imp 6543 8135
imp 6497 8136
imp 6444 8137
all 8138
all 8139
all 8140
all 8141
all 8142
all 8143
= 757 3168
imp 8145 6089
imp 8145 89
imp 8147 191
imp 8148 89
imp 8146 8149
imp 8150 89
imp 2763 8151
imp 2751 8152
imp 2733 8153
imp 3257 8154
imp 3245 8155
imp 3234 8156
imp 2664 8157
imp 6740 8158
imp 6694 8159
imp 6641 8160
all 8161
all 8162
all 8163
all 8164
all 8165
all 8166
all 8167
imp 6858 3217
imp 6847 8169
all 8170
all 8171
all 8172
imp 6912 2594
imp 8174 6916
imp 8175 89
imp 2763 8176
imp 2751 8177
imp 2733 8178
imp 5472 8179
imp 5461 8180
imp 5450 8181
imp 2664 8182
imp 6911 8183
imp 8173 8184
imp 6812 8185
all 8186
all 8187
all 8188
all 8189
all 8190
all 8191
all 8192
all 8193
imp 7034 3290
imp 7023 8195
imp 2664 8196
all 8197
all 8198
all 8199
all 8200
all 8201
all 8202
all 8203
all 8204
imp 2715 7067
imp 5589 8206
imp 5578 8207
imp 2664 8208
imp 8205 8209
imp 7011 8210
imp 6960 8211
all 8212
all 8213
all 8214
all 8215
all 8216
all 8217
all 8218
all 8219
all 8220
= 3139 6651
imp 8222 89
all 8223
imp 8224 89
+ 6656 1648
= 17 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 8233 89
imp 6648 8234
imp 8235 89
imp 8236 89
imp 466 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 7170 3291
imp 2664 8246
all 8247
all 8248
all 8249
all 8250
all 8251
all 8252
all 8253
all 8254
imp 2701 7203
imp 5722 8256
imp 2664 8257
imp 8255 8258
imp 7158 8259
imp 8245 8260
all 8261
all 8262
all 8263
all 8264
all 8265
all 8266
all 8267
all 8268
all 8269
all 8270
imp 3204 7289
all 8272
all 8273
all 8274
imp 5891 3324
imp 2664 8276
imp 7315 8277
imp 8275 8278
imp 3167 8279
all 8280
all 8281
all 8282
all 8283
all 8284
all 8285
all 8286
all 8287
all 8288
all 8289
all 8290
spec 3341 1390 3529
spec 8291 1469 8292
spec 8271 1416 8293
spec 8221 935 8294
spec 8194 902 8295
spec 8168 757 8296
spec 8144 750 8297
spec 8074 112 8298
spec 8047 17 8299
spec 7993 359 8300
spec 7939 5 8301
spec 7915 1 8302
spec 7878 127 8303
mp 3167 8304 3529
mp 3222 8305 3529
mp 3301 8306 3529
mp 2664 8307 3529
mp 3708 8308 3529
mp 7849 8309 3529
mp 7836 8310 3529
mp 3004 8311 3529
mp 7784 8312 3529
mp 7825 8313 3529
mp 7806 3529 3529
intro 8315
intro 8316
mp 7808 8314 8317
intro 8318
dne 8319
mp 3315 8320 3529
mp 1446 3529 8321
intro 8322
= 359 1
mp 7805 3529 3529
intro 8325
intro 8326
mp 7808 8314 8327
intro 8328
dne 8329
mp 3313 8330 3529
subst 8324 902 0 3529 8331
mp 1446 3529 8332
intro 8333
mp 3315 8323 8334
intro 8335
dne 8336
mp 1446 3529 8337
intro 8338
gen 8339
mp 7786 7803 8340
intro 8341
dne 8342
mp 1328 3529 8343
intro 8344
gen 8345
mp 7786 7803 8346
intro 8347
dne 8348
mp 268 3529 8349
intro 8350
gen 8351
mp 7756 7772 8352
intro 8353
dne 8354
mp 269 3529 8355
intro 8356
gen 8357
mp 7720 7736 8358
intro 8359
dne 8360
intro 8361
intro 8362
intro 8363
gen 8364
gen 8365
gen 8366
gen 8367
mp 7705 7706 8368
subst 402 0 3361 7699 8369
mp 3362 3529 8370
intro 8371
mp 192 7690 8372
intro 8373
dne 8374
intro 8375
intro 8376
intro 8377
intro 8378
gen 8379
gen 8380
gen 8381
gen 8382
gen 8383
mp 3371 4805 8384
intro 8385
= 2640 3142
imp 8387 89
all 8388
imp 8389 89
+ 3147 935
= 17 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
imp 8398 89
imp 3137 8399
imp 8400 89
imp 8401 89
imp 466 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
= 4940 4975
imp 8411 89
all 8412
imp 8413 89
+ 4980 1416
= 17 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8414 8420
imp 8421 89
imp 8422 89
imp 4971 8423
imp 8424 89
imp 8425 89
imp 466 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
= 5415 2764
imp 8435 89
imp 4926 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 4922 8441
imp 8442 89
imp 5413 8443
imp 8444 89
imp 3973 2589
imp 8445 8446
imp 8434 8447
= 5037 5011
imp 8449 89
all 8450
imp 8451 89
+ 5016 1469
= 17 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8452 8458
imp 8459 89
imp 8460 89
imp 5007 8461
imp 8462 89
imp 8463 89
imp 466 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 2979 269
* 935 17
+ 8474 1
= 8475 1639
imp 8476 89
imp 5072 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 5068 8482
imp 8483 89
imp 8473 8484
imp 8485 89
imp 1765 5654
imp 8486 8487
imp 8472 8488
all 8489
spec 3221 750 3529
spec 8490 359 8491
spec 8448 17 8492
imp 749 1410
all 8494
all 8495
* 231 5
s 8497
= 4940 8498
imp 8499 89
all 8500
imp 8501 89
* 1 8498
+ 8503 1416
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8502 8509
imp 8510 89
imp 8511 89
imp 8496 8512
imp 8513 89
imp 8514 89
imp 466 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
subst 8523 757 1469 3529 3529
mp 8410 8493 8524
mp 3312 8525 3529
mp 2733 8526 3529
imp 1328 1069
imp 2551 191
imp 1328 8529
imp 2557 1069
imp 2551 1131
imp 2557 8532
imp 8533 89
imp 8531 8534
imp 8535 89
imp 8536 89
imp 8530 8537
imp 8538 89
imp 8539 89
imp 8528 8540
imp 8541 89
imp 8542 311
imp 2551 8543
imp 2008 8544
imp 1446 297
imp 1446 2879
= 127 51
imp 8548 297
imp 8548 2882
imp 8550 89
imp 8549 8551
imp 8552 89
imp 8553 89
imp 8547 8554
imp 8555 89
imp 8556 89
imp 8546 8557
imp 8558 89
imp 8559 5086
imp 2776 8560
imp 2248 8561
all 8562
spec 2897 17 3529
spec 8563 5 8564
spec 8545 1 8565
= 358 6
imp 8567 89
all 8568
imp 8569 89
imp 8570 848
spec 217 17 3529
spec 8571 51 8572
mp 2730 3529 3529
intro 8574
intro 8575
mp 2732 3529 8576
intro 8577
dne 8578
mp 1695 8579 4148
mp 2721 3529 3529
intro 8581
intro 8582
mp 2728 8580 8583
intro 8584
dne 8585
mp 2721 8573 8586
mp 1953 8566 8587
= 1469 757
imp 4917 1445
* 902 750
+ 8591 1
= 8592 1390
imp 8593 89
imp 4926 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 4922 8599
imp 8600 89
imp 8590 8601
imp 8602 89
imp 1689 3024
= 1754 750
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 1753 8609
imp 8610 89
imp 1695 8611
imp 8612 89
imp 8604 8613
imp 8614 89
imp 8615 1131
imp 8603 8616
imp 7431 8617
imp 4964 8618
imp 5000 8619
= 8475 1648
imp 8621 89
imp 5072 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 5068 8627
imp 8628 89
imp 8473 8629
imp 8630 89
imp 8631 2464
imp 7432 8632
imp 5061 8633
imp 5036 8634
all 8635
= 280 2764
imp 8637 89
imp 278 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 274 8643
imp 8644 89
imp 270 8645
imp 8646 89
imp 8647 2464
imp 7438 8648
imp 4463 8649
imp 5128 8650
all 8651
all 8652
= 1477 5195
imp 8654 89
all 8655
imp 8656 89
+ 5200 750
= 17 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8657 8663
imp 8664 89
imp 8665 89
imp 5191 8666
imp 8667 89
imp 8668 89
imp 466 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 7444 2969
imp 5244 8678
imp 8677 8679
all 8680
all 8681
all 8682
= 3130 127
imp 8684 2969
imp 2967 8685
imp 5298 8686
all 8687
all 8688
all 8689
all 8690
spec 2977 1469 3529
spec 8691 757 8692
spec 8683 1416 8693
spec 8653 750 8694
spec 8636 127 8695
spec 8620 5 8696
mp 3167 8697 3529
mp 2664 8698 3529
refl 757
law 8700
subst 2594 757 1469 3529 8701
mp 8589 8699 8702
mp 2701 8703 3529
mp 2751 8704 3529
mp 2776 8588 8705
imp 2665 3262
imp 1445 7694
imp 2665 89
imp 2544 8528
imp 8709 8710
imp 2544 8530
imp 8709 8712
imp 2544 8531
imp 8709 8714
imp 2544 8533
imp 8709 8716
imp 8717 89
imp 8715 8718
imp 8719 89
imp 8720 89
imp 8713 8721
imp 8722 89
imp 8723 89
imp 8711 8724
imp 8725 89
imp 8726 89
imp 8708 8727
imp 8728 89
imp 8729 89
imp 8707 8730
imp 8731 89
imp 8732 8542
imp 2733 8733
imp 3961 8734
imp 1900 8735
= 127 757
imp 1689 8737
= 7814 902
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 7813 8743
imp 8744 89
imp 1695 8745
imp 8746 89
imp 8738 8747
imp 8748 89
imp 4917 3259
* 0 127
= 1 8751
imp 2665 8752
imp 4917 89
imp 8709 8546
imp 8754 8755
imp 8709 8547
imp 8754 8757
imp 8709 8549
imp 8754 8759
imp 8709 8550
imp 8754 8761
imp 8762 89
imp 8760 8763
imp 8764 89
imp 8765 89
imp 8758 8766
imp 8767 89
imp 8768 89
imp 8756 8769
imp 8770 89
imp 8771 89
imp 8753 8772
imp 8773 89
imp 8774 89
imp 8750 8775
imp 8776 89
imp 8777 8559
imp 5988 8778
imp 8749 8779
imp 1900 8780
all 8781
imp 2979 3259
imp 4917 3262
imp 2979 89
imp 8754 2878
imp 8785 8786
imp 8754 2880
imp 8785 8788
imp 8754 2881
imp 8785 8790
imp 8754 2883
imp 8785 8792
imp 8793 89
imp 8791 8794
imp 8795 89
imp 8796 89
imp 8789 8797
imp 8798 89
imp 8799 89
imp 8787 8800
imp 8801 89
imp 8802 89
imp 8784 8803
imp 8804 89
imp 8805 89
imp 8783 8806
imp 8807 89
imp 8808 2892
imp 3985 8809
imp 8034 8810
imp 1900 8811
all 8812
all 8813
= 17 935
imp 1689 8815
= 2722 1416
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 2721 8821
imp 8822 89
imp 1695 8823
imp 8824 89
imp 8816 8825
imp 8826 89
imp 5156 3259
imp 1328 3262
imp 5156 89
imp 3011 2878
imp 8830 8831
imp 3011 2880
imp 8830 8833
imp 3011 2881
imp 8830 8835
imp 3011 2883
imp 8830 8837
imp 8838 89
imp 8836 8839
imp 8840 89
imp 8841 89
imp 8834 8842
imp 8843 89
imp 8844 89
imp 8832 8845
imp 8846 89
imp 8847 89
imp 8829 8848
imp 8849 89
imp 8850 89
imp 8828 8851
imp 8852 89
imp 8853 2892
imp 3004 8854
imp 8827 8855
imp 1900 8856
all 8857
all 8858
all 8859
imp 1446 3259
imp 2545 8831
imp 2545 8833
imp 2545 8835
imp 2545 8837
imp 8865 89
imp 8864 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
imp 8871 89
imp 8862 8872
imp 8873 89
imp 8874 89
imp 8829 8875
imp 8876 89
imp 8877 89
imp 8861 8878
imp 8879 89
imp 8880 2892
imp 3004 8881
imp 2992 8882
imp 1900 8883
all 8884
all 8885
all 8886
all 8887
imp 8864 3029
imp 8889 89
imp 8890 89
imp 8863 8891
imp 8892 89
imp 8893 89
imp 8862 8894
imp 8895 89
imp 8896 89
imp 8829 8897
imp 8898 89
imp 8899 89
imp 8861 8900
imp 8901 89
imp 2881 3044
imp 8903 89
imp 8904 89
imp 2880 8905
imp 8906 89
imp 8907 89
imp 2878 8908
imp 8909 89
imp 8902 8910
imp 3004 8911
imp 2992 8912
imp 1900 8913
all 8914
all 8915
all 8916
all 8917
all 8918
imp 8863 3032
imp 8920 89
imp 8921 89
imp 8862 8922
imp 8923 89
imp 8924 89
imp 3010 8925
imp 8926 89
imp 8927 89
imp 8861 8928
imp 8929 89
imp 2880 3047
imp 8931 89
imp 8932 89
imp 2878 8933
imp 8934 89
imp 8930 8935
imp 3004 8936
imp 2992 8937
imp 1900 8938
all 8939
all 8940
all 8941
all 8942
all 8943
all 8944
imp 8862 3035
imp 8946 89
imp 8947 89
imp 3010 8948
imp 8949 89
imp 8950 89
imp 3007 8951
imp 8952 89
imp 2878 3050
imp 8954 89
imp 8953 8955
imp 3004 8956
imp 2992 8957
imp 1900 8958
all 8959
all 8960
all 8961
all 8962
all 8963
all 8964
all 8965
spec 3064 0 3529
spec 8966 0 8967
spec 8945 0 8968
spec 8919 51 8969
spec 8888 359 8970
spec 8860 127 8971
spec 8814 17 8972
spec 8782 5 8973
spec 8736 1 8974
mp 1900 8975 4788
mp 2733 8976 3529
mp 2751 8977 3529
= 7852 1469
imp 8979 89
imp 4926 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 4922 8985
imp 8986 89
imp 7850 8987
imp 8988 89
imp 5098 8732
imp 2733 8990
imp 3961 8991
imp 8989 8992
imp 8603 8993
imp 8445 8994
imp 4964 8995
= 5629 1639
imp 8997 89
imp 5072 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 5068 9003
imp 9004 89
imp 5627 9005
imp 9006 89
imp 2979 2665
* 935 757
+ 9009 1
= 9010 1648
imp 9011 89
imp 5072 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 5068 9017
imp 9018 89
imp 9008 9019
imp 9020 89
= 7881 1390
imp 9022 89
imp 5072 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 5068 9028
imp 9029 89
imp 7879 9030
imp 9031 89
imp 8615 8777
imp 5988 9033
imp 8749 9034
imp 9032 9035
imp 9021 9036
imp 9007 9037
imp 5061 9038
all 9039
= 5787 3130
imp 9041 89
imp 5165 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 5161 9047
imp 9048 89
imp 5785 9049
imp 9050 89
imp 5156 4917
* 1416 902
+ 9053 1
= 9054 2764
imp 9055 89
imp 5165 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 5161 9061
imp 9062 89
imp 9052 9063
imp 9064 89
= 7918 1648
imp 9066 89
imp 5165 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 5161 9072
imp 9073 89
imp 7916 9074
imp 9075 89
imp 3973 8808
imp 3985 9077
imp 8034 9078
imp 9076 9079
imp 9065 9080
imp 9051 9081
imp 5153 9082
all 9083
all 9084
= 5965 3176
imp 9086 89
imp 5935 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 5931 9092
imp 9093 89
imp 5963 9094
imp 9095 89
imp 5926 2979
* 1469 935
+ 9098 1
= 9099 1639
imp 9100 89
imp 5935 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 5931 9106
imp 9107 89
imp 9097 9108
imp 9109 89
imp 2979 3262
imp 8785 2878
imp 8830 9112
imp 8785 2880
imp 8830 9114
imp 8785 2881
imp 8830 9116
imp 8785 2883
imp 8830 9118
imp 9119 89
imp 9117 9120
imp 9121 89
imp 9122 89
imp 9115 9123
imp 9124 89
imp 9125 89
imp 9113 9126
imp 9127 89
imp 9128 89
imp 9111 9129
imp 9130 89
imp 9131 89
imp 8828 9132
imp 9133 89
imp 2763 9134
imp 4011 9135
imp 8827 9136
imp 7967 9137
imp 9110 9138
imp 9096 9139
imp 3167 9140
all 9141
all 9142
all 9143
imp 6142 5926
* 1390 1469
+ 9146 1
= 9147 3246
imp 9148 89
imp 6151 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 6147 9154
imp 9155 89
imp 9145 9156
imp 9157 89
= 17 1416
imp 1689 9159
= 2722 1469
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 2721 9165
imp 9166 89
imp 1695 9167
imp 9168 89
imp 9160 9169
imp 9170 89
imp 5926 3259
imp 5926 89
imp 9173 3264
imp 9173 3266
imp 9173 3268
imp 9173 3270
imp 9177 89
imp 9176 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 9183 89
imp 9174 9184
imp 9185 89
imp 9186 89
imp 3263 9187
imp 9188 89
imp 9189 89
imp 9172 9190
imp 9191 89
imp 2763 9192
imp 2751 9193
imp 9171 9194
imp 6192 9195
imp 8021 9196
imp 9158 9197
imp 5000 9198
all 9199
all 9200
all 9201
all 9202
imp 6385 3289
imp 6371 9204
imp 8061 9205
imp 5036 9206
all 9207
all 9208
all 9209
all 9210
all 9211
imp 8131 3289
imp 8120 9213
imp 8109 9214
imp 8098 9215
all 9216
all 9217
all 9218
all 9219
all 9220
all 9221
spec 3300 757 3529
spec 9222 750 9223
spec 9212 359 9224
spec 9203 127 9225
spec 9144 112 9226
spec 9085 17 9227
spec 9040 5 9228
spec 8996 1 9229
mp 2664 9230 3529
mp 3312 9231 3529
mp 2701 9232 3529
mp 2715 9233 3529
mp 2733 9234 3529
mp 2751 9235 3529
mp 2763 9236 3529
mp 3286 8978 9237
mp 2892 8706 9238
subst 104 17 902 8527 9239
intro 9240
mp 3314 3529 9241
imp 8542 191
imp 268 9243
imp 2008 9244
imp 8559 191
imp 269 9246
imp 2248 9247
all 9248
spec 3070 17 3529
spec 9249 5 9250
spec 9245 1 9251
mp 1953 9252 8587
imp 8615 191
imp 8603 9254
imp 4902 9255
imp 4964 9256
imp 5000 9257
imp 8631 2474
imp 5063 9259
imp 5061 9260
imp 5036 9261
all 9262
imp 8647 2474
imp 5155 9264
imp 4463 9265
imp 5128 9266
all 9267
all 9268
imp 5246 3096
imp 5244 9270
imp 8677 9271
all 9272
all 9273
all 9274
= 127 3130
imp 9276 89
imp 9277 3096
imp 2967 9278
imp 5298 9279
all 9280
all 9281
all 9282
all 9283
spec 3128 1469 3529
spec 9284 757 9285
spec 9275 1416 9286
spec 9269 750 9287
spec 9263 127 9288
spec 9258 5 9289
mp 3167 9290 3529
mp 2664 9291 3529
mp 3315 9292 3529
mp 2701 9293 3529
mp 2751 9294 3529
mp 269 9253 9295
mp 2892 9296 9238
intro 9297
mp 3316 9242 9298
intro 9299
intro 9300
intro 9301
intro 9302
intro 9303
intro 9304
intro 9305
intro 9306
intro 9307
intro 9308
intro 9309
gen 9310
gen 9311
gen 9312
gen 9313
gen 9314
gen 9315
gen 9316
gen 9317
gen 9318
gen 9319
gen 9320
gen 9321
gen 9322
mp 3342 8386 9323
intro 9324
imp 3109 89
= 4292 1480
imp 9327 89
all 9328
imp 9329 89
+ 1485 757
= 17 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9330 9336
imp 9337 89
imp 9338 89
imp 1476 9339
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
= 4292 750
imp 9351 89
all 9352
imp 9353 89
imp 7784 191
imp 1518 9355
imp 9354 9356
imp 2932 9357
imp 9350 9358
= 1415 757
imp 9360 89
all 9361
imp 9362 89
imp 1446 269
* 359 17
+ 9365 1
= 9366 750
imp 9367 89
imp 7741 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 2230 9373
imp 9374 89
imp 9364 9375
imp 9376 89
imp 9377 2474
imp 9363 9378
imp 9350 9379
imp 1444 9380
all 9381
= 2640 4326
imp 9383 89
all 9384
imp 9385 89
+ 4331 935
= 17 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 9394 89
imp 4323 9395
imp 9396 89
imp 9397 89
imp 466 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
= 2640 902
imp 9407 89
all 9408
imp 9409 89
imp 3612 2474
imp 9410 9411
imp 3419 9412
imp 9406 9413
all 9414
all 9415
= 1477 4382
imp 9417 89
all 9418
imp 9419 89
+ 4387 750
= 17 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 9428 89
imp 4379 9429
imp 9430 89
imp 9431 89
imp 466 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
= 4940 935
imp 9441 89
all 9442
imp 9443 89
imp 9444 3096
imp 4351 9445
imp 9440 9446
all 9447
all 9448
all 9449
= 1477 4438
imp 9451 89
all 9452
imp 9453 89
+ 4443 750
= 17 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9454 9460
imp 9461 89
imp 9462 89
imp 4436 9463
imp 9464 89
imp 9465 89
imp 466 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
= 5037 359
imp 9475 89
all 9476
imp 9477 89
imp 9478 3096
imp 2967 9479
imp 9474 9480
all 9481
all 9482
all 9483
all 9484
spec 3104 359 3529
spec 9485 127 9486
spec 9450 112 9487
spec 9416 17 9488
spec 9382 5 9489
spec 9359 1 9490
mp 2932 9491 3529
mp 2967 9492 3529
imp 2968 89
+ 750 1
= 9495 359
imp 9496 89
all 9497
imp 9498 89
+ 757 1
= 9500 5
imp 9501 89
all 9502
imp 9503 89
imp 4903 89
= 4292 5
imp 9506 89
all 9507
imp 9508 89
imp 9505 9509
imp 9504 9510
spec 210 359 3529
spec 9511 127 9512
= 1477 5
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
= 8 750
imp 9519 89
all 9520
imp 9521 89
imp 9518 9522
spec 1999 127 3529
spec 9523 359 9524
mp 9326 9525 3529
mp 9499 9513 9526
refl 359
law 9528
subst 2604 359 127 3529 9529
mp 3119 3529 9530
intro 9531
mp 9494 9527 9532
mp 3095 9493 9533
mp 291 9534 3529
mp 1765 9535 3529
mp 191 3529 9536
intro 9537
= 1477 757
imp 9539 89
all 9540
imp 9541 89
imp 9542 9356
imp 2932 9543
imp 9350 9544
= 4292 902
imp 9546 89
all 9547
imp 9548 89
imp 9549 9378
imp 9350 9550
imp 1444 9551
all 9552
= 1415 935
imp 9554 89
all 9555
imp 9556 89
imp 9557 9411
imp 3419 9558
imp 9406 9559
all 9560
all 9561
= 2640 1416
imp 9563 89
all 9564
imp 9565 89
imp 9566 3096
imp 4351 9567
imp 9440 9568
all 9569
all 9570
all 9571
= 1589 1469
imp 9573 89
all 9574
imp 9575 89
imp 9576 3096
imp 2967 9577
imp 9474 9578
all 9579
all 9580
all 9581
all 9582
spec 3117 359 3529
spec 9583 127 9584
spec 9572 112 9585
spec 9562 17 9586
spec 9553 5 9587
spec 9545 1 9588
mp 2932 9589 3529
mp 2967 9590 3529
mp 3109 9591 3529
mp 291 9592 3529
mp 1765 9593 3529
mp 191 3529 9594
intro 9595
mp 9326 9538 9596
intro 9597
dne 9598
intro 9599
intro 9600
intro 9601
intro 9602
intro 9603
gen 9604
gen 9605
gen 9606
gen 9607
gen 9608
gen 9609
mp 3129 9325 9610
intro 9611
imp 2431 89
all 9613
imp 9614 89
spec 1047 450 3529
spec 9615 1 9616
= 0 112
imp 1689 9618
+ 1700 0
= 9620 127
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 1695 9625
imp 9626 89
imp 1695 9627
imp 9628 89
imp 9619 9629
imp 9630 89
imp 5098 1766
imp 1712 9632
imp 8615 104
imp 5811 9634
all 9635
imp 268 2563
= 1051 757
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 952 9642
imp 9643 89
imp 274 9644
imp 9645 89
imp 9637 9646
imp 9647 89
imp 268 2604
= 314 757
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 253 9654
imp 9655 89
imp 274 9656
imp 9657 89
imp 9649 9658
imp 9659 89
imp 9660 104
imp 9648 9661
all 9662
all 9663
spec 1067 112 3529
spec 9664 450 9665
spec 9636 17 9666
spec 9633 0 9667
mp 4916 9668 3529
imp 1689 2531
= 9620 5
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 1695 9675
imp 9676 89
imp 1695 9677
imp 9678 89
imp 9670 9679
imp 9680 89
= 1868 1
* 1 450
= 9683 0
imp 1446 9684
* 359 1395
+ 9686 1
= 9687 750
imp 9688 89
imp 7741 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 2230 9694
imp 9695 89
imp 9685 9696
imp 9697 89
imp 1446 1328
+ 1358 1
= 9700 750
imp 9701 89
imp 7741 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 2230 9707
imp 9708 89
imp 9699 9709
imp 9710 89
= 1457 757
imp 9712 89
imp 1455 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 1451 9718
imp 9719 89
imp 1447 9720
imp 9721 89
imp 1445 191
* 750 5
+ 9724 1
= 9725 757
imp 9726 89
imp 1455 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 1451 9732
imp 9733 89
imp 9723 9734
imp 9735 89
= 127 1
imp 9736 9737
imp 9722 9738
imp 2665 269
+ 2586 1
= 9741 902
imp 9742 89
imp 2674 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 2670 9748
imp 9749 89
imp 9740 9750
imp 9751 89
= 4865 902
imp 9753 89
imp 2674 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 2670 9759
imp 9760 89
imp 4864 9761
imp 9762 89
imp 9763 104
imp 9752 9764
all 9765
= 1070 935
imp 9767 89
imp 278 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 274 9773
imp 9774 89
imp 1069 9775
imp 9776 89
imp 9777 104
imp 3430 9778
all 9779
all 9780
spec 1086 359 3529
spec 9781 127 9782
spec 9766 112 9783
spec 9739 9683 9784
mp 9711 9785 3529
* 127 9683
+ 9787 0
= 9788 359
imp 9789 89
imp 2230 9790
imp 9791 89
= 1395 0
imp 1445 9793
* 17 450
* 750 9795
+ 9796 1
= 9797 757
imp 9798 89
imp 1455 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 1451 9804
imp 9805 89
imp 9794 9806
imp 9807 89
imp 9691 9808
imp 9729 9752
all 9810
= 254 902
imp 9812 89
imp 253 9813
imp 9814 89
imp 9815 3430
all 9816
all 9817
spec 295 359 3529
spec 9818 127 9819
spec 9811 9683 9820
spec 9809 0 9821
imp 7566 223
imp 2431 223
all 9824
spec 1388 450 3529
mp 1695 9826 4148
spec 9825 750 9827
spec 9823 127 9828
mp 9350 9829 3529
mp 2230 3529 9830
+ 9686 0
= 9832 1
* 112 450
* 757 9834
s 9835
+ 9836 1
= 9837 1419
imp 9838 89
all 9839
imp 9840 89
+ 1424 9835
= 17 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9841 9847
imp 9848 89
imp 9849 89
imp 1413 9850
imp 9851 89
imp 9852 89
imp 466 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
* 127 450
* 902 9862
s 9863
+ 9864 1
= 9865 4326
imp 9866 89
all 9867
imp 9868 89
+ 4331 9863
= 17 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9869 9875
imp 9876 89
imp 9877 89
imp 4323 9878
imp 9879 89
imp 9880 89
imp 466 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
= 9686 1
imp 7616 9890
imp 9889 9891
= 358 4382
imp 9893 89
all 9894
imp 9895 89
+ 4387 127
= 17 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9896 9902
imp 9903 89
imp 9904 89
imp 4379 9905
imp 9906 89
imp 9907 89
imp 466 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
= 380 4382
imp 9917 89
all 9918
imp 9919 89
+ 4387 112
= 17 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9920 9926
imp 9927 89
imp 9928 89
imp 4379 9929
imp 9930 89
imp 9931 89
imp 466 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 104
imp 9916 9941
all 9942
spec 7648 757 7649
spec 9943 9787 9944
spec 9892 359 9945
= 9865 8498
imp 9947 89
all 9948
imp 9949 89
+ 8503 9863
= 17 9951
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9950 9956
imp 9957 89
imp 9958 89
imp 8496 9959
imp 9960 89
imp 9961 89
imp 466 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
+ 750 6
+ 757 168
= 9972 1
+ 1001 5
+ 5 750
+ 51 9975
+ 2940 17
= 1 9977
= 9977 1
+ 51 750
+ 9980 5
+ 51 757
+ 9982 17
= 9983 1
+ 750 5
+ 51 9985
+ 757 17
+ 51 9987
= 9988 219
+ 1 757
= 9500 9990
spec 15 750 3529
spec 9991 5 9992
refl 9986
law 9994
subst 9989 9985 9975 9993 9995
+ 9982 1
+ 51 9500
= 9997 9998
+ 51 5
+ 10000 1
+ 51 8
= 10001 10002
all 10003
spec 23 51 3529
spec 10004 750 10005
spec 9999 5 10006
subst 9984 9986 9976 9996 10007
= 9977 42
= 2940 1
+ 750 51
spec 9991 51 9992
+ 757 51
= 1 10013
= 10013 1
+ 750 0
s 10016
+ 757 0
s 10018
= 10019 193
add0 750
law 10021
refl 10017
law 10023
subst 10020 10016 750 10022 10024
addS 750 0
law 10026
subst 10015 10017 1001 10025 10027
refl 10011
law 10029
subst 10014 10011 1001 10028 10030
subst 10010 10011 9980 10012 10031
refl 9974
law 10033
subst 10009 1001 9980 10032 10034
subst 9979 9981 9976 10008 10035
subst 9978 9974 9976 10036 10034
+ 750 10000
+ 51 17
+ 757 10039
= 10040 1
+ 757 219
= 10042 9998
+ 902 8
+ 902 1
+ 5 10045
= 10044 10046
all 10047
spec 34 750 3529
spec 10048 51 10049
spec 10043 5 10050
subst 10041 9986 9976 9996 10051
= 9972 9500
= 168 1
+ 5 51
= 25 42
spec 15 5 3529
spec 10056 51 10057
+ 17 51
= 1 10059
= 10059 1
s 4273
+ 17 0
s 10063
= 10064 193
refl 10062
law 10066
subst 10065 4273 5 4275 10067
addS 5 0
law 10069
subst 10061 10062 6 10068 10070
refl 10055
law 10072
subst 10060 10055 6 10071 10073
subst 10054 10055 10000 10058 10074
refl 9971
law 10076
subst 10053 6 10000 10075 10077
subst 9973 10038 9976 10052 10078
subst 9973 9976 9974 10037 10079
subst 9973 9974 757 3529 10080
imp 1005 1410
all 10082
all 10083
s 9834
+ 10085 1
= 10086 1014
imp 10087 89
all 10088
imp 10089 89
+ 1019 9834
= 17 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 10090 10096
imp 10097 89
imp 10098 89
imp 10084 10099
imp 10100 89
imp 10101 89
imp 466 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
= 169 2940
imp 10111 89
all 10112
imp 10113 89
imp 10114 1410
all 10115
all 10116
s 360
* 10118 5
s 10119
= 380 10120
imp 10121 89
all 10122
imp 10123 89
* 1 10120
+ 10125 112
= 17 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10124 10131
imp 10132 89
imp 10133 89
imp 10117 10134
imp 10135 89
imp 10136 89
imp 466 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
+ 1390 2940
= 169 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 1410
all 10151
all 10152
s 2583
+ 10154 1
+ 1416 360
s 10156
* 10157 5
s 10158
= 10155 10159
imp 10160 89
all 10161
imp 10162 89
* 1 10159
+ 10164 2583
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10163 10170
imp 10171 89
imp 10172 89
imp 10153 10173
imp 10174 89
imp 10175 89
imp 466 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10145 10184
+ 1648 750
= 169 10186
imp 10187 89
all 10188
imp 10189 89
imp 10190 1410
all 10191
all 10192
s 5614
+ 10194 1
+ 1469 127
s 10196
* 10197 5
s 10198
= 10195 10199
imp 10200 89
all 10201
imp 10202 89
* 1 10199
+ 10204 5614
= 17 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 10203 10210
imp 10211 89
imp 10212 89
imp 10193 10213
imp 10214 89
imp 10215 89
imp 466 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 2431 10224
all 10225
+ 2764 750
= 169 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 1410
all 10232
all 10233
+ 1390 127
s 10235
* 10236 5
s 10237
= 1291 10238
imp 10239 89
all 10240
imp 10241 89
* 1 10238
+ 10243 1289
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10242 10249
imp 10250 89
imp 10251 89
imp 10234 10252
imp 10253 89
imp 10254 89
imp 466 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 2431 10263
all 10264
all 10265
imp 7566 10266
imp 1285 1410
all 10268
all 10269
imp 10270 1309
imp 10271 89
imp 10272 89
imp 466 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 2431 10281
all 10282
all 10283
imp 2431 10284
all 10285
spec 1326 450 3529
spec 10286 750 10287
spec 10267 127 10288
mp 9350 10289 3529
spec 10226 6 10290
spec 10185 9683 10291
= 10086 10120
imp 10293 89
all 10294
imp 10295 89
+ 10125 9834
= 17 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10296 10302
imp 10303 89
imp 10304 89
imp 10117 10305
imp 10306 89
imp 10307 89
imp 466 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 7644 10316
imp 2431 10110
all 10318
spec 1042 450 3529
spec 10319 5 10320
spec 10317 1 10321
mp 2431 10322 3529
mp 10110 10292 10323
subst 9970 9971 757 10081 10324
mp 9861 9946 10325
mp 1444 10326 3529
+ 4367 4367
= 1 9686
+ 1 1
* 127 10330
+ 5 5
* 359 10332
= 10333 1
* 127 1
+ 10335 10335
+ 7742 7742
= 10337 1
+ 4367 10335
+ 486 7742
+ 486 1
= 10340 10341
* 359 1
= 10343 4423
spec 66 127 3529
spec 10344 1 10345
refl 10339
law 10347
subst 10342 10335 4367 10346 10348
+ 1 7742
= 10337 10350
refl 10336
law 10352
subst 10351 10335 4367 10346 10353
subst 10338 10339 10328 10349 10354
* 359 8
+ 7742 10343
= 10356 10357
* 750 8
* 750 1
+ 9724 10360
= 10359 10361
all 10362
spec 74 127 3529
spec 10363 1 10364
spec 10358 1 10365
subst 10334 10336 10328 10355 10366
= 9686 10343
= 1395 1
+ 51 51
* 1 10370
* 5 10370
= 10372 1
+ 52 52
* 5 51
+ 10375 10375
= 10376 1
+ 1 52
+ 5 10375
= 10379 8
refl 10378
law 10381
subst 10380 52 1 3530 10382
+ 1 10375
= 10376 10384
refl 10374
law 10386
subst 10385 52 1 3530 10387
subst 10377 10378 10330 10383 10388
* 5 219
+ 10375 59
= 10390 10391
spec 74 1 3529
spec 73 51 10393
spec 10392 51 10394
subst 10373 10374 10330 10389 10395
= 1395 59
= 1 10370
= 10370 1
+ 51 0
s 10400
= 10401 193
add0 51
law 10403
refl 10401
law 10405
subst 10402 10400 51 10404 10406
addS 51 0
law 10408
subst 10399 10401 450 10407 10409
refl 10370
law 10411
subst 10398 10370 450 10410 10412
refl 9683
law 10414
subst 10397 450 10370 10413 10415
subst 10369 10371 10330 10396 10416
refl 9787
law 10418
subst 10368 9683 10330 10417 10419
subst 9890 10331 10328 10367 10420
subst 10329 9787 10328 10421 10419
+ 10328 0
add0 10328
law 10424
= 9832 4276
refl 9788
law 10427
subst 10426 9787 10328 10421 10428
subst 9833 10423 10328 10425 10429
subst 9833 10328 9787 10422 10430
subst 9833 9787 359 10327 10431
mp 9789 9831 10432
intro 10433
mp 9792 9822 10434
mp 9698 9786 10435
refl 112
law 10437
subst 5086 112 9683 10436 10438
= 1 1395
subst 10440 9683 10330 10417 10415
* 10370 1
* 10370 5
= 10443 1
+ 55 55
+ 452 452
= 10446 1
+ 1 55
+ 5 452
= 10449 8
spec 56 1 3529
refl 10448
law 10452
subst 10450 55 1 10451 10453
+ 1 452
= 10446 10455
refl 10445
law 10457
subst 10456 55 1 10451 10458
subst 10447 10448 10330 10454 10459
= 10442 10445
* 10000 1
+ 55 59
= 10462 10463
all 10464
spec 80 51 3529
spec 10465 51 10466
spec 10461 1 10467
subst 10444 10445 10330 10460 10468
= 1868 64
refl 1700
law 10471
subst 10470 450 10370 10413 10472
subst 9682 10442 10330 10469 10473
subst 9682 10330 9683 10441 10474
subst 9682 9683 112 10439 10475
= 9620 1700
imp 10477 89
imp 1695 10478
imp 10479 89
+ 1868 1
= 10481 1868
imp 10482 89
imp 1753 10483
imp 10484 89
= 1 1868
imp 1689 10486
* 450 17
= 1754 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 1753 10493
imp 10494 89
imp 1695 10495
imp 10496 89
imp 10487 10497
imp 10498 89
imp 10485 10499
= 10481 10488
imp 10501 89
imp 1753 10502
imp 10503 89
= 1 10488
imp 1689 10505
* 450 112
= 1754 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 1753 10512
imp 10513 89
imp 1695 10514
imp 10515 89
imp 10506 10516
imp 10517 89
imp 10504 10518
all 10519
= 254 10507
imp 10521 89
imp 253 10522
imp 10523 89
= 1 10507
imp 268 10525
* 450 127
= 314 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 253 10532
imp 10533 89
imp 274 10534
imp 10535 89
imp 10526 10536
imp 10537 89
imp 10524 10538
all 10539
all 10540
spec 329 1700 3529
spec 10541 450 10542
spec 10520 1 10543
spec 10500 0 10544
mp 1695 3529 4148
+ 1868 0
= 10547 1
subst 10486 1700 10330 10474 10472
+ 10330 0
add0 10330
law 10551
= 10547 4276
refl 9620
law 10554
subst 10553 1700 10330 10474 10555
subst 10548 10550 10330 10552 10556
subst 10548 10330 1700 10549 10557
mp 10477 10546 10558
intro 10559
mp 10480 10545 10560
subst 9681 1700 112 10476 10561
mp 9631 9669 10562
mp 268 3529 10563
intro 10564
gen 10565
mp 9614 9617 10566
intro 10567
dne 10568
mp 269 3529 10569
intro 10570
gen 10571
mp 3108 3529 10572
intro 10573
dne 10574
intro 10575
intro 10576
intro 10577
intro 10578
intro 10579
gen 10580
gen 10581
gen 10582
gen 10583
gen 10584
gen 10585
mp 3118 9612 10586
intro 10587
= 1589 127
imp 10589 89
all 10590
imp 10591 89
imp 10592 9356
imp 2932 10593
imp 3095 9378
imp 9350 10595
all 10596
= 4292 112
imp 10598 89
all 10599
imp 10600 89
imp 10601 9411
imp 3419 10602
all 10603
all 10604
= 1415 112
imp 10606 89
all 10607
imp 10608 89
imp 1838 2474
imp 10609 10610
imp 1616 10611
all 10612
all 10613
all 10614
spec 3081 112 3529
spec 10615 127 10616
spec 10605 17 10617
spec 10597 5 10618
spec 10594 1 10619
mp 2967 10620 3529
= 380 2907
imp 10622 89
all 10623
imp 10624 89
+ 2912 112
= 17 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10625 10631
imp 10632 89
imp 10633 89
imp 2905 10634
imp 10635 89
imp 10636 89
imp 466 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
= 1589 5
imp 10646 89
all 10647
imp 10648 89
imp 10645 10649
imp 9350 10650
imp 9354 10651
imp 2417 10652
= 358 1419
imp 10654 89
all 10655
imp 10656 89
+ 1424 127
= 17 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10657 10663
imp 10664 89
imp 10665 89
imp 1413 10666
imp 10667 89
imp 10668 89
imp 466 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
= 380 1480
imp 10678 89
all 10679
imp 10680 89
+ 1485 112
= 17 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10681 10687
imp 10688 89
imp 10689 89
imp 1476 10690
imp 10691 89
imp 10692 89
imp 466 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 186
imp 10677 10702
imp 9363 10703
imp 2417 10704
all 10705
= 2640 112
imp 10707 89
all 10708
imp 10709 89
imp 7644 186
imp 7592 10711
imp 10710 10712
imp 2417 10713
all 10714
all 10715
imp 1588 2207
imp 10717 89
imp 10718 89
imp 466 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 10711
imp 430 10728
imp 2417 10729
all 10730
all 10731
all 10732
spec 3090 450 3529
spec 10733 359 10734
spec 10716 127 10735
spec 10706 112 10736
spec 10653 17 10737
spec 92 450 3529
mp 2417 10738 10739
mp 3095 10740 3529
mp 2932 10741 3529
mp 2967 10742 3529
mp 430 10621 10743
mp 291 10744 3529
mp 1765 10745 3529
intro 10746
intro 10747
intro 10748
intro 10749
intro 10750
gen 10751
gen 10752
gen 10753
gen 10754
gen 10755
gen 10756
mp 3105 10588 10757
intro 10758
* 17 359
+ 10760 1
= 10761 5
imp 10762 89
all 10763
imp 10764 89
= 169 10760
imp 10766 89
all 10767
imp 10768 89
* 112 750
= 380 10770
imp 10771 89
all 10772
imp 10773 89
+ 10770 1
= 10775 5
imp 10776 89
all 10777
imp 10778 89
= 380 5
imp 10780 89
all 10781
imp 10782 89
imp 10779 10783
imp 10774 10784
= 358 17
imp 10786 89
all 10787
imp 10788 89
imp 108 2325
imp 10789 10790
all 10791
spec 125 6 3529
spec 10792 1969 10793
spec 10785 1 10794
s 4071
+ 10796 1
= 10797 10760
imp 10798 89
all 10799
imp 10800 89
= 169 10796
imp 10802 89
all 10803
imp 10804 89
s 4242
= 380 10806
imp 10807 89
all 10808
imp 10809 89
+ 10806 1
= 10811 5
imp 10812 89
all 10813
imp 10814 89
imp 10815 10783
imp 10810 10816
spec 10792 453 10793
spec 10817 1969 10818
= 6 453
imp 10054 10783
spec 110 6 3529
spec 10821 453 10822
= 1 10796
= 10796 1
= 10796 193
refl 453
law 10827
subst 10826 452 5 4278 10828
subst 10825 6 10055 10074 10829
subst 10825 10055 10000 10058 10830
subst 10824 453 10000 10831 10828
subst 10054 10000 453 10832 10075
mp 10820 10823 10833
mp 10805 10819 10834
= 9366 10760
imp 10836 89
all 10837
imp 10838 89
= 10797 9365
imp 10840 89
all 10841
imp 10842 89
* 750 112
= 10811 10844
imp 10845 89
all 10846
imp 10847 89
+ 10844 1
= 10849 5
imp 10850 89
all 10851
imp 10852 89
imp 10853 10815
imp 10848 10854
* 51 127
s 10856
+ 10857 1
= 10858 17
imp 10859 89
all 10860
imp 10861 89
= 10858 5
imp 10863 89
all 10864
imp 10865 89
imp 108 10866
imp 10862 10867
all 10868
spec 125 453 3529
spec 10869 395 10870
spec 10855 1969 10871
= 25 17
imp 10873 89
all 10874
imp 10875 89
= 451 750
imp 10877 89
all 10878
imp 10879 89
= 10811 9724
imp 10881 89
all 10882
imp 10883 89
imp 121 10884
imp 274 10885
imp 10880 10886
= 451 757
imp 10888 89
all 10889
imp 10890 89
= 10797 3005
imp 10892 89
all 10893
imp 10894 89
imp 108 10895
imp 301 10896
imp 10891 10897
all 10898
= 10797 148
imp 10900 89
all 10901
imp 10902 89
imp 108 10903
imp 301 10904
imp 1949 10905
all 10906
all 10907
spec 442 51 3529
spec 10908 127 10909
spec 10899 5 10910
spec 10887 5 10911
mp 2243 10912 3529
imp 2936 2265
all 10914
all 10915
= 380 2942
imp 10917 89
all 10918
imp 10919 89
+ 2947 112
= 17 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10920 10926
imp 10927 89
imp 10928 89
imp 10916 10929
imp 10930 89
imp 10931 89
imp 466 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 223
* 5 1469
s 10942
+ 10943 1
= 10944 491
imp 10945 89
all 10946
imp 10947 89
+ 496 10942
= 127 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10948 10954
imp 10955 89
imp 485 10956
imp 895 10957
all 10958
all 10959
imp 10960 989
imp 10961 89
imp 10962 89
imp 466 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 223
all 10972
spec 1388 127 3529
imp 2085 223
imp 1695 10975
imp 108 223
imp 301 10977
all 10978
spec 125 51 3529
spec 10979 450 10980
spec 10976 127 10981
spec 102 51 3529
mp 1695 10982 10983
mp 2243 10984 3529
mp 2230 10974 10985
spec 10973 112 10986
spec 10941 5 10987
mp 2218 10988 3529
mp 301 10913 10989
spec 92 5 3529
mp 10876 10990 10991
mp 10843 10872 10992
= 395 1969
= 9365 1
imp 10995 10853
spec 110 395 3529
spec 10996 1969 10997
spec 10344 5 10345
mp 10994 10998 10999
mp 10839 10993 11000
mp 10801 10835 11001
mp 10769 10795 11002
= 169 1414
imp 11004 89
all 11005
imp 11006 89
imp 11007 1266
all 11008
all 11009
* 127 757
s 11011
+ 11012 1
s 1001
* 11014 5
s 11015
= 11013 11016
imp 11017 89
all 11018
imp 11019 89
* 1 11016
+ 11021 11011
= 17 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11020 11027
imp 11028 89
imp 11029 89
imp 11010 11030
imp 11031 89
imp 11032 89
imp 466 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
= 169 1478
imp 11042 89
all 11043
imp 11044 89
imp 11045 2265
all 11046
all 11047
* 359 902
s 11049
+ 11050 1
s 2940
* 11052 5
s 11053
= 11051 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 11049
= 17 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
imp 11067 89
imp 11048 11068
imp 11069 89
imp 11070 89
imp 466 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 2292 10779
imp 11079 11080
imp 10592 11081
imp 1451 11082
= 169 1417
imp 11084 89
all 11085
imp 11086 89
imp 11087 10957
all 11088
all 11089
s 1414
* 11091 5
s 11092
= 358 11093
imp 11094 89
all 11095
imp 11096 89
* 1 11093
+ 11098 127
= 17 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11097 11104
imp 11105 89
imp 11106 89
imp 11090 11107
imp 11108 89
imp 11109 89
imp 466 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 2936 10957
all 11119
all 11120
imp 11121 10929
imp 11122 89
imp 11123 89
imp 466 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 108
imp 11118 11133
imp 3095 11134
imp 2670 11135
all 11136
= 169 4324
imp 11138 89
all 11139
imp 11140 89
* 5 1390
s 11142
+ 11143 1
= 11144 491
imp 11145 89
all 11146
imp 11147 89
+ 496 11142
= 127 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 11148 11154
imp 11155 89
imp 485 11156
imp 11141 11157
all 11158
all 11159
s 1478
* 11161 5
s 11162
= 358 11163
imp 11164 89
all 11165
imp 11166 89
* 1 11163
+ 11168 127
= 17 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11167 11174
imp 11175 89
imp 11176 89
imp 11160 11177
imp 11178 89
imp 11179 89
imp 466 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 1162 11157
all 11189
all 11190
imp 11191 1197
imp 11192 89
imp 11193 89
imp 466 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 108
imp 11188 11203
imp 10601 11204
imp 4922 11205
all 11206
all 11207
* 5 1648
s 11209
+ 11210 1
= 11211 491
imp 11212 89
all 11213
imp 11214 89
+ 496 11209
= 127 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11215 11221
imp 11222 89
imp 485 11223
imp 1585 11224
all 11225
all 11226
imp 11227 2207
imp 11228 89
imp 11229 89
imp 466 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 1162 11224
all 11239
all 11240
imp 11241 1197
imp 11242 89
imp 11243 89
imp 466 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 108
imp 11238 11253
imp 132 11254
imp 5068 11255
all 11256
all 11257
all 11258
spec 2238 127 3529
spec 11259 231 11260
spec 11208 17 11261
spec 11137 1969 11262
spec 11083 1 11263
mp 2230 11264 10985
mp 430 11265 3529
* 112 902
s 11267
+ 11268 1
= 11269 11054
imp 11270 89
all 11271
imp 11272 89
+ 11059 11267
= 17 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11273 11279
imp 11280 89
imp 11281 89
imp 11048 11282
imp 11283 89
imp 11284 89
imp 466 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 10940 11293
imp 1005 10957
all 11295
all 11296
* 112 935
s 11298
+ 11299 1
= 11300 1014
imp 11301 89
all 11302
imp 11303 89
+ 1019 11298
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 11312 89
imp 11297 11313
imp 11314 89
imp 11315 89
imp 466 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 10971 11324
all 11325
spec 1042 127 3529
spec 11326 112 11327
spec 11294 5 11328
mp 2218 11329 3529
mp 11041 11266 11330
mp 2023 11331 3529
mp 10765 11003 11332
intro 11333
intro 11334
intro 11335
intro 11336
gen 11337
gen 11338
gen 11339
gen 11340
gen 11341
mp 3091 10759 11342
intro 11343
imp 1689 191
= 1754 0
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
imp 1753 11350
imp 11351 89
imp 1695 11352
imp 11353 89
imp 11345 11354
imp 11355 89
imp 11356 191
spec 2495 450 3529
spec 11357 1 11358
imp 268 1900
* 112 0
+ 11361 1
= 11362 359
imp 11363 89
imp 278 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 274 11369
imp 11370 89
imp 11360 11371
imp 11372 89
= 1507 750
imp 11374 89
imp 394 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 610 11380
imp 11381 89
imp 1506 11382
imp 11383 89
= 396 750
imp 11385 89
imp 394 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 610 11391
imp 11392 89
imp 7707 11393
imp 11394 89
imp 11395 402
imp 11384 11396
= 9366 757
imp 11398 89
imp 7741 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 2230 11404
imp 11405 89
imp 9364 11406
imp 11407 89
= 7743 757
imp 11409 89
imp 7741 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 2230 11415
imp 11416 89
imp 7737 11417
imp 11418 89
imp 11419 104
imp 11408 11420
all 11421
= 1070 902
imp 11423 89
imp 278 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 274 11429
imp 11430 89
imp 1069 11431
imp 11432 89
imp 11433 104
imp 1838 11434
all 11435
all 11436
spec 1086 127 3529
spec 11437 17 11438
spec 11422 5 11439
spec 11397 0 11440
mp 2463 11441 3529
* 17 0
+ 11443 127
= 11444 127
imp 11445 89
imp 3075 11446
imp 11447 89
imp 1328 1900
* 127 0
+ 11450 1
= 11451 750
imp 11452 89
imp 394 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 610 11458
imp 11459 89
imp 11449 11460
imp 11461 89
imp 11366 11462
imp 11388 11408
all 11464
= 254 757
imp 11466 89
imp 253 11467
imp 11468 89
imp 11469 1838
all 11470
all 11471
spec 295 127 3529
spec 11472 17 11473
spec 11465 0 11474
spec 11463 127 11475
mp 3075 3529 3529
+ 11361 359
= 11478 1
+ 0 127
spec 3 127 3529
+ 1 359
= 11478 11482
mul0 17
law 11484
refl 11444
law 11486
subst 11483 11443 0 11485 11487
subst 11479 11480 127 11481 11488
mp 11445 11477 11489
intro 11490
mp 11448 11476 11491
mp 11373 11442 11492
subst 4069 5 0 11493 3529
mp 11356 11359 11494
intro 11495
intro 11496
intro 11497
intro 11498
gen 11499
gen 11500
gen 11501
gen 11502
gen 11503
mp 3082 11344 11504
intro 11505
imp 268 89
mp 2889 3529 3529
intro 11508
intro 11509
mp 2891 3529 11510
intro 11511
dne 11512
mp 2886 3529 3529
intro 11514
intro 11515
mp 2888 11513 11516
intro 11517
dne 11518
mp 2881 3529 3529
intro 11520
intro 11521
mp 2885 11519 11522
intro 11523
dne 11524
mp 2551 11525 3529
mp 269 11526 3529
intro 11527
imp 614 1766
imp 848 11529
spec 214 17 3529
spec 11530 51 11531
mp 1953 11532 3529
= 0 17
imp 11534 89
= 2 112
imp 11536 89
all 11537
imp 11538 89
spec 7678 17 7679
spec 97 17 3529
mp 11539 11540 11541
subst 191 0 17 3529 4788
mp 268 3529 11543
intro 11544
mp 11535 11542 11545
mp 274 11533 11546
mp 2551 11528 11547
mp 191 3529 11548
intro 11549
mp 2878 3529 3529
intro 11551
intro 11552
mp 2891 3529 11553
intro 11554
dne 11555
mp 268 11556 3529
mp 269 11557 3529
mp 191 3529 11558
intro 11559
mp 11507 11550 11560
intro 11561
dne 11562
intro 11563
intro 11564
intro 11565
gen 11566
gen 11567
gen 11568
mp 3071 11506 11569
intro 11570
mp 3040 3529 3529
intro 11572
intro 11573
mp 3042 3529 11574
intro 11575
dne 11576
mp 3037 3529 3529
intro 11578
intro 11579
mp 3039 11577 11580
intro 11581
dne 11582
mp 3015 3529 3529
intro 11584
intro 11585
mp 3036 11583 11586
intro 11587
dne 11588
mp 2545 11589 3529
mp 3011 11590 3529
mp 268 11591 3529
mp 269 11592 3529
mp 2594 3529 11593
intro 11594
* 757 1
= 11596 935
subst 311 17 0 3529 5388
* 757 0
= 11599 1
subst 2589 902 0 3529 7475
mul0 750
law 11602
subst 11600 0 902 11601 11603
subst 11597 0 17 11598 11604
mp 3010 3529 3529
intro 11606
intro 11607
mp 3039 11577 11608
intro 11609
dne 11610
mp 1328 11611 3529
subst 104 3008 902 11605 11612
mp 2594 3529 11613
intro 11614
mp 3011 11595 11615
intro 11616
dne 11617
mp 2594 3529 11618
intro 11619
* 902 1
= 11621 935
refl 5
law 11623
subst 331 5 0 3529 11624
* 902 0
= 11626 1
mul0 757
law 11628
subst 11627 0 902 11601 11629
subst 11622 0 5 11625 11630
mp 3007 3529 3529
intro 11632
intro 11633
mp 3042 3529 11634
intro 11635
dne 11636
mp 1446 11637 3529
subst 104 3005 902 11631 11638
mp 2594 3529 11639
intro 11640
mp 2545 11620 11641
intro 11642
dne 11643
intro 11644
intro 11645
mp 3013 3529 11646
mp 3034 3529 3529
intro 11648
intro 11649
mp 3036 11583 11650
intro 11651
dne 11652
mp 3019 3529 3529
intro 11654
intro 11655
mp 3033 11653 11656
intro 11657
dne 11658
mp 2545 11659 3529
mp 3011 11660 3529
mp 268 11661 3529
mp 2776 11662 3529
mp 2599 3529 11663
intro 11664
= 0 51
imp 223 7676
spec 189 0 3529
spec 11667 51 11668
mp 3509 11669 4269
imp 1689 269
= 2740 0
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 2739 11676
imp 11677 89
imp 1695 11678
imp 11679 89
imp 11671 11680
imp 11681 89
spec 11357 5 11358
imp 1689 402
= 2722 5
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 2721 11689
imp 11690 89
imp 1695 11691
imp 11692 89
imp 11684 11693
imp 11694 89
subst 11695 112 0 3529 3529
mp 11682 11683 11696
subst 331 5 0 11697 11624
subst 2531 5 51 3529 11698
mp 11666 11670 11699
intro 11700
dne 11701
mp 2599 3529 11702
intro 11703
mp 3011 11665 11704
intro 11705
dne 11706
mp 2599 3529 11707
intro 11708
= 11621 902
subst 331 5 51 3529 11624
spec 53 757 3529
subst 11710 51 5 11711 11712
subst 104 3005 757 11713 11638
mp 2599 3529 11714
intro 11715
mp 2545 11709 11716
intro 11717
dne 11718
intro 11719
intro 11720
mp 3017 3529 11721
mp 3031 3529 3529
intro 11723
intro 11724
mp 3033 11653 11725
intro 11726
dne 11727
mp 3023 3529 3529
intro 11729
intro 11730
mp 3030 11728 11731
intro 11732
dne 11733
mp 2545 11734 3529
mp 3011 11735 3529
mp 2551 11736 3529
mp 269 11737 3529
mp 2604 3529 11738
intro 11739
= 11596 757
subst 311 17 51 3529 5388
spec 53 750 3529
subst 11741 51 17 11742 11743
subst 104 3008 750 11744 11612
mp 2604 3529 11745
intro 11746
mp 3011 11740 11747
intro 11748
dne 11749
mp 2604 3529 11750
intro 11751
imp 1689 268
= 2722 0
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 2721 11758
imp 11759 89
imp 1695 11760
imp 11761 89
imp 11753 11762
imp 11763 89
spec 11357 17 11358
imp 1689 1766
= 1701 5
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 1699 11771
imp 11772 89
imp 1695 11773
imp 11774 89
imp 11766 11775
imp 11776 89
subst 11777 127 0 3529 3529
mp 11764 11765 11778
subst 311 17 0 11779 5388
subst 2531 17 51 3529 11780
mp 11666 11670 11781
intro 11782
dne 11783
mp 2604 3529 11784
intro 11785
mp 2545 11752 11786
intro 11787
dne 11788
intro 11789
intro 11790
mp 3021 3529 11791
mp 3028 3529 3529
intro 11793
intro 11794
mp 3030 11728 11795
intro 11796
dne 11797
mp 2545 11798 3529
mp 3011 11799 3529
mp 2551 11800 3529
mp 2776 11801 3529
mp 3024 3529 11802
intro 11803
mp 3024 3529 11702
intro 11805
mp 3011 11804 11806
intro 11807
dne 11808
mp 3024 3529 11809
intro 11810
mp 3024 3529 11784
intro 11812
mp 2545 11811 11813
intro 11814
dne 11815
intro 11816
intro 11817
mp 3026 11792 11818
intro 11819
mp 3046 11722 11820
intro 11821
mp 3049 11647 11822
intro 11823
intro 11824
intro 11825
intro 11826
intro 11827
gen 11828
gen 11829
gen 11830
gen 11831
gen 11832
gen 11833
gen 11834
gen 11835
gen 11836
mp 3065 11571 11837
intro 11838
spec 2182 1 3529
imp 268 3504
* 112 51
+ 11842 1
= 11843 127
imp 11844 89
imp 278 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 274 11850
imp 11851 89
imp 11841 11852
imp 11853 89
imp 400 89
all 11855
imp 11856 89
imp 610 11857
imp 11858 89
imp 7707 11859
imp 11860 89
imp 11861 402
imp 1518 11862
= 7743 750
imp 11864 89
imp 7741 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 2230 11870
imp 11871 89
imp 7737 11872
imp 11873 89
imp 11874 104
imp 9377 11875
all 11876
= 1070 757
imp 11878 89
imp 278 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 274 11884
imp 11885 89
imp 1069 11886
imp 11887 89
imp 11888 104
imp 3612 11889
all 11890
all 11891
spec 1086 112 3529
spec 11892 17 11893
spec 11877 5 11894
spec 11863 51 11895
mp 291 11896 3529
* 17 51
+ 11898 0
= 11899 112
imp 11900 89
imp 274 11901
imp 11902 89
imp 1328 3504
* 127 51
+ 11905 1
= 11906 359
imp 11907 89
imp 394 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 610 11913
imp 11914 89
imp 11904 11915
imp 11916 89
imp 11847 11917
imp 400 9377
all 11919
= 254 750
imp 11921 89
imp 253 11922
imp 11923 89
imp 11924 3612
all 11925
all 11926
spec 295 112 3529
spec 11927 17 11928
spec 11920 51 11929
spec 11918 0 11930
imp 10645 223
spec 9825 127 9827
spec 11932 17 11933
mp 2967 11934 3529
mp 274 3529 11935
+ 11842 0
= 11937 1
imp 10645 9737
imp 4316 11939
= 358 1480
imp 11941 89
all 11942
imp 11943 89
+ 1485 127
= 17 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11944 11950
imp 11951 89
imp 11952 89
imp 1476 11953
imp 11954 89
imp 11955 89
imp 466 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 10701 104
imp 11964 11965
all 11966
spec 7648 127 7649
spec 11967 112 11968
spec 11940 17 11969
= 4292 8498
imp 11971 89
all 11972
imp 11973 89
+ 8503 757
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 89
imp 8496 11983
imp 11984 89
imp 11985 89
imp 466 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
subst 11994 359 127 3529 3529
mp 3395 11970 11995
mp 2967 11996 3529
subst 5086 112 17 11997 10438
add0 17
law 11999
= 11937 4276
spec 53 17 3529
refl 11899
law 12003
subst 12001 11898 17 12002 12004
subst 11938 10063 17 12000 12005
subst 11938 17 112 11998 12006
mp 11900 11936 12007
intro 12008
mp 11903 11931 12009
mp 11854 11897 12010
subst 4069 5 51 12011 3529
mp 2181 11840 12012
intro 12013
intro 12014
intro 12015
intro 12016
intro 12017
gen 12018
gen 12019
gen 12020
gen 12021
gen 12022
gen 12023
mp 2978 11839 12024
intro 12025
mp 2883 3529 3529
intro 12027
intro 12028
mp 2885 11519 12029
intro 12030
dne 12031
mp 2551 12032 3529
mp 2776 12033 3529
subst 104 51 17 11742 12034
intro 12035
mp 2551 12036 11547
mp 331 3529 12037
intro 12038
mp 2880 3529 3529
intro 12040
intro 12041
mp 2888 11513 12042
intro 12043
dne 12044
mp 268 12045 3529
mp 2776 12046 3529
subst 104 0 17 11598 12047
mp 331 3529 12048
intro 12049
mp 11507 12039 12050
intro 12051
dne 12052
intro 12053
intro 12054
intro 12055
gen 12056
gen 12057
gen 12058
mp 2898 12026 12059
intro 12060
spec 4848 1 4849
= 4865 1390
imp 12063 89
imp 2674 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 2670 12069
imp 12070 89
imp 4864 12071
imp 12072 89
imp 12073 89
all 12074
= 254 1648
imp 12076 89
imp 253 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 301 12082
imp 12083 89
imp 297 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
spec 309 1416 3529
spec 12089 359 12090
imp 4917 191
* 902 5
+ 12093 1
= 12094 1390
imp 12095 89
imp 4926 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 4922 12101
imp 12102 89
imp 12092 12103
imp 12104 89
imp 12105 89
all 12106
spec 12089 750 12090
= 750 112
= 757 127
* 3176 5
= 127 12111
imp 268 12112
* 3130 1
= 127 12114
imp 1328 12115
= 127 3246
imp 269 12117
imp 191 12118
imp 3011 12119
imp 11507 12120
imp 2776 5367
imp 191 12122
imp 3011 12123
imp 11507 12124
imp 269 9276
imp 1131 12126
imp 3011 12127
imp 11507 12128
= 127 1639
imp 2776 12130
imp 1131 12131
imp 3011 12132
imp 11507 12133
imp 12134 89
imp 12129 12135
imp 12136 89
imp 12137 89
imp 12125 12138
imp 12139 89
imp 12140 89
imp 12121 12141
imp 12142 89
imp 12143 89
imp 12116 12144
imp 12145 89
imp 12146 89
imp 12113 12147
imp 12148 89
* 3176 1
= 757 12150
imp 1328 12151
* 3130 5
= 757 12153
imp 268 12154
= 757 3246
imp 191 12156
imp 269 12157
imp 11507 12158
imp 3011 12159
= 757 3176
imp 1131 12161
imp 269 12162
imp 11507 12163
imp 3011 12164
= 757 3130
imp 191 12166
imp 2776 12167
imp 11507 12168
imp 3011 12169
= 757 1639
imp 1131 12171
imp 2776 12172
imp 11507 12173
imp 3011 12174
imp 12175 89
imp 12170 12176
imp 12177 89
imp 12178 89
imp 12165 12179
imp 12180 89
imp 12181 89
imp 12160 12182
imp 12183 89
imp 12184 89
imp 12155 12185
imp 12186 89
imp 12187 89
imp 12152 12188
imp 12189 89
= 3176 3130
= 3246 3176
* 3246 5
= 902 12193
imp 1446 12194
* 3176 17
= 902 12196
imp 1328 12197
= 902 3168
imp 269 12199
imp 268 12200
imp 3011 12201
imp 2545 12202
= 902 3246
imp 2776 12204
imp 268 12205
imp 3011 12206
imp 2545 12207
= 902 3176
imp 269 12209
imp 2551 12210
imp 3011 12211
imp 2545 12212
= 902 3130
imp 2776 12214
imp 2551 12215
imp 3011 12216
imp 2545 12217
imp 12218 89
imp 12213 12219
imp 12220 89
imp 12221 89
imp 12208 12222
imp 12223 89
imp 12224 89
imp 12203 12225
imp 12226 89
imp 12227 89
imp 12198 12228
imp 12229 89
imp 12230 89
imp 12195 12231
imp 12232 89
* 3246 17
= 1 12234
imp 1328 12235
= 1 12111
imp 1446 12237
imp 268 6688
imp 269 12239
imp 2545 12240
imp 3011 12241
imp 2551 6491
imp 269 12243
imp 2545 12244
imp 3011 12245
imp 268 6282
imp 2776 12247
imp 2545 12248
imp 3011 12249
imp 2551 6089
imp 2776 12251
imp 2545 12252
imp 3011 12253
imp 12254 89
imp 12250 12255
imp 12256 89
imp 12257 89
imp 12246 12258
imp 12259 89
imp 12260 89
imp 12242 12261
imp 12262 89
imp 12263 89
imp 12238 12264
imp 12265 89
imp 12266 89
imp 12236 12267
imp 12268 89
= 902 1
imp 12269 12270
imp 12233 12271
imp 1899 12272
imp 1953 12273
imp 12192 12274
= 3168 3246
* 3168 17
= 5 12277
imp 1445 12278
* 3246 112
= 5 12280
imp 1446 12281
= 5 5184
imp 268 12283
imp 1328 12284
imp 2545 12285
imp 2544 12286
= 5 3168
imp 2551 12288
imp 1328 12289
imp 2545 12290
imp 2544 12291
= 5 3246
imp 268 12293
imp 2557 12294
imp 2545 12295
imp 2544 12296
= 5 3176
imp 2551 12298
imp 2557 12299
imp 2545 12300
imp 2544 12301
imp 12302 89
imp 12297 12303
imp 12304 89
imp 12305 89
imp 12292 12306
imp 12307 89
imp 12308 89
imp 12287 12309
imp 12310 89
imp 12311 89
imp 12282 12312
imp 12313 89
imp 12314 89
imp 12279 12315
imp 12316 89
* 3168 112
= 1 12318
imp 1446 12319
imp 1445 12235
imp 1328 6859
imp 268 12322
imp 2544 12323
imp 2545 12324
imp 2557 6688
imp 268 12326
imp 2544 12327
imp 2545 12328
imp 1328 6491
imp 2551 12330
imp 2544 12331
imp 2545 12332
imp 2557 6282
imp 2551 12334
imp 2544 12335
imp 2545 12336
imp 12337 89
imp 12333 12338
imp 12339 89
imp 12340 89
imp 12329 12341
imp 12342 89
imp 12343 89
imp 12325 12344
imp 12345 89
imp 12346 89
imp 12321 12347
imp 12348 89
imp 12349 89
imp 12320 12350
imp 12351 89
imp 12352 104
imp 12317 12353
imp 1953 12354
imp 2008 12355
imp 12276 12356
all 12357
= 5184 3168
* 5184 17
= 5 12360
imp 2665 12361
* 3168 127
= 5 12363
imp 1445 12364
= 5 3223
imp 268 12366
imp 1446 12367
imp 2544 12368
imp 8709 12369
imp 2551 12283
imp 1446 12371
imp 2544 12372
imp 8709 12373
imp 268 12288
imp 8548 12375
imp 2544 12376
imp 8709 12377
imp 2551 12293
imp 8548 12379
imp 2544 12380
imp 8709 12381
imp 12382 89
imp 12378 12383
imp 12384 89
imp 12385 89
imp 12374 12386
imp 12387 89
imp 12388 89
imp 12370 12389
imp 12390 89
imp 12391 89
imp 12365 12392
imp 12393 89
imp 12394 89
imp 12362 12395
imp 12396 89
* 5184 127
= 1 12398
imp 1445 12399
= 1 12277
imp 2665 12401
= 1 3223
imp 1446 12403
imp 268 12404
imp 8709 12405
imp 2544 12406
imp 8548 6859
imp 268 12408
imp 8709 12409
imp 2544 12410
imp 1446 6688
imp 2551 12412
imp 8709 12413
imp 2544 12414
imp 8548 6491
imp 2551 12416
imp 8709 12417
imp 2544 12418
imp 12419 89
imp 12415 12420
imp 12421 89
imp 12422 89
imp 12411 12423
imp 12424 89
imp 12425 89
imp 12407 12426
imp 12427 89
imp 12428 89
imp 12402 12429
imp 12430 89
imp 12431 89
imp 12400 12432
imp 12433 89
imp 12434 104
imp 12397 12435
imp 1953 12436
imp 2248 12437
imp 12359 12438
all 12439
all 12440
= 3223 5184
* 3223 17
= 5 12443
imp 4917 12444
* 5184 112
= 5 12446
imp 2665 12447
= 5 5331
imp 268 12449
imp 1328 12450
imp 8709 12451
imp 8754 12452
imp 2551 12366
imp 1328 12454
imp 8709 12455
imp 8754 12456
imp 2557 12284
imp 8709 12458
imp 8754 12459
imp 2557 12289
imp 8709 12461
imp 8754 12462
imp 12463 89
imp 12460 12464
imp 12465 89
imp 12466 89
imp 12457 12467
imp 12468 89
imp 12469 89
imp 12453 12470
imp 12471 89
imp 12472 89
imp 12448 12473
imp 12474 89
imp 12475 89
imp 12445 12476
imp 12477 89
* 3223 112
= 1 12479
imp 2665 12480
= 1 12360
imp 4917 12482
= 1 5331
imp 1328 12484
imp 268 12485
imp 8754 12486
imp 8709 12487
imp 2557 12403
imp 268 12489
imp 8754 12490
imp 8709 12491
imp 2551 12322
imp 8754 12493
imp 8709 12494
imp 2551 12326
imp 8754 12496
imp 8709 12497
imp 12498 89
imp 12495 12499
imp 12500 89
imp 12501 89
imp 12492 12502
imp 12503 89
imp 12504 89
imp 12488 12505
imp 12506 89
imp 12507 89
imp 12483 12508
imp 12509 89
imp 12510 89
imp 12481 12511
imp 12512 89
imp 12513 104
imp 12478 12514
imp 1953 12515
imp 2008 12516
imp 12442 12517
all 12518
all 12519
all 12520
= 5331 3223
* 5331 17
= 5 12523
imp 2979 12524
= 5 12479
imp 1446 12526
= 5 5567
imp 268 12528
imp 1328 12529
imp 2545 12530
imp 8785 12531
imp 2551 12449
imp 1328 12533
imp 2545 12534
imp 8785 12535
imp 2557 12367
imp 2545 12537
imp 8785 12538
imp 2557 12371
imp 2545 12540
imp 8785 12541
imp 12542 89
imp 12539 12543
imp 12544 89
imp 12545 89
imp 12536 12546
imp 12547 89
imp 12548 89
imp 12532 12549
imp 12550 89
imp 12551 89
imp 12527 12552
imp 12553 89
imp 12554 89
imp 12525 12555
imp 12556 89
* 5331 112
= 1 12558
imp 1446 12559
= 1 12443
imp 2979 12561
= 1 5567
imp 1328 12563
imp 268 12564
imp 8785 12565
imp 2545 12566
imp 2557 12484
imp 268 12568
imp 8785 12569
imp 2545 12570
imp 1328 12403
imp 2551 12572
imp 8785 12573
imp 2545 12574
imp 2557 6859
imp 2551 12576
imp 8785 12577
imp 2545 12578
imp 12579 89
imp 12575 12580
imp 12581 89
imp 12582 89
imp 12571 12583
imp 12584 89
imp 12585 89
imp 12567 12586
imp 12587 89
imp 12588 89
imp 12562 12589
imp 12590 89
imp 12591 89
imp 12560 12592
imp 12593 89
imp 12594 104
imp 12557 12595
imp 1953 12596
imp 2008 12597
imp 12522 12598
all 12599
all 12600
all 12601
all 12602
= 5567 5331
* 5567 17
= 5 12605
imp 1445 12606
= 5 12558
imp 1446 12608
= 5 5711
imp 268 12610
imp 1328 12611
imp 2545 12612
imp 2544 12613
imp 2551 12528
imp 1328 12615
imp 2545 12616
imp 2544 12617
imp 2557 12450
imp 2545 12619
imp 2544 12620
imp 2557 12454
imp 2545 12622
imp 2544 12623
imp 12624 89
imp 12621 12625
imp 12626 89
imp 12627 89
imp 12618 12628
imp 12629 89
imp 12630 89
imp 12614 12631
imp 12632 89
imp 12633 89
imp 12609 12634
imp 12635 89
imp 12636 89
imp 12607 12637
imp 12638 89
* 5567 112
= 1 12640
imp 1446 12641
= 1 12523
imp 1445 12643
= 1 5711
imp 1328 12645
imp 268 12646
imp 2544 12647
imp 2545 12648
imp 2557 12563
imp 268 12650
imp 2544 12651
imp 2545 12652
imp 2551 12485
imp 2544 12654
imp 2545 12655
imp 2551 12489
imp 2544 12657
imp 2545 12658
imp 12659 89
imp 12656 12660
imp 12661 89
imp 12662 89
imp 12653 12663
imp 12664 89
imp 12665 89
imp 12649 12666
imp 12667 89
imp 12668 89
imp 12644 12669
imp 12670 89
imp 12671 89
imp 12642 12672
imp 12673 89
imp 12674 104
imp 12639 12675
imp 1953 12676
imp 2008 12677
imp 12604 12678
all 12679
all 12680
all 12681
all 12682
all 12683
= 5711 5567
* 5711 17
= 5 12686
imp 1445 12687
= 5 12640
imp 1446 12689
= 5 5880
imp 268 12691
imp 1328 12692
imp 2545 12693
imp 2544 12694
imp 2551 12610
imp 1328 12696
imp 2545 12697
imp 2544 12698
imp 2557 12529
imp 2545 12700
imp 2544 12701
imp 12702 2568
imp 12703 89
imp 12704 89
imp 12699 12705
imp 12706 89
imp 12707 89
imp 12695 12708
imp 12709 89
imp 12710 89
imp 12690 12711
imp 12712 89
imp 12713 89
imp 12688 12714
imp 12715 89
* 5711 112
= 1 12717
imp 1446 12718
= 1 12605
imp 1445 12720
= 1 5880
imp 1328 12722
imp 268 12723
imp 2544 12724
imp 2545 12725
imp 2557 12645
imp 268 12727
imp 2544 12728
imp 2545 12729
imp 2551 12564
imp 2544 12731
imp 2545 12732
imp 12733 2609
imp 12734 89
imp 12735 89
imp 12730 12736
imp 12737 89
imp 12738 89
imp 12726 12739
imp 12740 89
imp 12741 89
imp 12721 12742
imp 12743 89
imp 12744 89
imp 12719 12745
imp 12746 89
imp 12747 104
imp 12716 12748
imp 1953 12749
imp 2008 12750
imp 12685 12751
all 12752
all 12753
all 12754
all 12755
all 12756
all 12757
= 5880 757
* 5880 17
= 5 12760
imp 1445 12761
= 5 6096
imp 268 12763
imp 1328 12764
imp 2545 12765
imp 2544 12766
imp 2551 12691
imp 1328 12768
imp 2545 12769
imp 2544 12770
imp 12771 2571
imp 12772 89
imp 12773 89
imp 12767 12774
imp 12775 89
imp 12776 89
imp 2543 12777
imp 12778 89
imp 12779 89
imp 12762 12780
imp 12781 89
* 5880 112
= 1 12783
imp 1446 12784
= 1 6096
imp 1328 12786
imp 268 12787
imp 2544 12788
imp 2545 12789
imp 2557 12722
imp 268 12791
imp 2544 12792
imp 2545 12793
imp 12794 2612
imp 12795 89
imp 12796 89
imp 12790 12797
imp 12798 89
imp 12799 89
imp 2588 12800
imp 12801 89
imp 12802 89
imp 12785 12803
imp 12804 89
imp 12805 104
imp 12782 12806
imp 1953 12807
imp 2008 12808
imp 12759 12809
all 12810
all 12811
all 12812
all 12813
all 12814
all 12815
all 12816
= 5 6289
imp 268 12818
imp 1328 12819
imp 2545 12820
imp 2544 12821
imp 12822 2574
imp 12823 89
imp 12824 89
imp 2543 12825
imp 12826 89
imp 12827 89
imp 2540 12828
imp 12829 89
= 1 6289
imp 1328 12831
imp 268 12832
imp 2544 12833
imp 2545 12834
imp 12835 2615
imp 12836 89
imp 12837 89
imp 2588 12838
imp 12839 89
imp 12840 89
imp 2585 12841
imp 12842 89
imp 12843 104
imp 12830 12844
imp 1953 12845
imp 2008 12846
imp 2537 12847
all 12848
all 12849
all 12850
all 12851
all 12852
all 12853
all 12854
all 12855
spec 2637 3246 3529
spec 12856 3176 12857
spec 12817 3130 12858
spec 12758 1639 12859
spec 12684 112 12860
spec 12603 17 12861
spec 12521 5 12862
spec 12441 1 12863
spec 12358 757 12864
spec 12275 127 12865
mp 12191 12866 3529
= 380 6
imp 12868 89
all 12869
imp 12870 89
imp 12871 121
spec 217 5 3529
spec 12872 51 12873
mp 3001 3529 3529
intro 12875
intro 12876
mp 3003 3529 12877
intro 12878
dne 12879
mp 1695 12880 4148
mp 2739 3529 3529
intro 12882
intro 12883
mp 2999 12881 12884
intro 12885
dne 12886
mp 2739 12874 12887
mp 1899 12867 12888
mp 7781 3529 3529
intro 12890
intro 12891
mp 7783 3529 12892
intro 12893
dne 12894
mp 1695 12895 4148
mp 7779 12896 4152
intro 12897
dne 12898
mp 1753 4141 12899
mp 2128 12889 12900
= 757 902
imp 1689 12902
= 1415 450
imp 12904 89
all 12905
imp 12906 89
+ 1700 902
= 12908 935
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 12907 12913
imp 12914 89
imp 1695 12915
imp 12916 89
imp 12903 12917
imp 12918 89
imp 5156 268
* 1416 112
+ 12921 1
= 12922 2764
imp 12923 89
imp 5165 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 5161 12929
imp 12930 89
imp 12920 12931
imp 12932 89
= 5759 1639
imp 12934 89
imp 5165 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 5161 12940
imp 12941 89
imp 5757 12942
imp 12943 89
= 5937 3130
imp 12945 89
imp 5935 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 5931 12951
imp 12952 89
imp 5927 12953
imp 12954 89
= 7956 1639
imp 12956 89
imp 5935 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 5931 12962
imp 12963 89
imp 7954 12964
imp 12965 89
= 1 12193
imp 1446 12967
= 1 12196
imp 1328 12969
imp 269 6688
imp 268 12971
imp 3011 12972
imp 2545 12973
imp 2776 6491
imp 268 12975
imp 3011 12976
imp 2545 12977
imp 269 6282
imp 2551 12979
imp 3011 12980
imp 2545 12981
imp 2776 6089
imp 2551 12983
imp 3011 12984
imp 2545 12985
imp 12986 89
imp 12982 12987
imp 12988 89
imp 12989 89
imp 12978 12990
imp 12991 89
imp 12992 89
imp 12974 12993
imp 12994 89
imp 12995 89
imp 12970 12996
imp 12997 89
imp 12998 89
imp 12968 12999
imp 13000 89
imp 6000 13001
imp 3004 13002
imp 2992 13003
imp 5976 13004
imp 12966 13005
imp 12955 13006
imp 3167 13007
= 6153 3176
imp 13009 89
imp 6151 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 6147 13015
imp 13016 89
imp 6143 13017
imp 13018 89
= 9147 1639
imp 13020 89
imp 6151 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 6147 13026
imp 13027 89
imp 9145 13028
imp 13029 89
imp 1689 5654
= 1754 1469
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 1753 13036
imp 13037 89
imp 1695 13038
imp 13039 89
imp 13031 13040
imp 13041 89
* 3168 5
= 1 13043
imp 1445 13044
= 1 12280
imp 1446 13046
imp 269 6859
imp 1328 13048
imp 2545 13049
imp 2544 13050
imp 2776 6688
imp 1328 13052
imp 2545 13053
imp 2544 13054
imp 269 6491
imp 2557 13056
imp 2545 13057
imp 2544 13058
imp 2776 6282
imp 2557 13060
imp 2545 13061
imp 2544 13062
imp 13063 89
imp 13059 13064
imp 13065 89
imp 13066 89
imp 13055 13067
imp 13068 89
imp 13069 89
imp 13051 13070
imp 13071 89
imp 13072 89
imp 13047 13073
imp 13074 89
imp 13075 89
imp 13045 13076
imp 13077 89
imp 13042 13078
imp 2751 13079
imp 7905 13080
imp 13030 13081
imp 8021 13082
imp 13019 13083
imp 5000 13084
all 13085
= 6346 3246
imp 13087 89
imp 6344 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 6340 13093
imp 13094 89
imp 6336 13095
imp 13096 89
= 8050 3176
imp 13098 89
imp 6344 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 6340 13104
imp 13105 89
imp 8048 13106
imp 13107 89
imp 6335 6142
* 1648 1390
+ 13110 1
= 13111 3130
imp 13112 89
imp 6344 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 6340 13118
imp 13119 89
imp 13109 13120
imp 13121 89
imp 1689 3216
= 1754 1390
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 1753 13128
imp 13129 89
imp 1695 13130
imp 13131 89
imp 13123 13132
imp 13133 89
* 5184 5
= 1 13135
imp 2665 13136
imp 1445 12401
imp 269 12403
imp 268 13139
imp 2544 13140
imp 8709 13141
imp 2776 6859
imp 268 13143
imp 2544 13144
imp 8709 13145
imp 2551 12971
imp 2544 13147
imp 8709 13148
imp 2551 12975
imp 2544 13150
imp 8709 13151
imp 13152 89
imp 13149 13153
imp 13154 89
imp 13155 89
imp 13146 13156
imp 13157 89
imp 13158 89
imp 13142 13159
imp 13160 89
imp 13161 89
imp 13138 13162
imp 13163 89
imp 13164 89
imp 13137 13165
imp 13166 89
imp 13134 13167
imp 5811 13168
imp 6398 13169
imp 13122 13170
imp 13108 13171
imp 13097 13172
imp 5036 13173
all 13174
all 13175
imp 6544 4917
* 2764 902
+ 13178 1
= 13179 3168
imp 13180 89
imp 6553 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 6549 13186
imp 13187 89
imp 13177 13188
imp 13189 89
imp 6544 2665
* 2764 757
+ 13192 1
= 13193 3246
imp 13194 89
imp 6553 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 6549 13200
imp 13201 89
imp 13191 13202
imp 13203 89
* 3223 5
= 1 13205
imp 4917 13206
imp 2665 12482
imp 269 12484
imp 268 13209
imp 8709 13210
imp 8754 13211
imp 2776 12403
imp 268 13213
imp 8709 13214
imp 8754 13215
imp 2551 13048
imp 8709 13217
imp 8754 13218
imp 2551 13052
imp 8709 13220
imp 8754 13221
imp 13222 89
imp 13219 13223
imp 13224 89
imp 13225 89
imp 13216 13226
imp 13227 89
imp 13228 89
imp 13212 13229
imp 13230 89
imp 13231 89
imp 13208 13232
imp 13233 89
imp 13234 89
imp 13207 13235
imp 13236 89
imp 2763 13237
imp 5988 13238
imp 7980 13239
imp 6594 13240
imp 13204 13241
imp 13190 13242
imp 5128 13243
all 13244
all 13245
all 13246
= 2764 0
imp 13248 2979
= 219 1639
imp 13250 89
all 13251
imp 13252 89
= 7 3130
imp 13254 89
all 13255
imp 13256 89
* 1639 935
+ 13258 1
= 13259 5184
imp 13260 89
imp 13257 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13253 13266
imp 13267 89
imp 13249 13268
imp 13269 89
imp 13248 1446
* 1639 359
+ 13272 1
= 13273 3168
imp 13274 89
imp 13257 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13253 13280
imp 13281 89
imp 13271 13282
imp 13283 89
imp 13248 1328
* 1639 127
+ 13286 1
= 13287 3246
imp 13288 89
imp 13257 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13253 13294
imp 13295 89
imp 13285 13296
imp 13297 89
* 5331 5
= 1 13299
imp 2979 13300
imp 1446 12561
imp 269 12563
imp 268 13303
imp 2545 13304
imp 8785 13305
imp 2776 12484
imp 268 13307
imp 2545 13308
imp 8785 13309
imp 2551 13139
imp 2545 13311
imp 8785 13312
imp 2551 13143
imp 2545 13314
imp 8785 13315
imp 13316 89
imp 13313 13317
imp 13318 89
imp 13319 89
imp 13310 13320
imp 13321 89
imp 13322 89
imp 13306 13323
imp 13324 89
imp 13325 89
imp 13302 13326
imp 13327 89
imp 13328 89
imp 13301 13329
imp 13330 89
imp 2763 13331
imp 2751 13332
imp 8034 13333
imp 13298 13334
imp 13284 13335
imp 13270 13336
imp 5220 13337
all 13338
all 13339
all 13340
all 13341
= 1639 0
imp 13343 1445
= 219 3130
imp 13345 89
all 13346
imp 13347 89
= 7 3176
imp 13349 89
all 13350
imp 13351 89
* 3130 750
+ 13353 1
= 13354 3223
imp 13355 89
imp 13352 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13348 13361
imp 13362 89
imp 13344 13363
imp 13364 89
imp 13343 1446
* 3130 359
+ 13367 1
= 13368 5184
imp 13369 89
imp 13352 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13348 13375
imp 13376 89
imp 13366 13377
imp 13378 89
imp 13343 1328
* 3130 127
+ 13381 1
= 13382 3168
imp 13383 89
imp 13352 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13348 13389
imp 13390 89
imp 13380 13391
imp 13392 89
* 5567 5
= 1 13394
imp 1445 13395
imp 1446 12643
imp 269 12645
imp 268 13398
imp 2545 13399
imp 2544 13400
imp 2776 12563
imp 268 13402
imp 2545 13403
imp 2544 13404
imp 2551 13209
imp 2545 13406
imp 2544 13407
imp 2551 13213
imp 2545 13409
imp 2544 13410
imp 13411 89
imp 13408 13412
imp 13413 89
imp 13414 89
imp 13405 13415
imp 13416 89
imp 13417 89
imp 13401 13418
imp 13419 89
imp 13420 89
imp 13397 13421
imp 13422 89
imp 13423 89
imp 13396 13424
imp 13425 89
imp 2763 13426
imp 2751 13427
imp 2733 13428
imp 13393 13429
imp 13379 13430
imp 13365 13431
imp 6042 13432
all 13433
all 13434
all 13435
all 13436
all 13437
= 2640 5341
imp 13439 89
all 13440
imp 13441 89
+ 5346 935
= 17 13443
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 13442 13448
imp 13449 89
imp 13450 89
imp 5338 13451
imp 13452 89
imp 13453 89
imp 466 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
* 5711 5
= 1 13463
imp 1445 13464
imp 1446 12720
imp 269 12722
imp 268 13467
imp 2545 13468
imp 2544 13469
imp 2776 12645
imp 268 13471
imp 2545 13472
imp 2544 13473
imp 2551 13303
imp 2545 13475
imp 2544 13476
imp 2551 13307
imp 2545 13478
imp 2544 13479
imp 13480 89
imp 13477 13481
imp 13482 89
imp 13483 89
imp 13474 13484
imp 13485 89
imp 13486 89
imp 13470 13487
imp 13488 89
imp 13489 89
imp 13466 13490
imp 13491 89
imp 13492 89
imp 13465 13493
imp 13494 89
imp 2763 13495
imp 2751 13496
imp 2733 13497
imp 5600 13498
imp 5589 13499
imp 5450 13500
imp 13462 13501
all 13502
all 13503
all 13504
all 13505
all 13506
all 13507
* 5880 5
= 1 13509
imp 1445 13510
= 1 12686
imp 1446 13512
imp 269 12786
imp 268 13514
imp 2545 13515
imp 2544 13516
imp 2776 12722
imp 268 13518
imp 2545 13519
imp 2544 13520
imp 2551 13398
imp 2545 13522
imp 2544 13523
imp 2551 13402
imp 2545 13525
imp 2544 13526
imp 13527 89
imp 13524 13528
imp 13529 89
imp 13530 89
imp 13521 13531
imp 13532 89
imp 13533 89
imp 13517 13534
imp 13535 89
imp 13536 89
imp 13513 13537
imp 13538 89
imp 13539 89
imp 13511 13540
imp 13541 89
imp 2763 13542
imp 2751 13543
imp 2733 13544
imp 5744 13545
imp 5733 13546
imp 5578 13547
imp 2664 13548
all 13549
all 13550
all 13551
all 13552
all 13553
all 13554
all 13555
spec 13556 1416 3529
spec 13508 935 13557
spec 13438 112 13558
spec 13342 17 13559
spec 13247 902 13560
spec 13176 5 13561
spec 13086 1 13562
spec 13008 757 13563
mp 5153 13564 3529
mp 12944 13565 3529
mp 12933 13566 3529
mp 5798 13567 3529
mp 3004 13568 3529
mp 7784 13569 3529
mp 12919 13570 3529
mp 12190 12901 13571
= 5773 1390
imp 13573 89
imp 5165 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 5161 13579
imp 13580 89
imp 5771 13581
imp 13582 89
= 5951 1648
imp 13584 89
imp 5935 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 5931 13590
imp 13591 89
imp 5949 13592
imp 13593 89
imp 3973 12269
imp 2992 13595
imp 3004 13596
imp 13594 13597
imp 12955 13598
imp 12966 13599
imp 3167 13600
= 6167 2764
imp 13602 89
imp 6151 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 6147 13608
imp 13609 89
imp 6165 13610
imp 13611 89
imp 1446 13044
imp 268 13048
imp 2544 13614
imp 2545 13615
imp 268 13052
imp 2544 13617
imp 2545 13618
imp 2551 13056
imp 2544 13620
imp 2545 13621
imp 2551 13060
imp 2544 13623
imp 2545 13624
imp 13625 89
imp 13622 13626
imp 13627 89
imp 13628 89
imp 13619 13629
imp 13630 89
imp 13631 89
imp 13616 13632
imp 13633 89
imp 13634 89
imp 12321 13635
imp 13636 89
imp 13637 89
imp 13613 13638
imp 13639 89
imp 3997 13640
imp 5811 13641
imp 2992 13642
imp 13612 13643
imp 13019 13644
imp 8021 13645
imp 5000 13646
all 13647
imp 6335 2979
* 1648 935
+ 13650 1
= 13651 1639
imp 13652 89
imp 6344 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 6340 13658
imp 13659 89
imp 13649 13660
imp 13661 89
imp 1445 13136
imp 8709 13140
imp 2544 13664
imp 8709 13144
imp 2544 13666
imp 8709 13147
imp 2544 13668
imp 8709 13150
imp 2544 13670
imp 13671 89
imp 13669 13672
imp 13673 89
imp 13674 89
imp 13667 13675
imp 13676 89
imp 13677 89
imp 13665 13678
imp 13679 89
imp 13680 89
imp 12402 13681
imp 13682 89
imp 13683 89
imp 13663 13684
imp 13685 89
imp 4023 13686
imp 5988 13687
imp 2733 13688
imp 13662 13689
imp 13097 13690
imp 13108 13691
imp 5036 13692
all 13693
all 13694
= 6583 3130
imp 13696 89
imp 6553 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 6549 13702
imp 13703 89
imp 6581 13704
imp 13705 89
imp 2665 13206
imp 8754 13210
imp 8709 13708
imp 8754 13214
imp 8709 13710
imp 8754 13217
imp 8709 13712
imp 8754 13220
imp 8709 13714
imp 13715 89
imp 13713 13716
imp 13717 89
imp 13718 89
imp 13711 13719
imp 13720 89
imp 13721 89
imp 13709 13722
imp 13723 89
imp 13724 89
imp 12483 13725
imp 13726 89
imp 13727 89
imp 13707 13728
imp 13729 89
imp 2763 13730
imp 3985 13731
imp 6398 13732
imp 13706 13733
imp 13190 13734
imp 13204 13735
imp 5128 13736
all 13737
all 13738
all 13739
imp 13248 4917
* 1639 902
+ 13742 1
= 13743 3168
imp 13744 89
imp 13257 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13253 13750
imp 13751 89
imp 13741 13752
imp 13753 89
= 13273 5184
imp 13755 89
imp 13257 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13253 13761
imp 13762 89
imp 13271 13763
imp 13764 89
= 13287 3176
imp 13766 89
imp 13257 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13253 13772
imp 13773 89
imp 13285 13774
imp 13775 89
imp 4917 13300
imp 8754 13305
imp 8754 13309
imp 8754 13312
imp 8754 13315
imp 13781 89
imp 13780 13782
imp 13783 89
imp 13784 89
imp 13779 13785
imp 13786 89
imp 13787 89
imp 13778 13788
imp 13789 89
imp 13790 89
imp 13302 13791
imp 13792 89
imp 13793 89
imp 13777 13794
imp 13795 89
imp 2763 13796
imp 2751 13797
imp 7980 13798
imp 13776 13799
imp 13765 13800
imp 13754 13801
imp 5220 13802
all 13803
all 13804
all 13805
all 13806
= 13354 5184
imp 13808 89
imp 13352 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13348 13814
imp 13815 89
imp 13344 13816
imp 13817 89
= 13368 3223
imp 13819 89
imp 13352 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13348 13825
imp 13826 89
imp 13366 13827
imp 13828 89
= 13382 3246
imp 13830 89
imp 13352 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13348 13836
imp 13837 89
imp 13380 13838
imp 13839 89
imp 13840 13429
imp 13829 13841
imp 13818 13842
imp 6042 13843
all 13844
all 13845
all 13846
all 13847
all 13848
imp 5472 13498
imp 5733 13850
imp 3234 13851
imp 13462 13852
all 13853
all 13854
all 13855
all 13856
all 13857
all 13858
imp 5600 13545
imp 5902 13860
imp 5450 13861
imp 2664 13862
all 13863
all 13864
all 13865
all 13866
all 13867
all 13868
all 13869
spec 13870 1416 3529
spec 13859 935 13871
spec 13849 17 13872
spec 13807 112 13873
spec 13740 359 13874
spec 13695 1 13875
spec 13648 5 13876
spec 13601 127 13877
mp 5153 13878 3529
mp 12933 13879 3529
mp 12944 13880 3529
imp 191 2665
+ 970 1
= 13883 1648
imp 13884 89
imp 336 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 223 13890
imp 13891 89
imp 13882 13892
imp 13893 89
= 2640 4438
imp 13895 89
all 13896
imp 13897 89
+ 4443 935
= 17 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 13898 13904
imp 13905 89
imp 13906 89
imp 4436 13907
imp 13908 89
imp 13909 89
imp 466 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
= 4940 3142
imp 13919 89
all 13920
imp 13921 89
+ 3147 1416
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13922 13928
imp 13929 89
imp 13930 89
imp 3137 13931
imp 13932 89
imp 13933 89
imp 466 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
= 380 3142
imp 13943 89
all 13944
imp 13945 89
+ 3147 112
= 17 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13946 13952
imp 13953 89
imp 13954 89
imp 3137 13955
imp 13956 89
imp 13957 89
imp 466 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
= 757 1
imp 13966 13967
imp 13942 13968
= 358 4975
imp 13970 89
all 13971
imp 13972 89
+ 4980 127
= 17 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13973 13979
imp 13980 89
imp 13981 89
imp 4971 13982
imp 13983 89
imp 13984 89
imp 466 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
= 380 4975
imp 13994 89
all 13995
imp 13996 89
+ 4980 112
= 17 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13997 14003
imp 14004 89
imp 14005 89
imp 4971 14006
imp 14007 89
imp 14008 89
imp 466 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 104
imp 13993 14018
all 14019
spec 7648 1416 7649
spec 14020 750 14021
spec 13969 935 14022
mp 13918 14023 3529
mp 5153 14024 3529
subst 13894 750 935 14025 3529
mp 13583 13881 14026
mp 7784 14027 3529
mp 3004 14028 3529
mp 7825 14029 3529
mp 12149 13572 14030
mp 12110 3529 14031
intro 14032
gen 14033
mp 7786 7803 14034
intro 14035
dne 14036
mp 12109 3529 14037
intro 14038
gen 14039
mp 7786 7803 14040
intro 14041
dne 14042
mp 4900 3529 14043
intro 14044
gen 14045
mp 12107 12108 14046
intro 14047
dne 14048
mp 4895 3529 14049
intro 14050
gen 14051
mp 12075 12091 14052
intro 14053
dne 14054
intro 14055
intro 14056
intro 14057
intro 14058
intro 14059
intro 14060
gen 14061
gen 14062
gen 14063
gen 14064
gen 14065
gen 14066
gen 14067
mp 1850 12062 14068
intro 14069
intro 14070
intro 14071
gen 14072
gen 14073
gen 14074
gen 14075
gen 14076
gen 14077
gen 14078
gen 14079
mp 2877 12061 14080
intro 14081
mp 2620 3529 3529
intro 14083
intro 14084
mp 2622 3529 14085
intro 14086
dne 14087
mp 2617 3529 3529
intro 14089
intro 14090
mp 2619 14088 14091
intro 14092
dne 14093
mp 2614 3529 3529
intro 14095
intro 14096
mp 2616 14094 14097
intro 14098
dne 14099
mp 2611 3529 3529
intro 14101
intro 14102
mp 2613 14100 14103
intro 14104
dne 14105
mp 2608 3529 3529
intro 14107
intro 14108
mp 2610 14106 14109
intro 14110
dne 14111
mp 2545 14112 3529
mp 2544 14113 3529
mp 2551 14114 3529
mp 2557 14115 3529
subst 1748 1 750 14116 4808
refl 750
law 14118
subst 13967 750 1 14117 14119
mp 2579 3529 3529
intro 14121
intro 14122
mp 2581 3529 14123
intro 14124
dne 14125
mp 2576 3529 3529
intro 14127
intro 14128
mp 2578 14126 14129
intro 14130
dne 14131
mp 2573 3529 3529
intro 14133
intro 14134
mp 2575 14132 14135
intro 14136
dne 14137
mp 2570 3529 3529
intro 14139
intro 14140
mp 2572 14138 14141
intro 14142
dne 14143
mp 2567 3529 3529
intro 14145
intro 14146
mp 2569 14144 14147
intro 14148
dne 14149
mp 2544 14150 3529
mp 2545 14151 3529
mp 2557 14152 3529
mp 2551 14153 3529
subst 402 750 1 14120 14154
intro 14155
mp 2551 14156 11547
mp 104 3529 14157
intro 14158
mp 2598 3529 3529
intro 14160
intro 14161
mp 2613 14100 14162
intro 14163
dne 14164
mp 2545 14165 3529
mp 2544 14166 3529
mp 268 14167 3529
mp 2557 14168 3529
subst 1748 1 902 14169 4808
subst 2589 902 757 3529 7475
subst 12270 902 1 14170 14171
mp 2562 3529 3529
intro 14173
intro 14174
mp 2569 14144 14175
intro 14176
dne 14177
mp 2544 14178 3529
mp 2545 14179 3529
mp 2557 14180 3529
mp 268 14181 3529
subst 402 757 1 14172 14182
mp 104 3529 14183
intro 14184
mp 11507 14159 14185
intro 14186
dne 14187
intro 14188
= 2244 5
imp 14190 89
all 14191
imp 14192 89
imp 2296 9737
imp 14193 14194
spec 214 112 3529
spec 14195 51 14196
mp 2008 14197 3529
imp 9618 89
= 2 127
imp 14200 89
all 14201
imp 14202 89
spec 7678 112 7679
spec 97 112 3529
mp 14203 14204 14205
subst 191 0 112 3529 4788
mp 1328 3529 14207
intro 14208
mp 14199 14206 14209
mp 610 14198 14210
mp 2557 14189 14211
mp 104 3529 14212
intro 14213
= 935 1
mp 2603 3529 3529
intro 14216
intro 14217
mp 2610 14106 14218
intro 14219
dne 14220
mp 2545 14221 3529
mp 2544 14222 3529
mp 2551 14223 3529
mp 1328 14224 3529
subst 1748 1 757 14225 4808
subst 14215 757 1 14226 3529
mp 2556 3529 3529
intro 14228
intro 14229
mp 2572 14138 14230
intro 14231
dne 14232
mp 2544 14233 3529
mp 2545 14234 3529
mp 1328 14235 3529
mp 2551 14236 3529
subst 402 902 1 14227 14237
intro 14238
mp 2551 14239 11547
mp 104 3529 14240
intro 14241
mp 2593 3529 3529
intro 14243
intro 14244
mp 2616 14094 14245
intro 14246
dne 14247
mp 2545 14248 3529
mp 2544 14249 3529
mp 268 14250 3529
mp 1328 14251 3529
subst 1748 1 935 14252 4808
refl 935
law 14254
subst 7430 935 1 14253 14255
mp 2550 3529 3529
intro 14257
intro 14258
mp 2575 14132 14259
intro 14260
dne 14261
mp 2544 14262 3529
mp 2545 14263 3529
mp 1328 14264 3529
mp 268 14265 3529
subst 402 935 1 14256 14266
mp 104 3529 14267
intro 14268
mp 11507 14242 14269
intro 14270
dne 14271
mp 104 3529 14272
intro 14273
mp 3011 14214 14274
intro 14275
dne 14276
mp 104 3529 14277
intro 14278
= 4927 1
mp 2585 3529 3529
intro 14281
intro 14282
mp 2622 3529 14283
intro 14284
dne 14285
mp 1446 14286 3529
subst 1748 1 2583 14287 4808
* 935 127
= 4367 14289
subst 2594 757 902 14171 8701
refl 2583
law 14292
subst 14290 902 757 14291 14293
subst 14280 2583 1 14288 14294
mp 2543 3529 3529
intro 14296
intro 14297
mp 2578 14126 14298
intro 14299
dne 14300
mp 1446 14301 3529
subst 402 2541 1 14295 14302
mp 104 3529 14303
intro 14304
mp 2545 14279 14305
intro 14306
dne 14307
mp 104 3529 14308
intro 14309
= 5614 1
mp 2588 3529 3529
intro 14312
intro 14313
mp 2619 14088 14314
intro 14315
dne 14316
mp 1445 14317 3529
subst 1748 1 2586 14318 4808
= 1209 2583
refl 2586
law 14321
subst 14320 757 902 14171 14322
subst 14311 2586 1 14319 14323
mp 2540 3529 3529
intro 14325
intro 14326
mp 2581 3529 14327
intro 14328
dne 14329
mp 1445 14330 3529
subst 402 2538 1 14324 14331
mp 104 3529 14332
intro 14333
mp 2544 14310 14334
intro 14335
dne 14336
intro 14337
intro 14338
intro 14339
intro 14340
intro 14341
gen 14342
gen 14343
gen 14344
gen 14345
gen 14346
gen 14347
gen 14348
gen 14349
gen 14350
gen 14351
mp 2638 14082 14352
intro 14353
imp 336 2535
all 14355
all 14356
= 7 6
imp 14358 89
all 14359
imp 14360 89
= 7 168
imp 14362 89
all 14363
imp 14364 89
imp 14365 2535
spec 14356 193 3529
spec 14366 1 14367
spec 92 193 3529
mp 14361 14368 14369
gen 14370
intro 14371
all 14366
imp 14356 14373
all 14374
= 7 0
imp 14376 89
all 14377
imp 14378 89
imp 14379 2535
all 14380
ind 14356
spec 181 1 3529
imp 97 186
imp 470 14384
imp 108 10783
imp 2321 14386
all 14387
spec 125 193 3529
spec 14388 0 14389
spec 14385 1 14390
mp 14379 14391 3529
mp 97 14392 7681
mp 180 14383 14393
intro 14394
dne 14395
intro 14396
gen 14397
mp 14381 14382 14398
= 10481 112
imp 14400 89
imp 1753 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 1695 14406
imp 14407 89
imp 11345 14408
imp 14409 89
imp 14410 89
all 14411
imp 4261 89
all 14413
imp 14414 89
imp 301 14415
imp 14416 89
imp 297 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
spec 309 5 3529
spec 14422 450 14423
= 112 17
imp 5098 89
all 14426
imp 269 3024
= 337 750
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 336 14433
imp 14434 89
imp 301 14435
imp 14436 89
imp 14428 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
spec 352 112 3529
spec 14442 450 14443
= 127 112
+ 10507 5
+ 10527 17
= 14447 1
+ 10488 1
+ 10507 1
= 14450 359
imp 14451 89
imp 1753 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 1695 14457
imp 14458 89
imp 11753 14459
imp 14460 89
imp 1689 1328
+ 10527 1
= 14463 750
imp 14464 89
imp 1753 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 1695 14470
imp 14471 89
imp 14462 14472
imp 14473 89
imp 8615 14451
imp 14474 14475
= 14449 757
imp 14477 89
imp 1753 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 1695 14483
imp 14484 89
imp 11671 14485
imp 14486 89
= 10481 750
imp 3973 14488
imp 14487 14489
all 14490
imp 268 2599
= 314 902
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 253 14497
imp 14498 89
imp 274 14499
imp 14500 89
imp 14492 14501
imp 14502 89
imp 14503 11466
imp 1838 14504
all 14505
all 14506
spec 425 127 3529
spec 14507 450 14508
spec 14491 17 14509
spec 14476 1 14510
mp 14461 14511 3529
mp 5098 14512 3529
= 2740 14446
= 1457 1469
imp 14515 89
imp 1455 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 1451 14521
imp 14522 89
imp 1447 14523
imp 14524 89
imp 14525 4818
imp 1803 14526
all 14527
all 14528
all 14529
all 14530
all 14531
all 14532
all 14533
= 1457 1390
imp 14535 89
imp 1455 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 1451 14541
imp 14542 89
imp 1447 14543
imp 14544 89
imp 14545 1841
imp 1803 14546
all 14547
all 14548
all 14549
all 14550
all 14551
all 14552
all 14553
imp 14554 9737
= 358 750
imp 14556 89
all 14557
imp 14558 89
imp 1455 2535
spec 14560 112 3529
all 14465
imp 14562 89
= 358 10527
imp 14564 89
all 14565
imp 14566 89
* 450 359
= 1589 14568
imp 14569 89
all 14570
imp 14571 89
+ 14568 1
= 14573 5
imp 14574 89
all 14575
imp 14576 89
imp 14577 10649
imp 14572 14578
= 1477 17
imp 14580 89
all 14581
imp 14582 89
imp 108 9517
imp 14583 14584
all 14585
spec 125 231 3529
spec 14586 10507 14587
spec 14579 359 14588
= 10858 10527
imp 14590 89
all 14591
imp 14592 89
= 358 10857
imp 14594 89
all 14595
imp 14596 89
* 51 359
s 14598
= 1589 14599
imp 14600 89
all 14601
imp 14602 89
+ 14599 1
= 14604 5
imp 14605 89
all 14606
imp 14607 89
imp 14608 10649
imp 14603 14609
spec 14586 10806 14587
spec 14610 10507 14611
= 231 10806
= 357 1
imp 14614 10649
spec 110 231 3529
spec 14615 10806 14616
+ 51 112
= 1 10857
= 10857 1
+ 112 51
+ 1 127
= 128 14622
spec 15 112 3529
spec 14623 51 14624
+ 127 51
= 1 14626
= 14626 1
+ 112 0
s 14629
+ 127 0
s 14631
= 14632 193
add0 112
law 14634
refl 14630
law 14636
subst 14633 14629 112 14635 14637
addS 112 0
law 14639
subst 14628 14630 231 14638 14640
refl 14621
law 14642
subst 14627 14621 231 14641 14643
= 10857 193
spec 56 112 3529
refl 10806
law 14647
subst 14645 4242 112 14646 14648
subst 14620 231 14621 14644 14649
subst 14620 14621 14618 14625 14650
subst 14619 10806 14618 14651 14648
subst 14614 14621 14618 14625 14644
subst 14614 14618 10806 14652 14653
mp 14613 14617 14654
mp 14597 14612 14655
= 14463 10527
imp 14657 89
all 14658
imp 14659 89
= 14604 14568
imp 14661 89
all 14662
imp 14663 89
imp 14577 14608
imp 14664 14665
* 51 750
s 14667
+ 14668 1
= 14669 17
imp 14670 89
all 14671
imp 14672 89
= 14669 5
imp 14674 89
all 14675
imp 14676 89
imp 108 14677
imp 14673 14678
all 14679
spec 125 10806 3529
spec 14680 10507 14681
spec 14666 10507 14682
= 128 127
imp 14684 89
all 14685
imp 14686 89
= 14604 1868
imp 14688 89
all 14689
imp 14690 89
imp 14193 14691
imp 2230 14692
imp 2417 14693
= 10797 1868
imp 14695 89
all 14696
imp 14697 89
imp 108 14698
imp 301 14699
imp 2417 14700
all 14701
spec 10908 450 10909
spec 14702 112 14703
spec 14694 112 14704
mp 2417 14705 10739
mp 610 14706 14210
spec 92 112 3529
mp 14687 14707 14708
mp 14593 14683 14709
= 10507 10507
= 10527 1
imp 14712 14577
spec 110 10507 3529
spec 14713 10507 14714
refl 10507
law 14716
mp 14711 14715 14717
mp 14660 14710 14718
mp 14593 14656 14719
mp 14567 14589 14720
= 10481 757
imp 14722 89
imp 1753 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 1695 14728
imp 14729 89
imp 11345 14730
imp 14731 89
all 14723
imp 14733 89
imp 14732 14734
imp 9815 89
all 14736
imp 14737 89
imp 301 14738
imp 14739 89
imp 297 14740
imp 14741 89
all 9813
imp 14743 89
imp 14742 14744
all 14745
spec 448 359 3529
spec 14746 450 14747
spec 14735 112 14748
mp 14474 14749 3529
mp 14563 14721 14750
mp 14559 3529 14751
intro 14752
subst 5086 112 0 3529 10438
imp 4688 89
= 2 750
imp 14756 89
all 14757
imp 14758 89
spec 7678 359 7679
spec 97 359 3529
mp 14759 14760 14761
subst 191 0 359 3529 4788
mp 1445 3529 14763
intro 14764
mp 14755 14762 14765
subst 1455 0 112 14754 14766
mp 14559 3529 14767
intro 14768
mp 3011 14753 14769
intro 14770
dne 14771
mp 14559 14561 14772
spec 14555 17 14773
+ 51 1469
= 169 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 1410
all 14780
all 14781
+ 51 935
s 14783
* 14784 5
s 14785
= 1415 14786
imp 14787 89
all 14788
imp 14789 89
* 1 14786
+ 14791 902
= 17 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14790 14797
imp 14798 89
imp 14799 89
imp 14782 14800
imp 14801 89
imp 14802 89
imp 466 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
= 1589 14786
imp 14812 89
all 14813
imp 14814 89
+ 14791 359
= 17 14816
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 14815 14821
imp 14822 89
imp 14823 89
imp 14782 14824
imp 14825 89
imp 14826 89
imp 466 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 1768
imp 1712 14836
imp 1688 14837
imp 14811 14838
all 14839
all 14840
all 14841
all 14842
all 14843
all 14844
all 14845
imp 1864 1410
all 14847
all 14848
s 450
+ 14850 1
= 14851 1869
imp 14852 89
all 14853
imp 14854 89
+ 1874 450
= 17 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14855 14861
imp 14862 89
imp 14863 89
imp 14849 14864
imp 14865 89
imp 14866 89
imp 466 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 1689 1446
= 14573 757
imp 14877 89
imp 1753 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 1695 14883
imp 14884 89
imp 14876 14885
imp 14886 89
imp 14488 89
imp 1753 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 1695 14893
imp 14894 89
imp 11345 14895
imp 14896 89
= 1457 2764
imp 14898 89
imp 1455 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 1451 14904
imp 14905 89
imp 1447 14906
imp 14907 89
imp 4493 1767
imp 14835 14909
imp 1712 14910
imp 14908 14911
imp 14811 14912
all 14913
all 14914
all 14915
all 14916
all 14917
all 14918
all 14919
imp 14920 14554
imp 14897 14921
imp 14887 14922
imp 14875 14923
= 14449 902
imp 14925 89
imp 1753 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 1695 14931
imp 14932 89
imp 11671 14933
imp 14934 89
= 1457 1639
imp 14936 89
imp 1455 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 1451 14942
imp 14943 89
imp 1447 14944
imp 14945 89
imp 8647 1767
imp 14835 14947
imp 1712 14948
imp 14946 14949
imp 14811 14950
all 14951
all 14952
all 14953
all 14954
all 14955
all 14956
all 14957
imp 14958 1850
imp 14732 14959
imp 14935 14960
imp 14875 14961
all 14962
= 1589 1869
imp 14964 89
all 14965
imp 14966 89
+ 1874 359
= 17 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 14967 14973
imp 14974 89
imp 14975 89
imp 14849 14976
imp 14977 89
imp 14978 89
imp 466 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
= 1457 3130
imp 14988 89
imp 1455 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 1451 14994
imp 14995 89
imp 1447 14996
imp 14997 89
imp 5257 1767
imp 14835 14999
imp 1712 15000
imp 14998 15001
imp 14811 15002
all 15003
all 15004
all 15005
all 15006
all 15007
all 15008
all 15009
imp 15010 1850
imp 11433 15011
imp 3430 15012
imp 14987 15013
all 15014
all 15015
= 1457 3176
imp 15017 89
imp 1455 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 1451 15023
imp 15024 89
imp 1447 15025
imp 15026 89
imp 3215 1767
imp 1736 15028
imp 1712 15029
imp 15027 15030
imp 1677 15031
all 15032
all 15033
all 15034
all 15035
all 15036
all 15037
all 15038
imp 15039 1850
imp 9777 15040
imp 3738 15041
imp 1616 15042
all 15043
all 15044
all 15045
= 1457 3246
imp 15047 89
imp 1455 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 1451 15053
imp 15054 89
imp 1447 15055
imp 15056 89
imp 15057 1770
imp 1677 15058
all 15059
all 15060
all 15061
all 15062
all 15063
all 15064
all 15065
imp 15066 1850
imp 1638 15067
imp 3829 15068
imp 1616 15069
all 15070
all 15071
all 15072
all 15073
spec 1859 359 3529
spec 15074 127 15075
spec 15046 51 15076
spec 15016 450 15077
spec 14963 112 15078
spec 14924 17 15079
spec 1894 450 3529
mp 14875 15080 15081
mp 14474 15082 3529
mp 14461 15083 3529
imp 1827 14909
imp 1712 15085
imp 14908 15086
imp 1803 15087
all 15088
all 15089
all 15090
all 15091
all 15092
all 15093
spec 15094 219 3529
gen 15095
mp 14846 15084 15096
mp 14534 14774 15097
subst 5086 112 17 15098 10438
= 14450 14446
imp 3504 1446
+ 14598 1
= 15102 359
imp 15103 89
imp 3513 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 3509 15109
imp 15110 89
imp 15101 15111
imp 15112 89
imp 3504 1445
+ 14667 1
= 15115 750
imp 15116 89
imp 3513 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 3509 15122
imp 15123 89
imp 15114 15124
imp 15125 89
imp 3504 2665
* 51 757
+ 15128 1
= 15129 757
imp 15130 89
imp 3513 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 3509 15136
imp 15137 89
imp 15127 15138
imp 15139 89
imp 8615 402
imp 15126 15141
imp 3628 15142
imp 6398 15143
imp 15140 15144
imp 3628 15145
imp 3504 4917
* 51 902
+ 15148 1
= 15149 902
imp 15150 89
imp 3513 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 3509 15156
imp 15157 89
imp 15147 15158
imp 15159 89
= 112 757
imp 1689 15161
= 1701 902
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 1699 15167
imp 15168 89
imp 1695 15169
imp 15170 89
imp 15162 15171
imp 15172 89
imp 4083 1767
imp 3628 15174
imp 15173 15175
imp 15160 15176
imp 3628 15177
all 15178
imp 3504 2979
* 51 935
+ 15181 1
= 15182 935
imp 15183 89
imp 3513 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 3509 15189
imp 15190 89
imp 15180 15191
imp 15192 89
imp 1689 7804
= 7814 935
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 7813 15199
imp 15200 89
imp 1695 15201
imp 15202 89
imp 15194 15203
imp 15204 89
imp 1765 9737
imp 1838 15206
imp 3601 15207
imp 15205 15208
imp 15193 15209
imp 3628 15210
all 15211
all 15212
imp 3504 5156
* 51 1416
+ 15215 1
= 15216 1416
imp 15217 89
imp 3513 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 3509 15223
imp 15224 89
imp 15214 15225
imp 15226 89
= 112 935
imp 1689 15228
= 1701 1416
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 1699 15234
imp 15235 89
imp 1695 15236
imp 15237 89
imp 15229 15238
imp 15239 89
imp 3430 1767
imp 3601 15241
imp 15240 15242
imp 15227 15243
imp 3628 15244
all 15245
all 15246
all 15247
= 15102 1469
imp 15249 89
imp 3513 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 3509 15255
imp 15256 89
imp 15101 15257
imp 15258 89
imp 3601 4816
imp 1712 15260
imp 15259 15261
imp 3628 15262
all 15263
all 15264
all 15265
all 15266
= 1415 453
imp 15268 89
all 15269
imp 15270 89
+ 458 902
= 17 15272
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
imp 15271 15277
imp 15278 89
imp 15279 89
imp 3577 15280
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
imp 3829 1767
imp 3601 15292
imp 1712 15293
imp 14545 15294
imp 15291 15295
all 15296
all 15297
all 15298
all 15299
all 15300
imp 1827 1768
imp 1712 15302
imp 1688 15303
imp 1803 15304
all 15305
all 15306
all 15307
all 15308
all 15309
all 15310
spec 15311 0 3529
spec 15301 51 15312
spec 15267 359 15313
spec 15248 5 15314
spec 15213 51 15315
spec 15179 127 15316
spec 15146 1 15317
mp 3628 15318 3947
+ 14598 0
= 15320 359
imp 15321 89
imp 3509 15322
imp 15323 89
imp 15119 15140
= 3514 757
imp 15326 89
imp 3513 15327
imp 15328 89
= 4072 902
imp 15330 89
imp 3513 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 3509 15336
imp 15337 89
imp 4070 15338
imp 15339 89
imp 15329 15340
all 15341
spec 9818 51 9819
spec 15342 359 15343
spec 15325 0 15344
+ 14667 0
= 15346 1
+ 359 0
add0 359
law 15349
= 15346 4276
spec 56 359 3529
refl 15320
law 15353
subst 15351 14598 359 15352 15354
subst 15347 15348 359 15350 15355
mp 15321 4270 15356
intro 15357
mp 15324 15345 15358
mp 15126 15319 15359
mp 5811 15360 3529
mp 3628 15361 3947
+ 10856 0
= 15363 127
imp 15364 89
imp 3509 15365
imp 15366 89
imp 15106 15126
= 3514 750
imp 15369 89
imp 3513 15370
imp 15371 89
imp 15372 4083
all 15373
spec 11472 51 11473
spec 15374 127 15375
spec 15368 0 15376
= 15320 1
add0 127
law 15379
= 15320 4276
spec 56 127 3529
refl 15363
law 15383
subst 15381 10856 127 15382 15384
subst 15378 14631 127 15380 15385
mp 15364 4270 15386
intro 15387
mp 15367 15377 15388
mp 15113 15362 15389
mp 5098 15390 3529
subst 331 5 1 15391 11624
refl 14449
law 15393
subst 15100 1 5 15392 15394
subst 14514 17 112 15099 15395
subst 14448 14449 127 14513 15396
= 1 14447
imp 3973 14464
imp 14887 15399
imp 3997 14722
imp 14935 15401
all 15402
imp 268 2594
= 314 935
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 253 15409
imp 15410 89
imp 274 15411
imp 15412 89
imp 15404 15413
imp 15414 89
imp 15415 9812
imp 3430 15416
all 15417
all 15418
spec 425 359 3529
spec 15419 450 15420
spec 15403 112 15421
spec 15400 5 15422
mp 14474 15423 3529
mp 5811 15424 3529
refl 14446
law 15426
subst 15398 14446 359 15425 15427
subst 4903 14446 127 15397 15428
mp 2968 3529 15429
intro 15430
gen 15431
mp 14427 14444 15432
intro 15433
dne 15434
mp 14445 3529 15435
intro 15436
gen 15437
mp 14427 14444 15438
intro 15439
dne 15440
mp 14425 3529 15441
intro 15442
gen 15443
mp 14412 14424 15444
intro 15445
dne 15446
mp 37 3529 15447
intro 15448
gen 15449
mp 14412 14424 15450
intro 15451
dne 15452
mp 104 3529 15453
intro 15454
spec 2532 1 3529
= 1457 902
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
imp 1827 15241
imp 1712 15468
imp 15467 15469
imp 1803 15470
all 15471
all 15472
all 15473
all 15474
all 15475
all 15476
all 15477
subst 15478 5 0 3529 3529
mp 2530 15456 15479
subst 402 0 1 15480 3529
mp 104 3529 15481
intro 15482
mp 2408 15455 15483
intro 15484
dne 15485
intro 15486
gen 15487
intro 15488
imp 278 2535
spec 15490 1 3529
imp 121 186
imp 952 15492
spec 14388 5 14389
spec 15493 17 15494
mp 336 15495 3529
spec 12872 17 12873
mp 799 15497 3529
mp 625 15496 15498
mp 253 15491 15499
intro 15500
gen 15501
mp 14356 15489 15502
intro 15503
gen 15504
intro 15505
gen 15506
mp 14375 14399 15507
mp 14357 14372 15508
mp 2536 14354 15509
intro 15510
spec 2481 1 3529
imp 2939 10929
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
imp 15523 89
all 15524
spec 9615 112 9616
imp 2507 89
all 15527
imp 15528 89
spec 309 0 3529
spec 15529 1 15530
= 280 0
imp 15532 89
imp 278 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 274 15538
imp 15539 89
imp 270 15540
imp 15541 89
= 396 0
imp 15543 89
imp 394 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 610 15549
imp 15550 89
imp 7707 15551
imp 15552 89
imp 15553 191
spec 2509 17 3529
spec 15554 5 15555
mp 15542 15556 3529
subst 4069 5 0 15557 3529
mp 11356 11359 15558
= 1507 0
imp 15560 89
imp 394 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 610 15566
imp 15567 89
imp 1506 15568
imp 15569 89
= 2676 935
imp 15571 89
imp 2674 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 2670 15577
imp 15578 89
imp 2666 15579
imp 15580 89
imp 15581 9634
imp 2664 15582
imp 5653 15583
imp 15570 15584
imp 7542 15585
= 4292 4326
imp 15587 89
all 15588
imp 15589 89
+ 4331 757
= 17 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15590 15596
imp 15597 89
imp 15598 89
imp 4323 15599
imp 15600 89
imp 15601 89
imp 466 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
= 9700 0
imp 15611 89
imp 7741 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 2230 15617
imp 15618 89
imp 9699 15619
imp 15620 89
= 5428 1416
imp 15622 89
imp 4926 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 4922 15628
imp 15629 89
imp 5427 15630
imp 15631 89
imp 1765 402
imp 15632 15633
imp 4964 15634
imp 4916 15635
imp 15621 15636
imp 15610 15637
all 15638
= 1415 4382
imp 15640 89
all 15641
imp 15642 89
+ 4387 902
= 17 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 15643 15649
imp 15650 89
imp 15651 89
imp 4379 15652
imp 15653 89
imp 15654 89
imp 466 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 4407 15292
imp 1712 15664
imp 2521 15665
imp 15663 15666
all 15667
all 15668
= 2676 0
imp 15670 89
imp 2674 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 2670 15676
imp 15677 89
imp 2666 15678
imp 15679 89
imp 4463 1768
imp 7905 15681
imp 15680 15682
imp 13918 15683
all 15684
all 15685
all 15686
= 7852 0
imp 15688 89
imp 4926 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 4922 15694
imp 15695 89
imp 7850 15696
imp 15697 89
imp 5244 14909
imp 1712 15699
imp 15698 15700
imp 13942 15701
all 15702
all 15703
all 15704
all 15705
= 1415 4975
imp 15707 89
all 15708
imp 15709 89
+ 4980 902
= 17 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15710 15716
imp 15717 89
imp 15718 89
imp 4971 15719
imp 15720 89
imp 15721 89
imp 466 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 5322 14947
imp 1712 15731
imp 2521 15732
imp 15730 15733
all 15734
all 15735
all 15736
all 15737
all 15738
imp 1827 14999
imp 1712 15740
imp 2521 15741
imp 1803 15742
all 15743
all 15744
all 15745
all 15746
all 15747
all 15748
spec 15749 750 3529
spec 15739 17 15750
spec 15706 5 15751
spec 15687 1 15752
spec 15669 359 15753
spec 15639 127 15754
spec 15586 112 15755
mp 1827 15756 3529
mp 15542 15757 3529
mp 1765 15758 3529
mp 1803 15759 3529
mp 15467 15760 3529
mp 1712 15761 3529
subst 1748 1 112 15762 4808
subst 9737 1 0 15559 15763
mp 1328 3529 15764
intro 15765
gen 15766
mp 4897 4899 15767
intro 15768
dne 15769
mp 268 3529 15770
intro 15771
gen 15772
mp 15528 15531 15773
intro 15774
dne 15775
mp 269 3529 15776
intro 15777
gen 15778
mp 15525 15526 15779
intro 15780
dne 15781
intro 15782
intro 15783
intro 15784
gen 15785
gen 15786
gen 15787
gen 15788
mp 2480 15512 15789
subst 1748 1 0 15790 4808
intro 15791
gen 15792
mp 2533 15511 15793
intro 15794
imp 269 1900
+ 11443 1
= 15797 0
imp 15798 89
imp 253 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 301 15804
imp 15805 89
imp 15796 15806
imp 15807 89
= 1070 0
imp 15809 89
imp 278 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 274 15815
imp 15816 89
imp 1069 15817
imp 15818 89
imp 15819 104
imp 15542 15820
= 147 0
imp 15822 89
imp 394 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 610 15828
imp 15829 89
imp 1329 15830
imp 15831 89
imp 15553 104
imp 15832 15833
all 15834
all 15821
all 15836
spec 1086 0 3529
spec 15837 5 15838
spec 15835 1 15839
spec 15821 0 15840
mp 2507 15841 3529
intro 4788
mp 15796 3529 15843
* 5 0
+ 15845 0
= 15846 0
imp 15847 89
imp 301 15848
imp 15849 89
spec 15802 0 3529
mp 301 3529 3529
+ 11443 0
= 15853 1
+ 0 0
add0 0
law 15856
= 15853 4276
mul0 5
law 15859
refl 15846
law 15861
subst 15858 15845 0 15860 15862
subst 15854 15855 0 15857 15863
mp 15847 15852 15864
intro 15865
mp 15850 15851 15866
intro 15867
intro 15868
mp 15805 15844 15869
intro 15870
mp 15808 15842 15871
intro 15872
gen 15873
gen 15874
mp 2510 15795 15875
intro 15876
+ 70 0
= 15878 0
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 301 15883
imp 15884 89
imp 301 15885
imp 15886 89
imp 15796 15887
imp 15888 89
= 1051 0
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 952 15894
imp 15895 89
imp 274 15896
imp 15897 89
imp 270 15898
imp 15899 89
= 314 0
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 253 15905
imp 15906 89
imp 274 15907
imp 15908 89
imp 1069 15909
imp 15910 89
imp 15911 104
imp 15900 15912
= 169 127
imp 15914 89
all 15915
imp 15916 89
+ 10335 17
= 15918 0
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15917 15923
imp 15924 89
imp 610 15925
imp 15926 89
imp 1329 15927
imp 15928 89
+ 10335 5
= 15930 0
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 278 15935
imp 15936 89
imp 610 15937
imp 15938 89
imp 7707 15939
imp 15940 89
imp 15941 104
imp 15929 15942
all 15943
all 15913
all 15945
spec 1067 0 3529
spec 15946 5 15947
spec 15944 1 15948
spec 15913 0 15949
mp 2493 15950 3529
spec 15880 0 3529
mp 15847 15952 15864
intro 15953
mp 15882 15852 15954
intro 15955
intro 15956
mp 15886 15844 15957
intro 15958
mp 15889 15951 15959
intro 15960
gen 15961
gen 15962
mp 2496 15877 15963
intro 15964
imp 2452 89
all 15966
imp 15967 89
spec 2168 450 3529
spec 15968 1 15969
= 254 359
imp 15971 89
imp 253 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 301 15977
imp 15978 89
imp 297 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
spec 309 17 3529
spec 15984 1 15985
imp 7784 1131
imp 11384 15987
imp 3395 15988
imp 11408 2464
imp 4316 15990
all 15991
imp 1838 2464
imp 1827 15993
all 15994
all 15995
imp 2412 1328
= 1477 1395
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 9522 16002
imp 16003 89
imp 16004 89
imp 15523 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 2230 16010
imp 2417 16011
imp 16012 89
imp 9699 16013
imp 16014 89
imp 16015 89
imp 15997 16016
imp 16017 89
= 8 757
imp 16019 89
all 16020
imp 16021 89
= 4292 1395
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 16022 16027
imp 16028 89
imp 16029 89
imp 2431 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 1451 16035
imp 2417 16036
imp 16037 89
imp 9723 16038
imp 16039 89
imp 16040 89
imp 2413 16041
imp 16042 89
imp 3430 2464
imp 1616 16044
all 16045
all 16046
all 16047
imp 16043 16048
imp 2544 16049
spec 2472 127 3529
spec 16050 112 16051
mp 2545 16052 3529
mp 16018 16053 3529
spec 15996 17 16054
spec 15992 5 16055
spec 15989 1 16056
mp 1616 16057 3529
mp 2463 16058 3529
mp 1765 16059 3529
imp 11384 9355
imp 3395 16061
imp 11408 2474
imp 4316 16063
all 16064
imp 1827 10610
all 16066
all 16067
imp 3430 2474
imp 1616 16069
all 16070
all 16071
all 16072
spec 16073 112 3529
spec 16068 17 16074
spec 16065 5 16075
spec 16062 1 16076
mp 1616 16077 3529
mp 2463 16078 3529
mp 1765 16079 3529
subst 1748 1 0 16080 4808
subst 2531 1 51 16060 16081
mp 11666 11670 16082
mp 89 3529 16083
intro 16084
gen 16085
mp 4897 4899 16086
intro 16087
dne 16088
mp 89 3529 16089
intro 16090
gen 16091
mp 14421 15986 16092
intro 16093
dne 16094
mp 89 3529 16095
intro 16096
gen 16097
mp 9614 9617 16098
intro 16099
dne 16100
mp 89 3529 16101
intro 16102
gen 16103
mp 15967 15970 16104
intro 16105
dne 16106
intro 16107
dne 16108
intro 16109
gen 16110
mp 2482 15965 16111
intro 16112
imp 552 402
imp 121 16114
spec 214 5 3529
spec 16115 51 16116
imp 1906 89
imp 2085 89
imp 16119 2128
spec 1999 51 3529
spec 16120 5 16121
= 1589 359
imp 16123 89
all 16124
imp 16125 89
spec 181 127 3529
+ 9834 1
= 16128 359
imp 16129 89
all 16130
imp 16131 89
= 1589 9834
imp 16133 89
all 16134
imp 16135 89
= 1477 9862
imp 16137 89
all 16138
imp 16139 89
+ 9862 1
= 16141 5
imp 16142 89
all 16143
imp 16144 89
imp 16145 9517
imp 16140 16146
= 4292 17
imp 16148 89
all 16149
imp 16150 89
imp 108 9509
imp 16151 16152
all 16153
spec 125 357 3529
spec 16154 9795 16155
spec 16147 127 16156
= 10507 1
+ 17 17
= 1 9834
= 9834 1
* 17 10370
* 112 10370
= 16163 1
+ 11898 11898
+ 11842 11842
= 16166 1
+ 17 11898
+ 112 11842
= 16169 113
refl 16168
law 16171
subst 16170 11898 17 12002 16172
+ 1 11842
= 16166 16174
refl 16165
law 16176
subst 16175 11898 17 12002 16177
subst 16167 16168 16159 16173 16178
* 112 219
+ 11842 313
= 16180 16181
* 127 8
+ 395 10335
= 16183 16184
all 16185
spec 74 17 3529
spec 16186 51 16187
spec 16182 51 16188
subst 16164 16165 16159 16179 16189
= 9834 313
refl 9795
law 16192
subst 16191 450 10370 10413 16193
subst 16161 16162 16159 16190 16194
subst 16160 9795 16159 16195 16193
* 10370 17
* 10370 112
= 16198 1
+ 4071 4071
+ 4242 4242
= 16201 1
+ 17 4071
+ 112 4242
= 16204 113
refl 16203
law 16206
subst 16205 4071 17 4811 16207
+ 1 4242
= 16201 16209
refl 16200
law 16211
subst 16210 4071 17 4811 16212
subst 16202 16203 16159 16208 16213
spec 10461 17 10467
subst 16199 16200 16159 16214 16215
= 10507 1209
refl 10488
law 16218
subst 16217 450 10370 10413 16219
subst 16158 16197 16159 16216 16220
subst 16158 16159 9795 16196 16221
subst 10525 10488 16159 16221 16219
subst 16161 16159 10488 16223 16195
imp 11007 1410
all 16225
all 16226
* 359 450
s 16228
+ 16229 1
= 16230 11016
imp 16231 89
all 16232
imp 16233 89
+ 11021 16228
= 17 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16234 16240
imp 16241 89
imp 16242 89
imp 16227 16243
imp 16244 89
imp 16245 89
imp 466 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
= 358 357
imp 16255 89
all 16256
imp 16257 89
imp 2412 1446
imp 10645 16030
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 1451 16264
imp 2417 16265
imp 16266 89
imp 1447 16267
imp 16268 89
imp 16269 89
imp 16259 16270
imp 16271 89
= 1589 360
imp 16273 89
all 16274
imp 16275 89
imp 11045 1410
all 16277
all 16278
= 380 11054
imp 16280 89
all 16281
imp 16282 89
+ 11059 112
= 17 16284
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
imp 16283 16289
imp 16290 89
imp 16291 89
imp 16279 16292
imp 16293 89
imp 16294 89
imp 466 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 9517
imp 16276 16304
imp 16272 16305
imp 2417 16306
imp 2412 1445
= 8 902
imp 16309 89
all 16310
imp 16311 89
= 1415 1395
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 16312 16317
imp 16318 89
imp 16319 89
imp 10701 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 2670 16325
imp 2417 16326
imp 16327 89
imp 2666 16328
imp 16329 89
imp 16330 89
imp 16308 16331
imp 16332 89
imp 2431 9509
imp 14583 16334
imp 16333 16335
imp 2417 16336
all 16337
imp 2412 268
imp 4917 268
imp 1588 2281
imp 16341 89
imp 16342 89
imp 466 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
= 8 935
imp 16352 89
all 16353
imp 16354 89
= 2640 1395
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 16355 16360
imp 16361 89
imp 16362 89
imp 16351 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 4922 16368
imp 2417 16369
imp 16370 89
imp 16340 16371
imp 16372 89
imp 16373 89
imp 16339 16374
imp 16375 89
= 1415 5
imp 16377 89
all 16378
imp 16379 89
imp 2431 16380
imp 2321 16381
imp 16376 16382
imp 2417 16383
all 16384
all 16385
= 1589 1395
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 2296 16391
imp 16392 89
imp 16393 89
imp 16351 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 610 16399
imp 2417 16400
imp 16401 89
imp 1506 16402
imp 16403 89
imp 16404 89
imp 16339 16405
imp 16406 89
imp 2431 2325
imp 2321 16408
imp 16407 16409
imp 2417 16410
all 16411
all 16412
all 16413
spec 2349 450 3529
spec 16414 127 16415
spec 16386 112 16416
spec 16338 231 16417
spec 16307 9795 16418
mp 2417 16419 10739
mp 16018 16420 3529
spec 92 231 3529
mp 16258 16421 16422
= 10086 11054
imp 16424 89
all 16425
imp 16426 89
+ 11059 9834
= 17 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16427 16433
imp 16434 89
imp 16435 89
imp 16279 16436
imp 16437 89
imp 16438 89
imp 466 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 15523 16447
spec 10319 112 10320
spec 16448 17 16449
mp 1616 16450 3529
mp 16254 16423 16451
subst 9517 9795 10488 16224 16452
subst 9517 10488 9795 16222 16453
mp 16136 16157 16454
imp 1906 16132
imp 16132 1906
imp 16457 89
imp 16456 16458
all 11386
imp 16460 89
imp 552 16461
imp 16461 552
imp 16463 89
imp 16462 16464
imp 16465 89
imp 11384 16466
imp 610 16467
all 11410
imp 16469 89
imp 204 16470
imp 16470 204
imp 16472 89
imp 16471 16473
imp 16474 89
imp 11408 16475
imp 2230 16476
all 16477
all 11424
imp 16479 89
imp 204 16480
imp 16480 204
imp 16482 89
imp 16481 16483
imp 16484 89
imp 1838 16485
imp 274 16486
all 16487
all 16488
spec 2384 127 3529
spec 16489 17 16490
spec 16478 5 16491
spec 16468 450 16492
imp 15523 223
spec 9825 112 9827
spec 16494 17 16495
mp 1616 16496 3529
mp 274 16493 16497
mp 2463 16498 3529
mp 16456 3529 3529
intro 16500
intro 16501
mp 16459 16499 16502
intro 16503
dne 16504
mp 1906 16505 3529
mp 16132 16455 16506
mp 16126 16127 16507
intro 16508
mp 16118 16122 16509
mp 1899 16117 16510
= 11843 359
imp 16512 89
all 16513
imp 16514 89
imp 301 16515
imp 16515 301
imp 16517 89
imp 16516 16518
spec 16468 51 16492
mp 274 16520 16497
mp 2463 16521 3529
mp 16517 3529 3529
intro 16523
intro 16524
mp 16519 16522 16525
intro 16526
dne 16527
= 113 359
imp 16529 89
all 16530
imp 16531 89
= 11843 112
imp 16533 89
all 16534
imp 16535 89
= 11906 127
imp 16537 89
all 16538
imp 16539 89
= 11906 5
imp 16541 89
all 16542
imp 16543 89
imp 848 16544
imp 16540 16545
* 359 51
+ 16547 1
= 16548 17
imp 16549 89
all 16550
imp 16551 89
= 16548 5
imp 16553 89
all 16554
imp 16555 89
imp 108 16556
imp 16552 16557
all 16558
spec 125 11898 3529
spec 16559 17 16560
spec 16546 127 16561
= 11898 17
= 11842 1
imp 16564 16544
spec 110 11898 3529
spec 16565 17 16566
mp 16563 16567 12002
mp 16536 16562 16568
= 2244 359
imp 16570 89
all 16571
imp 16572 89
= 128 750
imp 16574 89
all 16575
imp 16576 89
= 9495 5
imp 16578 89
all 16579
imp 16580 89
imp 16581 848
imp 16577 16582
= 2244 17
imp 16584 89
all 16585
imp 16586 89
imp 108 14193
imp 16587 16588
all 16589
spec 125 17 3529
spec 16590 127 16591
spec 16583 127 16592
imp 15523 9522
imp 16573 16594
imp 16272 16595
imp 1451 16596
= 25 750
imp 16598 89
all 16599
imp 16600 89
imp 2431 16022
imp 16601 16602
imp 16333 16603
imp 2670 16604
all 16605
imp 2431 16312
imp 625 16607
imp 16376 16608
imp 4922 16609
all 16610
all 16611
imp 2431 614
imp 625 16613
imp 16407 16614
imp 610 16615
all 16616
all 16617
all 16618
spec 2406 450 3529
spec 16619 127 16620
spec 16612 112 16621
spec 16606 112 16622
spec 16597 17 16623
= 0 127
imp 16625 89
= 2 359
imp 16627 89
all 16628
imp 16629 89
spec 7678 127 7679
spec 97 127 3529
mp 16630 16631 16632
subst 191 0 127 3529 4788
mp 1446 3529 16634
intro 16635
mp 16626 16633 16636
mp 2230 16624 16637
mp 16018 16638 3529
mp 14687 16639 14708
mp 1616 16640 3529
mp 16532 16593 16641
= 127 127
imp 8324 16581
spec 110 127 3529
spec 16644 127 16645
refl 127
law 16647
mp 16643 16646 16648
mp 16573 16642 16649
mp 16532 16569 16650
mp 16515 16528 16651
mp 301 16511 16652
subst 4069 5 51 16653 3529
mp 2181 11840 16654
intro 16655
intro 16656
intro 16657
gen 16658
gen 16659
gen 16660
intro 16661
intro 16662
gen 16663
gen 16664
mp 2473 16113 16665
intro 16666
imp 2248 89
= 9495 51
imp 16669 89
all 16670
imp 16671 89
imp 16672 1328
= 1477 970
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 9522 16678
imp 16679 89
imp 16680 89
imp 11132 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 2230 16686
imp 10880 16687
imp 16688 89
imp 9699 16689
imp 16690 89
imp 16691 89
imp 16673 16692
imp 16693 89
= 113 127
imp 16695 89
all 16696
imp 16697 89
imp 1162 2265
all 16699
all 16700
imp 16701 1197
imp 16702 89
imp 16703 89
imp 466 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 2296
imp 16698 16713
imp 16694 16714
imp 2230 16715
imp 10880 16716
= 9500 51
imp 16718 89
all 16719
imp 16720 89
imp 16721 1446
imp 2902 11157
all 16723
all 16724
imp 16725 10634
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
= 4292 1163
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 16022 16741
imp 16742 89
imp 16743 89
imp 16736 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 1451 16749
imp 10891 16750
imp 16751 89
imp 1447 16752
imp 16753 89
imp 16754 89
imp 16722 16755
imp 16756 89
= 25 359
imp 16758 89
all 16759
imp 16760 89
imp 10971 9522
imp 16761 16762
imp 16757 16763
imp 1451 16764
imp 10891 16765
all 16766
= 451 902
imp 16768 89
all 16769
imp 16770 89
= 10045 51
imp 16772 89
all 16773
imp 16774 89
imp 16775 268
imp 11227 2281
imp 16777 89
imp 16778 89
imp 466 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
= 1415 1251
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16312 16792
imp 16793 89
imp 16794 89
imp 16787 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 2670 16800
imp 16771 16801
imp 16802 89
imp 7837 16803
imp 16804 89
imp 16805 89
imp 16776 16806
imp 16807 89
imp 895 11157
all 16809
all 16810
imp 16811 989
imp 16812 89
imp 16813 89
imp 466 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16822 16022
imp 625 16823
imp 16808 16824
imp 2670 16825
imp 16771 16826
all 16827
all 16828
= 451 935
imp 16830 89
all 16831
imp 16832 89
+ 935 1
= 16834 51
imp 16835 89
all 16836
imp 16837 89
imp 16838 268
* 5 2764
s 16840
+ 16841 1
= 16842 491
imp 16843 89
all 16844
imp 16845 89
+ 496 16840
= 127 16847
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 16846 16852
imp 16853 89
imp 485 16854
imp 1585 16855
all 16856
all 16857
imp 16858 2281
imp 16859 89
imp 16860 89
imp 466 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
= 1589 2250
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 2296 16874
imp 16875 89
imp 16876 89
imp 16869 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 610 16882
imp 16833 16883
imp 16884 89
imp 1506 16885
imp 16886 89
imp 16887 89
imp 16839 16888
imp 16889 89
imp 895 11224
all 16891
all 16892
imp 16893 989
imp 16894 89
imp 16895 89
imp 466 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 614
imp 625 16905
imp 16890 16906
imp 610 16907
imp 16833 16908
all 16909
all 16910
all 16911
spec 2394 127 3529
spec 16912 112 16913
spec 16829 17 16914
spec 16767 5 16915
spec 16717 1 16916
imp 16581 89
imp 16918 7741
spec 355 127 3529
spec 16919 51 16920
mp 16668 16921 3529
mp 2243 16917 16922
mp 610 16923 3529
mp 2317 16924 3529
mp 625 16925 3529
mp 1280 16926 3529
mp 614 3529 16927
intro 16928
imp 470 1266
all 16930
all 16931
imp 16932 1119
imp 16933 89
imp 16934 89
imp 466 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 470 2265
all 16944
all 16945
imp 16946 1119
imp 16947 89
imp 16948 89
imp 466 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16957 1131
spec 1133 127 3529
spec 16958 1 16959
imp 749 2265
all 16961
all 16962
= 358 8498
imp 16964 89
all 16965
imp 16966 89
+ 8503 127
= 17 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16967 16973
imp 16974 89
imp 16975 89
imp 16963 16976
imp 16977 89
imp 16978 89
imp 466 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
= 25 0
imp 16988 89
all 16989
imp 16990 89
spec 2396 5 3529
imp 16672 191
imp 10971 16681
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 2230 16998
imp 10880 16999
imp 17000 89
imp 7737 17001
imp 17002 89
imp 17003 89
imp 16993 17004
imp 17005 89
imp 17006 191
imp 16672 17007
imp 16721 191
= 380 1163
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 552 17014
imp 17015 89
imp 17016 89
imp 16822 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 301 17022
imp 10891 17023
imp 17024 89
imp 297 17025
imp 17026 89
imp 17027 89
imp 17009 17028
imp 17029 89
imp 17030 191
imp 16721 17031
all 17032
spec 2401 127 3529
spec 17033 112 17034
spec 17008 17 17035
mp 2248 17036 3529
mp 2317 17037 3529
subst 121 17 0 17038 3529
mp 16991 16992 17039
subst 16987 5 0 17040 3529
mp 16943 16960 17041
subst 1748 1 51 17042 4808
subst 2296 51 1 17043 3529
mp 614 3529 17044
intro 17045
mp 16668 16929 17046
intro 17047
dne 17048
intro 17049
intro 17050
intro 17051
intro 17052
gen 17053
gen 17054
gen 17055
gen 17056
gen 17057
mp 2407 16667 17058
intro 17059
mp 1954 3529 3529
intro 17061
intro 17062
mp 1989 3529 17063
intro 17064
dne 17065
mp 1953 17066 3529
intro 17067
intro 17068
gen 17069
gen 17070
gen 17071
mp 2402 17060 17072
intro 17073
spec 213 0 7673
mp 2138 17075 3529
mp 97 17076 7681
intro 17077
gen 17078
mp 2397 17074 17079
intro 17080
imp 17006 16998
imp 2230 17082
imp 10880 17083
imp 17030 17022
imp 301 17085
imp 10891 17086
all 17087
spec 1995 127 3529
spec 17088 112 17089
spec 17084 17 17090
mp 2243 17091 3529
mp 610 17092 3529
mp 2317 17093 3529
= 128 17
imp 17095 89
all 17096
imp 17097 89
imp 108 848
imp 17098 17099
all 17100
spec 125 5 3529
spec 17101 1 17102
spec 123 127 17103
imp 16701 1233
imp 17105 89
imp 17106 89
imp 466 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
= 128 359
imp 17116 89
all 17117
imp 17118 89
imp 1585 10957
all 17120
all 17121
imp 17122 1605
imp 17123 89
imp 17124 89
imp 466 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 11132 121
imp 17133 17134
imp 17119 17135
imp 2670 17136
= 2244 750
imp 17138 89
all 17139
imp 17140 89
imp 2936 11157
all 17142
all 17143
= 358 2942
imp 17145 89
all 17146
imp 17147 89
+ 2947 127
= 17 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17148 17154
imp 17155 89
imp 17156 89
imp 17144 17157
imp 17158 89
imp 17159 89
imp 466 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 16736 108
imp 17168 17169
imp 17141 17170
imp 4922 17171
all 17172
= 9495 112
imp 17174 89
all 17175
imp 17176 89
imp 2902 11224
all 17178
all 17179
= 358 2907
imp 17181 89
all 17182
imp 17183 89
+ 2912 127
= 17 17185
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
imp 17184 17190
imp 17191 89
imp 17192 89
imp 17180 17193
imp 17194 89
imp 17195 89
imp 466 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 11253
imp 17177 17205
imp 5068 17206
all 17207
all 17208
imp 16858 2207
imp 17210 89
imp 17211 89
imp 466 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 1162 16855
all 17221
all 17222
imp 17223 1197
imp 17224 89
imp 17225 89
imp 466 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 17234 108
imp 17220 17235
imp 132 17236
imp 5161 17237
all 17238
all 17239
all 17240
spec 2238 359 3529
spec 17241 17 17242
spec 17209 112 17243
spec 17173 5 17244
spec 17137 1 17245
spec 10976 359 10981
mp 1695 17247 10983
mp 10880 17248 3529
mp 1451 17246 17249
mp 16698 17250 3529
mp 17115 17251 3529
mp 2292 17252 3529
mp 108 17104 17253
mp 2296 17254 3529
intro 17255
mp 2300 3529 3529
intro 17257
intro 17258
mp 2302 3529 17259
intro 17260
dne 17261
mp 2300 17256 17262
intro 17263
mp 2296 3529 3529
intro 17265
intro 17266
mp 2302 3529 17267
intro 17268
dne 17269
mp 2296 17264 17270
intro 17271
mp 2303 3529 3529
intro 17273
intro 17274
mp 2305 3529 17275
intro 17276
dne 17277
mp 2303 17272 17278
intro 17279
mp 2292 3529 3529
intro 17281
intro 17282
mp 2305 3529 17283
intro 17284
dne 17285
mp 2292 17280 17286
intro 17287
mp 2306 17288 3529
mp 16761 3529 17289
intro 17290
gen 17291
mp 2308 17094 17292
intro 17293
dne 17294
intro 17295
intro 17296
intro 17297
intro 17298
intro 17299
gen 17300
gen 17301
gen 17302
gen 17303
gen 17304
mp 2395 17081 17305
intro 17306
all 282
imp 17308 89
= 1070 279
imp 17310 89
all 17311
imp 17312 89
= 147 385
imp 17314 89
all 17315
imp 17316 89
= 1507 5
imp 17318 89
all 17319
imp 17320 89
= 147 5
imp 17322 89
all 17323
imp 17324 89
imp 17321 17325
imp 17317 17326
+ 1289 1
= 17328 17
imp 17329 89
all 17330
imp 17331 89
= 17328 5
imp 17333 89
all 17334
imp 17335 89
imp 108 17336
imp 17332 17337
all 17338
spec 125 70 3529
spec 17339 69 17340
spec 17327 112 17341
= 113 112
imp 17343 89
all 17344
imp 17345 89
= 147 395
imp 17347 89
all 17348
imp 17349 89
imp 108 17350
imp 14687 17351
= 9366 7742
imp 17353 89
all 17354
imp 17355 89
imp 108 17356
imp 16573 17357
all 17358
= 4852 148
imp 17360 89
all 17361
imp 17362 89
imp 108 17363
imp 17177 17364
all 17365
all 17366
spec 157 17 3529
spec 17367 17 17368
spec 17359 1 17369
spec 17352 5 17370
spec 92 17 3529
mp 17346 17371 17372
mp 204 17373 3529
mp 17313 17342 17374
all 398
imp 17376 89
imp 11861 17377
imp 11924 89
all 17379
imp 17380 89
imp 301 17381
imp 17382 89
imp 297 17383
imp 17384 89
all 11922
imp 17386 89
imp 17385 17387
all 17388
spec 448 112 3529
spec 17389 17 17390
spec 17378 5 17391
mp 291 17392 3529
mp 17309 17375 17393
intro 17394
mp 2375 3529 17395
= 358 127
imp 17397 89
all 17398
imp 17399 89
spec 181 112 3529
= 358 148
imp 17402 89
all 17403
imp 17404 89
= 1589 146
imp 17406 89
all 17407
imp 17408 89
imp 17325 10649
imp 17409 17410
spec 14586 70 14587
spec 17411 112 17412
* 112 168
+ 17414 1
= 17415 148
imp 17416 89
all 17417
imp 17418 89
= 358 17414
imp 17420 89
all 17421
imp 17422 89
* 127 231
= 1589 17424
imp 17425 89
all 17426
imp 17427 89
+ 17424 1
= 17429 5
imp 17430 89
all 17431
imp 17432 89
imp 17433 10649
imp 17428 17434
spec 14586 2363 14587
spec 17435 70 17436
* 127 6
= 1589 17438
imp 17439 89
all 17440
imp 17441 89
imp 11861 17442
imp 610 17443
= 1477 2363
imp 17445 89
all 17446
imp 17447 89
imp 17385 17448
imp 301 17449
all 17450
spec 2371 112 3529
spec 17451 17 17452
spec 17444 5 17453
mp 274 17454 3529
mp 291 17455 3529
mp 17423 17437 17456
= 17429 395
imp 17458 89
all 17459
imp 17460 89
imp 10783 17461
imp 14687 17462
spec 17359 6 17369
spec 17463 1 17464
mp 17346 17465 17372
imp 204 89
spec 355 1 3529
spec 354 5 17468
mp 17467 17469 3529
mp 186 17466 17470
mp 17419 17457 17471
mp 17405 17413 17472
mp 2374 17473 3529
mp 17400 17401 17474
intro 17475
dne 17476
intro 17477
mp 2376 17396 17478
intro 17479
intro 17480
intro 17481
gen 17482
gen 17483
gen 17484
gen 17485
mp 2385 17307 17486
intro 17487
mp 302 3529 3529
intro 17489
intro 17490
mp 304 3529 17491
intro 17492
dne 17493
mp 301 17494 3529
+ 5 279
s 17496
+ 17497 1
= 17498 17414
imp 17499 89
all 17500
imp 17501 89
= 358 17497
imp 17503 89
all 17504
imp 17505 89
+ 17 385
s 17507
= 1589 17508
imp 17509 89
all 17510
imp 17511 89
+ 17508 1
= 17513 5
imp 17514 89
all 17515
imp 17516 89
imp 17517 10649
imp 17512 17518
+ 1 69
s 17520
spec 14586 17521 14587
spec 17519 2363 17522
= 231 17521
spec 14615 17521 14616
= 357 193
= 687 1
+ 1 2139
= 1 17496
= 17496 8
= 313 1209
spec 66 17 3529
spec 17531 5 17532
refl 17520
law 17534
subst 17530 69 2139 17533 17535
subst 17529 17520 17528 17536 17535
+ 2139 1
* 17 112
+ 17539 1
+ 1 17539
= 17540 17541
spec 15 2139 3529
spec 17542 1 17543
= 687 13
refl 254
law 17546
subst 17545 69 2139 17533 17547
subst 17527 17538 17528 17544 17548
subst 17527 17528 17520 17537 17549
= 1 687
subst 17551 254 112 3529 17547
subst 9737 254 17520 17550 17552
refl 231
law 17554
subst 17526 112 17520 17553 17555
mp 17524 17525 17556
mp 17506 17523 17557
+ 112 279
+ 17559 1
= 17560 17414
imp 17561 89
all 17562
imp 17563 89
= 17498 17559
imp 17565 89
all 17566
imp 17567 89
+ 127 385
= 17513 17569
imp 17570 89
all 17571
imp 17572 89
+ 17569 1
= 17574 5
imp 17575 89
all 17576
imp 17577 89
imp 17578 17517
imp 17573 17579
+ 112 1358
s 17581
+ 17582 1
= 17583 17
imp 17584 89
all 17585
imp 17586 89
= 17583 5
imp 17588 89
all 17589
imp 17590 89
imp 108 17591
imp 17587 17592
all 17593
+ 17 69
spec 125 17521 3529
spec 17594 17595 17596
spec 17580 2363 17597
= 280 279
imp 17599 89
all 17600
imp 17601 89
+ 127 5
= 17513 17603
imp 17604 89
all 17605
imp 17606 89
imp 17321 17607
imp 15917 17608
+ 112 17
s 17610
+ 17611 1
= 17612 717
imp 17613 89
all 17614
imp 17615 89
imp 108 17616
imp 384 17617
all 17618
spec 2361 1 3529
spec 2360 17 17620
spec 17619 69 17621
spec 17609 69 17622
mp 253 17623 3529
spec 92 69 3529
mp 17602 17624 17625
mp 17568 17598 17626
= 17595 2363
= 17559 1
imp 17629 17578
spec 110 17595 3529
spec 17630 2363 17631
+ 2139 17
= 1 17414
= 17414 1
* 17 10000
* 112 10039
= 17637 1
+ 17 2139
+ 1 112
= 113 17640
spec 15 17 3529
spec 17641 2139 17642
+ 11898 69
+ 11842 279
= 17645 1
= 17559 113
refl 17595
law 17648
subst 17647 69 2139 17533 17649
+ 1 279
= 17645 17651
refl 17644
law 17653
subst 17652 11898 17 12002 17654
subst 17646 17595 17639 17650 17655
spec 16182 5 16188
subst 17638 17644 17639 17656 17657
subst 17638 17639 17633 17643 17658
= 17414 313
refl 2363
law 17661
subst 17660 6 10000 10075 17662
subst 17635 17636 17633 17659 17663
subst 17634 2363 17633 17664 17662
subst 17629 17639 17633 17643 17650
subst 17629 17633 2363 17665 17666
mp 17628 17632 17667
mp 17564 17627 17668
mp 17502 17558 17669
intro 17670
mp 255 3529 3529
intro 17672
intro 17673
mp 257 3529 17674
intro 17675
dne 17676
mp 255 17671 17677
intro 17678
mp 253 3529 3529
intro 17680
intro 17681
mp 257 3529 17682
intro 17683
dne 17684
mp 253 17679 17685
intro 17686
mp 258 17687 3529
mp 17423 3529 17688
intro 17689
gen 17690
mp 260 17495 17691
intro 17692
dne 17693
intro 17694
intro 17695
gen 17696
gen 17697
gen 17698
mp 2372 17488 17699
intro 17700
+ 357 17
+ 17702 1
= 17703 135
imp 17704 89
all 17705
imp 17706 89
= 2352 17702
imp 17708 89
all 17709
imp 17710 89
+ 359 112
s 17712
+ 17713 1
+ 360 112
= 17714 17715
imp 17716 89
all 17717
imp 17718 89
+ 17715 1
= 17720 5
imp 17721 89
all 17722
imp 17723 89
= 17714 5
imp 17725 89
all 17726
imp 17727 89
imp 17724 17728
imp 17719 17729
+ 1293 1
= 17731 17
imp 17732 89
all 17733
imp 17734 89
= 17731 5
imp 17736 89
all 17737
imp 17738 89
imp 108 17739
imp 17735 17740
all 17741
+ 231 5
s 135
spec 125 17744 3529
spec 17742 17743 17745
spec 17730 25 17746
= 17744 17743
= 2351 1
imp 17749 17728
spec 110 17744 3529
spec 17750 17743 17751
= 1 17702
s 128
= 358 17754
spec 11 112 3529
spec 17755 5 17756
refl 17743
law 17758
subst 17753 17743 17744 17757 17759
mp 17748 17752 17760
mp 17711 17747 17761
= 17720 17603
imp 17763 89
all 17764
imp 17765 89
imp 121 17766
imp 10592 17767
+ 1001 17
+ 17769 1
= 17770 717
imp 17771 89
all 17772
imp 17773 89
imp 108 17774
imp 3095 17775
all 17776
+ 9977 1
= 17778 135
imp 17779 89
all 17780
imp 17781 89
imp 108 17782
imp 10601 17783
all 17784
all 17785
spec 144 231 3529
spec 17786 17 17787
spec 17777 5 17788
spec 17768 1 17789
mp 430 17790 3529
mp 108 17791 3529
mp 17707 17762 17792
intro 17793
intro 17794
gen 17795
gen 17796
gen 17797
gen 17798
mp 2362 17701 17799
intro 17800
imp 614 89
spec 354 112 17468
= 380 112
imp 17804 89
all 17805
imp 17806 89
spec 181 17 3529
imp 121 2325
imp 430 17809
= 1589 17
imp 17811 89
all 17812
imp 17813 89
imp 108 10649
imp 17814 17815
all 17816
spec 125 168 3529
spec 17817 5 17818
spec 17810 17 17819
mp 2321 17820 3529
imp 2296 16698
imp 16712 17822
imp 16694 17823
imp 10880 17824
imp 9522 16761
imp 10971 17826
imp 16757 17827
imp 10891 17828
all 17829
imp 16022 625
imp 16822 17831
imp 16808 17832
imp 16771 17833
all 17834
all 17835
imp 16904 2336
imp 16890 17837
imp 16833 17838
all 17839
all 17840
all 17841
spec 2343 127 3529
spec 17842 112 17843
spec 17836 17 17844
spec 17830 5 17845
spec 17825 1 17846
mp 2243 17847 3529
mp 2317 17848 3529
mp 1280 17849 3529
mp 614 17850 3529
mp 625 17821 17851
mp 17807 17808 17852
intro 17853
mp 17802 17803 17854
intro 17855
intro 17856
intro 17857
intro 17858
gen 17859
gen 17860
gen 17861
gen 17862
gen 17863
mp 2350 17801 17864
intro 17865
imp 2321 89
imp 2325 89
imp 17868 614
spec 1999 17 3529
spec 17869 5 17870
spec 14586 1 14587
spec 17816 112 17872
imp 16712 10649
imp 430 17874
imp 16694 17875
imp 2230 17876
imp 10880 17877
imp 10971 9517
imp 17814 17879
imp 16757 17880
imp 1451 17881
imp 10891 17882
all 17883
imp 16822 9509
imp 2321 17885
imp 16808 17886
imp 2670 17887
imp 16771 17888
all 17889
all 17890
imp 16904 2325
imp 2321 17892
imp 16890 17893
imp 610 17894
imp 16833 17895
all 17896
all 17897
all 17898
spec 2334 127 3529
spec 17899 112 17900
spec 17891 17 17901
spec 17884 5 17902
spec 17878 1 17903
mp 2243 17904 3529
spec 10979 1 10980
spec 10978 112 17906
imp 16712 223
spec 10973 5 10986
spec 17908 1 17909
mp 1280 17910 3529
mp 223 17907 17911
mp 614 17912 3529
mp 610 17905 17913
mp 2317 17914 3529
mp 2321 17915 3529
mp 1280 17916 3529
mp 2325 17873 17917
mp 614 17918 3529
mp 17400 17401 17919
intro 17920
mp 17867 17871 17921
intro 17922
intro 17923
intro 17924
intro 17925
gen 17926
gen 17927
gen 17928
gen 17929
gen 17930
mp 2344 17866 17931
intro 17932
+ 1088 1
= 17934 17
imp 17935 89
all 17936
imp 17937 89
* 17 757
= 1477 17939
imp 17940 89
all 17941
imp 17942 89
+ 17939 1
= 17944 5
imp 17945 89
all 17946
imp 17947 89
imp 17948 9517
imp 17943 17949
spec 16154 4423 16155
spec 17950 5 17951
mp 2300 17952 3529
imp 11007 2265
all 17954
all 17955
= 11269 11016
imp 17957 89
all 17958
imp 17959 89
+ 11021 11267
= 17 17961
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
imp 17960 17966
imp 17967 89
imp 17968 89
imp 17956 17969
imp 17970 89
imp 17971 89
imp 466 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 11045 10957
all 17981
all 17982
* 127 935
s 17984
+ 17985 1
= 17986 11054
imp 17987 89
all 17988
imp 17989 89
+ 11059 17984
= 17 17991
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 17990 17996
imp 17997 89
imp 17998 89
imp 17983 17999
imp 18000 89
imp 18001 89
imp 466 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
all 18008
imp 18009 89
imp 17122 2281
imp 18011 89
imp 18012 89
imp 466 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 17948
imp 18010 18022
imp 10592 18023
imp 2670 18024
imp 11087 11157
all 18026
all 18027
imp 18028 11107
imp 18029 89
imp 18030 89
imp 466 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 17144 10929
imp 18040 89
imp 18041 89
imp 466 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 108
imp 18039 18051
imp 3095 18052
imp 4922 18053
all 18054
imp 11141 11224
all 18056
all 18057
imp 18058 11177
imp 18059 89
imp 18060 89
imp 466 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 11253
imp 10601 18070
imp 5068 18071
all 18072
all 18073
spec 17241 231 17242
spec 18074 17 18075
spec 18055 4423 18076
spec 18025 5 18077
mp 1451 18078 17249
mp 430 18079 3529
= 11300 11054
imp 18081 89
all 18082
imp 18083 89
+ 11059 11298
= 17 18085
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
imp 18084 18090
imp 18091 89
imp 18092 89
imp 17983 18093
imp 18094 89
imp 18095 89
imp 466 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 11132 18104
imp 1005 11157
all 18106
all 18107
* 112 1416
s 18109
+ 18110 1
= 18111 1014
imp 18112 89
all 18113
imp 18114 89
+ 1019 18109
= 17 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18115 18121
imp 18122 89
imp 18123 89
imp 18108 18124
imp 18125 89
imp 18126 89
imp 466 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
imp 16822 18135
all 18136
spec 1042 359 3529
spec 18137 112 18138
spec 18105 1 18139
mp 2292 18140 3529
mp 17980 18080 18141
mp 17115 18142 3529
mp 17938 17953 18143
intro 18144
mp 2300 18145 17262
intro 18146
mp 2296 18147 17270
intro 18148
mp 2303 18149 17278
intro 18150
mp 2292 18151 17286
intro 18152
mp 2306 18153 3529
mp 17814 3529 18154
intro 18155
gen 18156
mp 2308 17094 18157
intro 18158
dne 18159
intro 18160
intro 18161
intro 18162
intro 18163
intro 18164
gen 18165
gen 18166
gen 18167
gen 18168
gen 18169
mp 2335 17933 18170
intro 18171
= 313 5
imp 18173 89
all 18174
imp 18175 89
imp 192 121
imp 18176 18177
spec 2190 5 3529
spec 18178 1 18179
= 2244 127
imp 18181 89
all 18182
imp 18183 89
imp 10916 2956
imp 18185 89
imp 18186 89
imp 466 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 2292 18176
imp 18195 18196
imp 18184 18197
imp 2902 10957
all 18199
all 18200
imp 18201 17193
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
imp 11132 2187
imp 18212 18213
imp 9499 18214
all 18215
= 9500 112
imp 18217 89
all 18218
imp 18219 89
imp 1473 11157
all 18221
all 18222
imp 18223 11953
imp 18224 89
imp 18225 89
imp 466 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 11202 2187
imp 18234 18235
imp 18220 18236
all 18237
all 18238
imp 11252 2187
imp 11238 18240
imp 132 18241
all 18242
all 18243
all 18244
spec 2225 127 3529
spec 18245 112 18246
spec 18239 17 18247
spec 18216 5 18248
spec 18198 1 18249
mp 132 18250 3529
mp 2218 18251 3529
mp 2023 18252 3529
mp 2187 18180 18253
spec 11667 1 11668
imp 2292 223
mp 2230 10974 3529
spec 10973 17 18257
spec 18256 1 18258
mp 2023 18259 3529
mp 223 18255 18260
mp 2531 18261 7692
intro 18262
mp 192 18254 18263
intro 18264
intro 18265
intro 18266
intro 18267
gen 18268
gen 18269
gen 18270
gen 18271
gen 18272
mp 2239 18172 18273
intro 18274
imp 10971 89
all 18276
imp 16822 89
all 18278
imp 18279 89
spec 1047 359 3529
spec 18280 1 18281
= 10335 112
imp 18283 89
all 18284
imp 18285 89
= 10343 5
imp 18287 89
all 18288
imp 18289 89
imp 11121 2956
imp 18291 89
imp 18292 89
imp 466 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
s 10844
+ 18302 1
= 18303 2942
imp 18304 89
all 18305
imp 18306 89
+ 2947 10844
= 17 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18307 18313
imp 18314 89
imp 18315 89
imp 11121 18316
imp 18317 89
imp 18318 89
imp 466 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
s 2703
+ 18328 1
= 18329 2907
imp 18330 89
all 18331
imp 18332 89
+ 2912 2703
= 17 18334
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
imp 18333 18339
imp 18340 89
imp 18341 89
imp 16725 18342
imp 18343 89
imp 18344 89
imp 466 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
= 395 1
imp 16736 18354
imp 18353 18355
imp 1473 11224
all 18357
all 18358
imp 18359 11953
imp 18360 89
imp 18361 89
imp 466 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18359 10690
imp 18371 89
imp 18372 89
imp 466 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18381 104
imp 18370 18382
all 18383
imp 17223 1233
imp 18385 89
imp 18386 89
imp 466 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 17234 104
imp 18395 18396
all 18397
all 18398
spec 1249 750 3529
spec 18399 127 18400
spec 18384 313 18401
spec 18356 17 18402
imp 749 11157
all 18404
all 18405
= 18329 8498
imp 18407 89
all 18408
imp 18409 89
+ 8503 2703
= 17 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18410 18416
imp 18417 89
imp 18418 89
imp 18406 18419
imp 18420 89
imp 18421 89
imp 466 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
+ 1469 757
= 169 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 11157
all 18436
all 18437
s 2541
+ 18439 1
+ 935 359
s 18441
* 18442 5
s 18443
= 18440 18444
imp 18445 89
all 18446
imp 18447 89
* 1 18444
+ 18449 2541
= 17 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18448 18455
imp 18456 89
imp 18457 89
imp 18438 18458
imp 18459 89
imp 18460 89
imp 466 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
imp 11202 18469
+ 1390 750
= 169 18471
imp 18472 89
all 18473
imp 18474 89
imp 18475 11224
all 18476
all 18477
+ 1416 127
s 18479
* 18480 5
s 18481
= 10155 18482
imp 18483 89
all 18484
imp 18485 89
* 1 18482
+ 18487 2583
= 17 18488
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 18486 18493
imp 18494 89
imp 18495 89
imp 18478 18496
imp 18497 89
imp 18498 89
imp 466 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 16904 18507
all 18508
imp 18201 2921
imp 18510 89
imp 18511 89
imp 466 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18223 10690
imp 18521 89
imp 18522 89
imp 466 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
imp 895 16855
all 18532
all 18533
imp 18534 989
imp 18535 89
imp 18536 89
imp 466 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
imp 18542 89
all 18543
imp 18544 89
imp 10190 16855
all 18546
all 18547
= 1291 10199
imp 18549 89
all 18550
imp 18551 89
+ 10204 1289
= 17 18553
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18552 18558
imp 18559 89
imp 18560 89
imp 18548 18561
imp 18562 89
imp 18563 89
imp 466 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18545 18572
all 18573
all 18574
imp 18531 18575
* 5 1639
s 18577
+ 18578 1
= 18579 491
imp 18580 89
all 18581
imp 18582 89
+ 496 18577
= 127 18584
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 18583 18589
imp 18590 89
imp 485 18591
imp 895 18592
all 18593
all 18594
imp 18595 989
imp 18596 89
imp 18597 89
imp 466 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 1285 18592
all 18607
all 18608
imp 18609 1309
imp 18610 89
imp 18611 89
imp 466 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
imp 18606 18620
all 18621
all 18622
imp 16904 18623
all 18624
spec 1326 750 3529
spec 18625 359 18626
spec 18576 112 18627
mp 18520 18628 3529
spec 18509 5 18629
spec 18470 1 18630
mp 10971 18631 3529
subst 18430 717 127 3529 18632
mp 18327 18403 18633
mp 18301 18634 3529
= 313 313
= 10335 395
imp 18637 89
spec 18638 1 3529
refl 313
law 18640
mp 18636 18639 18641
intro 18642
subst 18290 313 17 18635 18643
mp 18286 3529 18644
intro 18645
gen 18646
mp 18277 18282 18647
intro 18648
dne 18649
mp 533 3529 18650
intro 18651
gen 18652
mp 131 3529 18653
intro 18654
dne 18655
intro 18656
intro 18657
intro 18658
gen 18659
gen 18660
gen 18661
gen 18662
gen 18663
mp 2226 18275 18664
intro 18665
all 1342
imp 18667 89
= 113 148
imp 18669 89
all 18670
imp 18671 89
= 128 146
imp 18673 89
all 18674
imp 18675 89
imp 17325 848
imp 18676 18677
spec 16590 70 16591
spec 18678 5 18679
= 128 395
imp 18681 89
all 18682
imp 18683 89
imp 223 18684
spec 547 17 3529
spec 18685 1 18686
mp 223 18687 7686
mp 18672 18680 18688
= 148 1
imp 18690 17325
spec 110 70 3529
spec 18691 5 18692
mp 2184 18693 3529
mp 18668 18689 18694
intro 18695
= 148 313
refl 70
law 18698
subst 18697 1 0 3529 18699
subst 18690 11443 0 11485 18700
= 1 148
subst 18702 70 5 3529 18699
subst 402 70 0 18701 18703
mp 269 3529 18704
intro 18705
mp 192 18696 18706
mp 117 3529 18707
intro 18708
gen 18709
mp 2186 3529 18710
intro 18711
dne 18712
intro 18713
intro 18714
gen 18715
gen 18716
mp 2191 18666 18717
intro 18718
= 51 51
imp 1689 18720
+ 1700 51
= 18722 51
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 2417 18727
imp 18728 89
imp 1695 18729
imp 18730 89
imp 18721 18731
imp 18732 89
imp 1689 2776
= 2740 51
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 2739 18739
imp 18740 89
imp 1695 18741
imp 18742 89
imp 18734 18743
imp 18744 89
imp 2181 104
imp 18745 18746
all 18747
imp 268 2776
= 1051 51
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
imp 952 18754
imp 18755 89
imp 274 18756
imp 18757 89
imp 18749 18758
imp 18759 89
imp 268 1131
= 314 51
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 253 18766
imp 18767 89
imp 274 18768
imp 18769 89
imp 18761 18770
imp 18771 89
imp 18772 104
imp 18760 18773
all 18774
all 18775
spec 1067 51 3529
spec 18776 450 18777
spec 18748 1 18778
spec 18747 51 18779
mp 2181 18780 3529
* 450 0
+ 18782 51
= 18783 51
imp 18784 89
imp 2417 18785
imp 18786 89
+ 18782 1
= 18788 51
imp 18789 89
imp 1753 18790
imp 18791 89
imp 18792 2181
= 10481 51
imp 18794 89
imp 1753 18795
imp 18796 89
imp 18797 2181
all 18798
= 254 51
imp 18800 89
imp 253 18801
imp 18802 89
imp 18803 18772
all 18804
all 18805
spec 329 51 3529
spec 18806 450 18807
spec 18799 0 18808
spec 18793 51 18809
= 451 6
imp 18811 89
all 18812
imp 18813 89
imp 223 18814
spec 175 51 3529
spec 18815 51 18816
spec 92 51 3529
mp 3509 18817 18818
mp 2417 3529 18819
= 18783 1
+ 0 51
spec 3 51 3529
+ 1 51
= 18783 18824
= 18782 1
* 10370 0
mul0 10370
law 18828
* 1 0
= 18782 18830
refl 18782
law 18832
subst 18831 450 10370 10413 18833
subst 18826 18827 0 18829 18834
refl 18783
law 18836
subst 18825 18782 0 18835 18837
subst 18821 18822 51 18823 18838
mp 18784 18820 18839
intro 18840
mp 18787 18810 18841
mp 18733 18781 18842
intro 18843
gen 18844
mp 2183 18719 18845
intro 18846
imp 1899 89
spec 198 1 3529
mp 192 18849 3529
imp 2008 191
imp 1280 2031
imp 18852 89
imp 18853 89
all 18854
imp 18855 89
imp 274 18856
imp 2004 18857
imp 18858 89
imp 1069 18859
imp 18860 89
imp 18861 89
imp 18851 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 2248 191
imp 895 2265
all 18869
all 18870
imp 18871 989
imp 18872 89
imp 18873 89
imp 466 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
= 380 1088
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
imp 552 18887
imp 18888 89
imp 18889 89
imp 18882 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 301 18895
imp 2243 18896
imp 18897 89
imp 297 18898
imp 18899 89
imp 18900 89
imp 18868 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
subst 331 5 193 3529 11624
= 2097 1088
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 2095 18912
imp 18913 89
imp 18914 89
imp 18882 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 2091 18920
imp 2243 18921
imp 18922 89
imp 2087 18923
imp 18924 89
imp 18925 89
imp 18868 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
spec 2123 17 3529
imp 1953 89
imp 848 89
imp 18934 278
spec 355 17 3529
spec 18935 51 18936
mp 18933 18937 3529
mp 1949 18932 18938
spec 18931 1 18939
subst 18906 193 5 18907 18940
mp 18867 3529 18941
intro 18942
gen 18943
mp 196 18850 18944
intro 18945
dne 18946
mp 2167 3529 18947
intro 18948
spec 2165 0 3529
imp 1953 1900
imp 470 1178
all 18952
all 18953
imp 18954 1119
imp 18955 89
imp 18956 89
imp 466 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18965 2063
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 223 18970
imp 1949 18971
imp 18972 89
imp 1902 18973
imp 18974 89
imp 18975 89
imp 18951 18976
imp 18977 89
spec 2160 5 3529
subst 18978 0 1 7692 18979
mp 1942 18950 18980
intro 18981
mp 2167 3529 18982
intro 18983
mp 192 18949 18984
intro 18985
dne 18986
mp 2167 3529 18987
intro 18988
imp 1953 18978
spec 2163 5 3529
spec 18990 1 18991
mp 1899 18992 3529
mp 1942 18950 18993
intro 18994
mp 2167 3529 18995
intro 18996
mp 18848 18989 18997
intro 18998
dne 18999
gen 19000
gen 19001
mp 2169 18847 19002
intro 19003
mp 1901 3529 15843
mp 1902 3529 15843
spec 181 51 3529
imp 121 2085
imp 1949 19008
imp 108 2085
imp 1906 19010
all 19011
spec 125 450 3529
spec 19012 5 19013
spec 19009 51 19014
mp 1906 19015 3529
mp 1899 19016 3529
mp 2412 19007 19017
intro 19018
dne 19019
intro 19020
intro 19021
mp 1936 19006 19022
intro 19023
mp 1939 19005 19024
intro 19025
intro 19026
gen 19027
gen 19028
mp 2164 19004 19029
intro 19030
mp 2129 3529 15843
mp 2130 3529 15843
spec 181 0 3529
= 2 0
imp 19035 89
all 19036
imp 19037 89
imp 97 223
imp 2134 19039
spec 10979 0 10980
spec 19040 0 19041
mp 2134 19042 3529
spec 92 0 3529
mp 19038 19043 19044
mp 2134 19034 19045
intro 19046
dne 19047
intro 19048
intro 19049
mp 2154 19033 19050
intro 19051
mp 2157 19032 19052
intro 19053
gen 19054
mp 2161 19031 19055
intro 19056
s 6
= 19058 0
imp 19059 191
= 219 489
imp 19061 89
all 19062
imp 19063 89
= 8 2096
imp 19065 89
all 19066
imp 19067 89
s 2096
+ 19069 1
= 19070 1969
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 19068 19075
imp 19076 89
imp 19077 89
imp 1968 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 19064 19083
imp 1949 19084
imp 19085 89
imp 19060 19086
imp 19087 89
imp 19088 89
imp 1954 19089
imp 19090 89
imp 19091 89
all 19092
imp 19093 89
imp 2121 19094
all 19095
imp 1899 191
= 451 1921
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 2128 19102
imp 19103 89
imp 19104 89
imp 1000 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 3509 19110
imp 1906 19111
imp 19112 89
imp 3505 19113
imp 19114 89
imp 19115 89
imp 19097 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
ind 2121
imp 3504 1900
= 451 2139
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 2128 19128
imp 19129 89
imp 19130 89
imp 1130 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 3509 19136
imp 2085 19137
imp 19138 89
imp 19123 19139
imp 19140 89
imp 19141 89
imp 2129 19142
imp 19143 89
spec 19119 0 3529
spec 1944 1 3529
spec 1943 51 19146
mp 2085 19147 3529
mp 19144 19145 19148
intro 19149
mp 19121 19122 19150
= 489 0
imp 19152 191
= 219 2096
imp 19154 89
all 19155
imp 19156 89
= 8 1012
imp 19158 89
all 19159
imp 19160 89
s 1012
+ 19162 1
= 19163 486
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19161 19168
imp 19169 89
imp 19170 89
imp 1280 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
imp 19157 19176
imp 2004 19177
imp 19178 89
imp 19153 19179
imp 19180 89
imp 19181 89
imp 18851 19182
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
= 219 231
imp 19188 89
all 19189
imp 19190 89
= 168 0
imp 19192 191
= 8 357
imp 19194 89
all 19195
imp 19196 89
+ 1012 1
= 19198 486
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
imp 19197 19203
imp 19204 89
imp 19205 89
imp 1280 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 19191 19211
imp 2004 19212
imp 19213 89
imp 19193 19214
imp 19215 89
imp 19216 89
imp 18851 19217
imp 19218 89
imp 19219 19211
imp 19191 19220
imp 2004 19221
imp 18903 18895
imp 301 19223
imp 2243 19224
all 19225
spec 1995 17 3529
spec 19226 6 19227
spec 19222 1 19228
mp 1949 19229 3529
spec 229 5 3529
mp 2091 19230 19231
mp 2118 19232 3529
= 2096 0
imp 19234 191
= 219 1012
imp 19236 89
all 19237
imp 19238 89
= 8 10118
imp 19240 89
all 19241
imp 19242 89
s 10118
+ 19244 1
= 19245 1088
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
imp 19243 19250
imp 19251 89
imp 19252 89
imp 18882 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19239 19258
imp 2243 19259
imp 19260 89
imp 19235 19261
imp 19262 89
imp 19263 89
imp 18868 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
imp 2008 2086
imp 19152 2086
imp 10114 1266
all 19272
all 19273
imp 19274 10134
imp 19275 89
imp 19276 89
imp 466 19277
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 19171
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19157 19290
imp 2004 19291
imp 19292 89
imp 19271 19293
imp 19294 89
imp 19295 89
imp 19270 19296
imp 19297 89
spec 19267 6 3529
imp 2248 19192
imp 191 19192
= 380 11016
imp 19302 89
all 19303
imp 19304 89
+ 11021 112
= 17 19306
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
imp 19305 19311
imp 19312 89
imp 19313 89
imp 17956 19314
imp 19315 89
imp 19316 89
imp 466 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
= 169 1088
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 204 19330
imp 19331 89
imp 19332 89
imp 19325 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 223 19338
imp 2243 19339
imp 19340 89
imp 19301 19341
imp 19342 89
imp 19343 89
imp 19300 19344
imp 19345 89
+ 1969 1
= 19347 2096
imp 19348 89
all 19349
imp 19350 89
= 8 10760
imp 19352 89
all 19353
imp 19354 89
= 1969 1
imp 19355 19356
imp 10765 19357
spec 214 1209 3529
spec 19358 489 19359
= 19163 5
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
imp 19365 19161
spec 1999 489 3529
spec 19366 1209 19367
mp 19075 19368 3529
mp 19351 19360 19369
mp 2101 19370 3529
imp 1005 1178
all 19372
all 19373
s 10770
+ 19375 1
= 19376 1014
imp 19377 89
all 19378
imp 19379 89
+ 1019 10770
= 17 19381
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
imp 19380 19386
imp 19387 89
imp 19388 89
imp 19374 19389
imp 19390 89
imp 19391 89
imp 466 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
imp 19285 19346
imp 2243 19401
imp 16672 269
imp 1162 10957
all 19404
all 19405
imp 19406 1197
imp 19407 89
imp 19408 89
imp 466 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
= 169 970
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 204 19422
imp 19423 89
imp 19424 89
imp 19417 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 223 19430
imp 10880 19431
imp 19432 89
imp 2055 19433
imp 19434 89
imp 19435 89
imp 19403 19436
imp 19437 89
imp 18882 19438
imp 10880 19439
all 19440
spec 2080 112 3529
spec 19441 6 19442
spec 19402 1209 19443
mp 2004 19444 3529
* 112 757
s 19446
+ 19447 1
= 19448 10120
imp 19449 89
all 19450
imp 19451 89
+ 10125 19446
= 17 19453
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 19452 19458
imp 19459 89
imp 19460 89
imp 19274 19461
imp 19462 89
imp 19463 89
imp 466 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 2023 19472
imp 1005 2265
all 19474
all 19475
= 11269 1014
imp 19477 89
all 19478
imp 19479 89
+ 1019 11267
= 17 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19480 19486
imp 19487 89
imp 19488 89
imp 19476 19489
imp 19490 89
imp 19491 89
imp 466 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
imp 18882 19500
all 19501
spec 1042 112 3529
spec 19502 5 19503
spec 19473 1 19504
mp 1968 19505 3529
mp 19400 19445 19506
subst 19346 1209 489 19371 19507
mp 19298 19299 19508
intro 19509
mp 19269 3529 19510
intro 19511
imp 19152 269
imp 2023 19171
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19157 19518
imp 2004 19519
imp 19520 89
imp 19513 19521
imp 19522 89
imp 19523 89
imp 2009 19524
imp 19525 89
spec 19267 5 3529
imp 19234 268
imp 2292 19253
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19239 19533
imp 2243 19534
imp 19535 89
imp 19528 19536
imp 19537 89
imp 19538 89
imp 2249 19539
imp 19540 89
imp 19167 19541
imp 19161 19542
imp 2023 19543
imp 19239 19544
imp 2243 19545
= 219 10118
imp 19547 89
all 19548
imp 19549 89
= 1012 0
imp 19551 269
= 8 11014
imp 19553 89
all 19554
imp 19555 89
s 11014
+ 19557 1
= 19558 970
imp 19559 89
all 19560
imp 19561 89
imp 19562 89
imp 19556 19563
imp 19564 89
imp 19565 89
imp 19417 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19550 19571
imp 10880 19572
imp 19573 89
imp 19552 19574
imp 19575 89
imp 19576 89
imp 19403 19577
imp 19578 89
imp 19249 19579
imp 19243 19580
imp 18882 19581
imp 19550 19582
imp 10880 19583
all 19584
= 380 970
imp 19586 89
all 19587
imp 19588 89
imp 16721 269
= 358 1163
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 614 19595
imp 19596 89
imp 19597 89
imp 11202 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 274 19603
imp 10891 19604
imp 19605 89
imp 270 19606
imp 19607 89
imp 19608 89
imp 19590 19609
imp 19610 89
imp 19589 19611
imp 552 19612
imp 10971 19613
imp 274 19614
imp 10891 19615
all 19616
all 19617
spec 2052 112 3529
spec 19618 489 19619
spec 19585 5 19620
spec 19546 1 19621
mp 2004 19622 3529
spec 229 168 3529
mp 19157 19623 19624
mp 1968 19625 3529
= 380 2096
imp 19627 89
all 19628
imp 19629 89
= 25 357
imp 19631 89
all 19632
imp 19633 89
imp 2325 108
imp 19634 19635
spec 125 1 3529
spec 124 168 19637
spec 19636 489 19638
mp 2095 19639 3529
spec 102 168 3529
mp 19630 19640 19641
mp 19068 19626 19642
mp 19074 19643 3529
mp 19526 19527 19644
intro 19645
mp 19269 3529 19646
intro 19647
mp 19075 19512 19648
intro 19649
dne 19650
intro 19651
mp 2101 3529 3529
intro 19653
intro 19654
mp 2103 3529 19655
intro 19656
dne 19657
mp 2101 19652 19658
intro 19659
mp 2095 3529 3529
intro 19661
intro 19662
mp 2103 3529 19663
intro 19664
dne 19665
mp 2095 19660 19666
intro 19667
mp 2104 3529 3529
intro 19669
intro 19670
mp 2106 3529 19671
intro 19672
dne 19673
mp 2104 19668 19674
intro 19675
mp 1968 3529 3529
intro 19677
intro 19678
mp 2106 3529 19679
intro 19680
dne 19681
mp 1968 19676 19682
intro 19683
mp 2107 19684 3529
mp 19269 3529 19685
intro 19686
gen 19687
mp 2109 19233 19688
intro 19689
dne 19690
mp 19187 3529 19691
intro 19692
gen 19693
mp 2120 3529 19694
intro 19695
dne 19696
intro 19697
gen 19698
mp 19096 19151 19699
intro 19700
gen 19701
mp 2124 19057 19702
intro 19703
= 7 1921
imp 19705 89
all 19706
imp 19707 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 19711 89
imp 19712 89
imp 466 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
= 380 486
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 552 19726
imp 19727 89
imp 19728 89
imp 19721 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 301 19734
imp 2004 19735
imp 19736 89
imp 19710 19737
imp 19738 89
imp 19739 89
imp 19709 19740
imp 19741 89
imp 2059 19742
imp 204 19743
imp 1208 19744
imp 301 19745
imp 2004 19746
imp 2248 269
= 358 1088
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
imp 614 19753
imp 19754 89
imp 19755 89
imp 16712 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 274 19761
imp 2243 19762
imp 19763 89
imp 270 19764
imp 19765 89
imp 19766 89
imp 19748 19767
imp 19768 89
imp 19725 19769
imp 552 19770
imp 1280 19771
imp 274 19772
imp 2243 19773
all 19774
= 358 970
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 614 19780
imp 19781 89
imp 19782 89
imp 19417 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 274 19788
imp 10880 19789
imp 19790 89
imp 270 19791
imp 19792 89
imp 19793 89
imp 19403 19794
imp 19795 89
imp 18886 19796
imp 552 19797
imp 18882 19798
imp 274 19799
imp 10880 19800
all 19801
all 19802
spec 2052 17 3529
spec 19803 1 19804
spec 19775 5 19805
spec 19747 1 19806
mp 1949 19807 3529
imp 1208 223
imp 1280 223
all 19810
spec 1388 17 3529
spec 10976 17 10981
mp 1695 19813 10983
mp 1949 19814 3529
mp 274 19812 19815
spec 19811 5 19816
spec 19809 1 19817
mp 1000 19818 3529
mp 223 19808 19819
mp 1000 19820 3529
spec 92 1 3529
mp 92 19821 19822
+ 453 1
= 19824 1921
imp 19825 89
all 19826
imp 19827 89
= 7 453
imp 19829 89
all 19830
imp 19831 89
= 10797 5
imp 19833 89
all 19834
imp 19835 89
imp 19836 186
imp 10805 19837
s 55
spec 14388 19839 14389
spec 19838 3361 19840
= 193 19839
= 6 1
imp 19843 186
spec 110 193 3529
spec 19844 19839 19845
= 1 453
= 453 1
spec 15 1 3529
spec 14 51 19849
= 1 10055
= 10055 1
s 4276
= 10062 193
add0 1
law 19855
refl 19853
law 19857
subst 19854 4276 1 19856 19858
addS 1 0
law 19860
subst 19852 19853 193 19859 19861
refl 18824
law 19863
subst 19851 18824 193 19862 19864
= 453 193
refl 19839
law 19867
subst 19866 55 1 10451 19868
subst 19848 193 18824 19865 19869
subst 19848 18824 219 19850 19870
subst 19847 19839 219 19871 19868
subst 19843 18824 219 19850 19865
subst 19843 219 19839 19872 19873
mp 19842 19846 19874
mp 19832 19841 19875
= 1070 1921
imp 19877 89
all 19878
imp 19879 89
= 19824 148
imp 19881 89
all 19882
imp 19883 89
= 10797 146
imp 19885 89
all 19886
imp 19887 89
imp 17325 19836
imp 19888 19889
= 10811 17
imp 19891 89
all 19892
imp 19893 89
imp 108 10815
imp 19894 19895
all 19896
spec 125 19839 3529
spec 19897 70 19898
spec 19890 3361 19899
= 10797 395
imp 19901 89
all 19902
imp 19903 89
imp 108 19904
imp 301 19905
imp 2004 19906
= 10797 7742
imp 19908 89
all 19909
imp 19910 89
imp 108 19911
imp 301 19912
imp 2243 19913
all 19914
spec 10908 17 10909
spec 19915 1 19916
spec 19907 1 19917
mp 1949 19918 3529
mp 223 19919 19819
mp 92 19920 19822
mp 19884 19900 19921
= 70 3361
spec 18691 3361 18692
spec 17531 1 17532
mp 19923 19924 19925
mp 19880 19922 19926
mp 19828 19876 19927
mp 19708 19823 19928
intro 19929
intro 19930
gen 19931
gen 19932
gen 19933
mp 2081 19704 19934
intro 19935
imp 14193 2085
imp 2243 19937
spec 19012 112 19013
spec 19938 51 19939
mp 2004 19940 3529
mp 2008 19941 3529
mp 2412 19007 19942
intro 19943
dne 19944
intro 19945
mp 2009 3529 19946
= 113 0
imp 19948 89
all 19949
imp 19950 89
imp 848 223
imp 610 19952
spec 10979 17 10980
spec 19953 0 19954
mp 274 19955 3529
imp 1766 848
spec 110 17 3529
spec 19957 0 19958
mp 268 19959 3529
mp 19951 19956 19960
mp 2134 19034 19961
intro 19962
dne 19963
intro 19964
mp 270 3529 19965
spec 2034 1 3529
mp 552 3529 3529
mp 1973 19968 3529
intro 19969
mp 1976 19677 19970
intro 19971
mp 1979 19967 19972
intro 19973
intro 19974
intro 19975
mp 2038 19966 19976
intro 19977
mp 2041 19947 19978
intro 19979
intro 19980
intro 19981
intro 19982
intro 19983
intro 19984
gen 19985
gen 19986
gen 19987
gen 19988
mp 2053 19936 19989
intro 19990
mp 186 3529 17470
intro 19992
dne 19993
intro 19994
gen 19995
gen 19996
mp 2000 19991 19997
intro 19998
mp 1987 3529 3529
intro 20000
intro 20001
mp 1989 3529 20002
intro 20003
dne 20004
mp 1984 3529 3529
intro 20006
intro 20007
mp 1986 20005 20008
intro 20009
dne 20010
mp 1949 20011 3529
mp 301 20012 3529
intro 20013
intro 20014
intro 20015
gen 20016
gen 20017
gen 20018
mp 1996 19999 20019
intro 20020
imp 1106 509
imp 20022 89
imp 20023 89
imp 466 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
= 7 4071
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
imp 223 20037
imp 20038 89
imp 20039 89
imp 20032 20040
imp 20041 89
spec 1932 51 3529
spec 520 5 3529
mp 20032 3529 20044
mp 223 3529 3529
= 1 4071
refl 452
law 20048
subst 20047 452 5 4278 20049
subst 186 5 452 20050 3529
mp 20036 20046 20051
intro 20052
mp 20039 20045 20053
intro 20054
mp 20042 20043 20055
intro 20056
intro 20057
intro 20058
mp 1936 19006 20059
intro 20060
mp 1939 19005 20061
intro 20062
intro 20063
gen 20064
gen 20065
mp 1945 20021 20066
intro 20067
imp 1864 1103
all 20069
all 20070
imp 20071 1883
imp 20072 89
imp 20073 89
imp 466 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
* 112 127
s 20083
+ 20084 1
= 20085 1869
imp 20086 89
all 20087
imp 20088 89
+ 1874 20083
= 17 20090
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 20089 20095
imp 20096 89
imp 20097 89
imp 20071 20098
imp 20099 89
imp 20100 89
imp 466 20101
imp 20102 89
imp 20103 89
all 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 1130 20109
spec 1042 1 3529
spec 1041 0 20111
spec 20110 51 20112
spec 520 1 3529
mp 520 20113 20114
subst 20082 55 1 10451 20115
gen 20116
mp 1895 20068 20117
intro 20118
+ 3130 1390
= 169 20120
imp 20121 89
all 20122
imp 20123 89
imp 20124 1410
all 20125
all 20126
+ 2764 1416
s 20128
* 20129 5
s 20130
= 380 20131
imp 20132 89
all 20133
imp 20134 89
* 1 20131
+ 20136 112
= 17 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20135 20142
imp 20143 89
imp 20144 89
imp 20127 20145
imp 20146 89
imp 20147 89
imp 466 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
all 20157
+ 1416 750
spec 9615 20159 9616
= 254 1639
imp 20161 89
imp 253 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 301 20167
imp 20168 89
imp 297 20169
imp 20170 89
imp 20171 89
all 20172
= 254 3130
imp 20174 89
imp 253 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 301 20180
imp 20181 89
imp 297 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
spec 309 1648 3529
spec 20187 1 20188
+ 3168 1639
= 169 20190
imp 20191 89
all 20192
imp 20193 89
imp 20194 1410
all 20195
all 20196
+ 3176 1648
s 20198
* 20199 5
s 20200
= 380 20201
imp 20202 89
all 20203
imp 20204 89
* 1 20201
+ 20206 112
= 17 20207
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
imp 20205 20212
imp 20213 89
imp 20214 89
imp 20197 20215
imp 20216 89
imp 20217 89
imp 466 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
all 20227
spec 9615 1649 9616
= 254 3176
imp 20230 89
imp 253 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 301 20236
imp 20237 89
imp 297 20238
imp 20239 89
imp 20240 89
all 20241
= 254 3246
imp 20243 89
imp 253 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 301 20249
imp 20250 89
imp 297 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
spec 309 1639 3529
spec 20256 1 20257
= 902 359
= 935 750
= 750 5
imp 1689 20261
= 4292 450
imp 20263 89
all 20264
imp 20265 89
+ 1700 757
= 20267 17
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 20266 20272
imp 20273 89
imp 1695 20274
imp 20275 89
imp 20262 20276
imp 20277 89
= 757 17
imp 1689 20279
= 12908 112
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 12907 20285
imp 20286 89
imp 1695 20287
imp 20288 89
imp 20280 20289
imp 20290 89
imp 7784 13967
imp 20291 20292
imp 2763 104
imp 3004 20294
all 20295
imp 268 2734
= 1051 359
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
imp 952 20302
imp 20303 89
imp 274 20304
imp 20305 89
imp 20297 20306
imp 20307 89
imp 268 5086
= 314 359
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
imp 253 20314
imp 20315 89
imp 274 20316
imp 20317 89
imp 20309 20318
imp 20319 89
imp 20320 104
imp 20308 20321
all 20322
all 20323
spec 1067 5 3529
spec 20324 450 20325
spec 20296 750 20326
spec 20293 1 20327
imp 1689 13967
= 12908 5
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
imp 12907 20334
imp 20335 89
imp 1695 20336
imp 20337 89
imp 20329 20338
imp 20339 89
+ 3223 3176
= 169 20341
imp 20342 89
all 20343
imp 20344 89
imp 20345 1410
all 20346
all 20347
s 20190
* 20349 5
s 20350
= 1589 20351
imp 20352 89
all 20353
imp 20354 89
* 1 20351
+ 20356 359
= 17 20357
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 20355 20362
imp 20363 89
imp 20364 89
imp 20348 20365
imp 20366 89
imp 20367 89
imp 466 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
= 5629 2764
imp 20377 89
imp 5072 20378
imp 20379 89
imp 20380 89
all 20381
imp 20382 89
imp 5068 20383
imp 20384 89
imp 5627 20385
imp 20386 89
= 5037 4975
imp 20388 89
all 20389
imp 20390 89
+ 4980 1469
= 17 20392
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 20391 20397
imp 20398 89
imp 20399 89
imp 4971 20400
imp 20401 89
imp 20402 89
imp 466 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 13343 6544
* 3130 2764
+ 20413 1
= 20414 3246
imp 20415 89
imp 13352 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 13348 20421
imp 20422 89
imp 20412 20423
imp 20424 89
= 3130 0
imp 20426 13248
= 219 3176
imp 20428 89
all 20429
imp 20430 89
= 7 3246
imp 20432 89
all 20433
imp 20434 89
* 3176 1639
+ 20436 1
= 20437 3168
imp 20438 89
imp 20435 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 20431 20444
imp 20445 89
imp 20427 20446
imp 20447 89
= 5129 5011
imp 20449 89
all 20450
imp 20451 89
+ 5016 1390
= 17 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
imp 20452 20458
imp 20459 89
imp 20460 89
imp 5007 20461
imp 20462 89
imp 20463 89
imp 466 20464
imp 20465 89
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
all 20470
imp 20471 89
= 5787 1639
imp 20473 89
imp 5165 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
imp 5161 20479
imp 20480 89
imp 5785 20481
imp 20482 89
+ 5331 3246
= 169 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 1410
all 20489
all 20490
+ 5184 3130
s 20492
* 20493 5
s 20494
= 1477 20495
imp 20496 89
all 20497
imp 20498 89
* 1 20495
+ 20500 750
= 17 20501
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 20499 20506
imp 20507 89
imp 20508 89
imp 20491 20509
imp 20510 89
imp 20511 89
imp 466 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
= 396 3168
imp 20521 89
imp 394 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
imp 610 20527
imp 20528 89
imp 7707 20529
imp 20530 89
imp 20531 12270
imp 20520 20532
imp 20483 20533
imp 20472 20534
imp 20448 20535
imp 6235 20536
= 3176 0
imp 20538 13343
= 219 3246
imp 20540 89
all 20541
imp 20542 89
= 7 3168
imp 20544 89
all 20545
imp 20546 89
* 3246 3130
+ 20548 1
= 20549 5184
imp 20550 89
imp 20547 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20543 20556
imp 20557 89
imp 20539 20558
imp 20559 89
= 3139 3179
imp 20561 89
all 20562
imp 20563 89
+ 3184 1648
= 17 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
imp 20572 89
imp 3175 20573
imp 20574 89
imp 20575 89
imp 466 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
= 5965 3130
imp 20585 89
imp 5935 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 5931 20591
imp 20592 89
imp 5963 20593
imp 20594 89
+ 5567 3168
= 169 20596
imp 20597 89
all 20598
imp 20599 89
imp 20600 1410
all 20601
all 20602
s 20341
* 20604 5
s 20605
= 358 20606
imp 20607 89
all 20608
imp 20609 89
* 1 20606
+ 20611 127
= 17 20612
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
imp 20610 20617
imp 20618 89
imp 20619 89
imp 20603 20620
imp 20621 89
imp 20622 89
imp 466 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
all 20629
imp 20630 89
= 254 5184
imp 20632 89
imp 253 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 301 20638
imp 20639 89
imp 297 20640
imp 20641 89
imp 20642 14215
imp 20631 20643
imp 20595 20644
imp 20584 20645
imp 20560 20646
imp 6444 20647
all 20648
= 3246 0
imp 20650 20426
= 219 3168
imp 20652 89
all 20653
imp 20654 89
= 7 5184
imp 20656 89
all 20657
imp 20658 89
* 3168 3176
+ 20660 1
= 20661 3223
imp 20662 89
imp 20659 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
imp 20655 20668
imp 20669 89
imp 20651 20670
imp 20671 89
= 4972 5195
imp 20673 89
all 20674
imp 20675 89
+ 5200 2764
= 17 20677
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
imp 20676 20682
imp 20683 89
imp 20684 89
imp 5191 20685
imp 20686 89
imp 20687 89
imp 466 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 6142 268
* 1390 112
+ 20698 1
= 20699 3176
imp 20700 89
imp 6151 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
imp 6147 20706
imp 20707 89
imp 20697 20708
imp 20709 89
+ 5711 5184
= 169 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 1410
all 20716
all 20717
s 20484
* 20719 5
s 20720
= 358 20721
imp 20722 89
all 20723
imp 20724 89
* 1 20721
+ 20726 127
= 17 20727
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
imp 20725 20732
imp 20733 89
imp 20734 89
imp 20718 20735
imp 20736 89
imp 20737 89
imp 466 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
= 254 3223
imp 20747 89
imp 253 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 301 20753
imp 20754 89
imp 297 20755
imp 20756 89
imp 20757 402
imp 20746 20758
imp 20710 20759
imp 20696 20760
imp 20672 20761
imp 6641 20762
all 20763
all 20764
= 3168 0
imp 20766 20538
= 219 5184
imp 20768 89
all 20769
imp 20770 89
= 7 3223
imp 20772 89
all 20773
imp 20774 89
* 5184 3246
+ 20776 1
= 20777 5331
imp 20778 89
imp 20775 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
imp 20771 20784
imp 20785 89
imp 20767 20786
imp 20787 89
= 1507 3246
imp 20789 89
imp 394 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
imp 610 20795
imp 20796 89
imp 1506 20797
imp 20798 89
+ 5880 3223
= 169 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 1410
all 20805
all 20806
s 20596
* 20808 5
s 20809
= 358 20810
imp 20811 89
all 20812
imp 20813 89
* 1 20810
+ 20815 127
= 17 20816
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
imp 20814 20821
imp 20822 89
imp 20823 89
imp 20807 20824
imp 20825 89
imp 20826 89
imp 466 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
= 254 5331
imp 20836 89
imp 253 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 301 20842
imp 20843 89
imp 297 20844
imp 20845 89
imp 20846 402
imp 20835 20847
imp 20799 20848
imp 5298 20849
imp 20788 20850
imp 6812 20851
all 20852
all 20853
all 20854
= 5184 0
imp 20856 1446
= 219 3223
imp 20858 89
all 20859
imp 20860 89
= 7 5331
imp 20862 89
all 20863
imp 20864 89
* 3223 359
+ 20866 1
= 20867 5567
imp 20868 89
imp 20865 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20861 20874
imp 20875 89
imp 20857 20876
imp 20877 89
+ 6096 5331
= 169 20879
imp 20880 89
all 20881
imp 20882 89
imp 20883 1410
all 20884
all 20885
s 20711
* 20887 5
s 20888
= 358 20889
imp 20890 89
all 20891
imp 20892 89
* 1 20889
+ 20894 127
= 17 20895
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
imp 20893 20900
imp 20901 89
imp 20902 89
imp 20886 20903
imp 20904 89
imp 20905 89
imp 466 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
= 254 5567
imp 20915 89
imp 253 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 301 20921
imp 20922 89
imp 297 20923
imp 20924 89
imp 20925 402
imp 20914 20926
imp 1518 20927
imp 5366 20928
imp 20878 20929
imp 6960 20930
all 20931
all 20932
all 20933
all 20934
= 1415 6651
imp 20936 89
all 20937
imp 20938 89
+ 6656 902
= 17 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20939 20945
imp 20946 89
imp 20947 89
imp 6648 20948
imp 20949 89
imp 20950 89
imp 466 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
= 1457 5711
imp 20960 89
imp 1455 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 1451 20966
imp 20967 89
imp 1447 20968
imp 20969 89
= 1477 5837
imp 20971 89
all 20972
imp 20973 89
+ 5842 750
= 17 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20974 20980
imp 20981 89
imp 20982 89
imp 5834 20983
imp 20984 89
imp 20985 89
imp 466 20986
imp 20987 89
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
+ 6289 5567
= 169 20995
imp 20996 89
all 20997
imp 20998 89
imp 20999 1410
all 21000
all 21001
s 20800
* 21003 5
s 21004
= 358 21005
imp 21006 89
all 21007
imp 21008 89
* 1 21005
+ 21010 127
= 17 21011
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
imp 21009 21016
imp 21017 89
imp 21018 89
imp 21002 21019
imp 21020 89
imp 21021 89
imp 466 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
= 254 5711
imp 21031 89
imp 253 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 301 21037
imp 21038 89
imp 297 21039
imp 21040 89
imp 21041 402
imp 21030 21042
imp 1518 21043
imp 20994 21044
imp 20970 21045
imp 20959 21046
all 21047
all 21048
all 21049
all 21050
all 21051
= 1415 6822
imp 21053 89
all 21054
imp 21055 89
+ 6827 902
= 17 21057
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
imp 21056 21062
imp 21063 89
imp 21064 89
imp 6819 21065
imp 21066 89
imp 21067 89
imp 466 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
= 1457 5880
imp 21077 89
imp 1455 21078
imp 21079 89
imp 21080 89
all 21081
imp 21082 89
imp 1451 21083
imp 21084 89
imp 1447 21085
imp 21086 89
+ 6498 1469
= 169 21088
imp 21089 89
all 21090
imp 21091 89
imp 21092 1410
all 21093
all 21094
+ 6096 935
s 21096
* 21097 5
s 21098
= 358 21099
imp 21100 89
all 21101
imp 21102 89
* 1 21099
+ 21104 127
= 17 21105
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
imp 21103 21110
imp 21111 89
imp 21112 89
imp 21095 21113
imp 21114 89
imp 21115 89
imp 466 21116
imp 21117 89
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
all 21122
imp 21123 89
= 254 5880
imp 21125 89
imp 253 21126
imp 21127 89
imp 21128 89
all 21129
imp 21130 89
imp 301 21131
imp 21132 89
imp 297 21133
imp 21134 89
imp 21135 402
imp 21124 21136
imp 1518 21137
imp 1505 21138
imp 21087 21139
imp 21076 21140
all 21141
all 21142
all 21143
all 21144
all 21145
all 21146
= 1457 6096
imp 21148 89
imp 1455 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 1451 21154
imp 21155 89
imp 1447 21156
imp 21157 89
= 254 6096
imp 21159 89
imp 253 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 301 21165
imp 21166 89
imp 297 21167
imp 21168 89
imp 21169 402
imp 1555 21170
imp 1518 21171
imp 1505 21172
imp 21158 21173
imp 1444 21174
all 21175
all 21176
all 21177
all 21178
all 21179
all 21180
all 21181
spec 1580 3176 3529
spec 21182 3130 21183
spec 21147 1390 21184
spec 21052 1639 21185
spec 20935 1648 21186
spec 20855 902 21187
spec 20765 757 21188
spec 20649 17 21189
spec 20537 5 21190
mp 6042 21191 3529
mp 20425 21192 3529
mp 20411 21193 3529
mp 20387 21194 3529
mp 20376 21195 3529
mp 5560 21196 3529
subst 20340 757 5 21197 3529
mp 20278 20328 21198
mp 1765 21199 3529
subst 2599 750 1 21200 14119
= 1457 3168
imp 21202 89
imp 1455 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 1451 21208
imp 21209 89
imp 1447 21210
imp 21211 89
= 1415 20351
imp 21213 89
all 21214
imp 21215 89
+ 20356 902
= 17 21217
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 21216 21222
imp 21223 89
imp 21224 89
imp 20348 21225
imp 21226 89
imp 21227 89
imp 466 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
= 2640 20495
imp 21237 89
all 21238
imp 21239 89
+ 20500 935
= 17 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 21240 21246
imp 21247 89
imp 21248 89
imp 20491 21249
imp 21250 89
imp 21251 89
imp 466 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
= 1507 3168
imp 21261 89
imp 394 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 610 21267
imp 21268 89
imp 1506 21269
imp 21270 89
imp 7784 9737
imp 21271 21272
imp 20520 21273
imp 7825 21274
imp 8109 21275
imp 21260 21276
= 4940 20606
imp 21278 89
all 21279
imp 21280 89
+ 20611 1416
= 17 21282
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
imp 21281 21287
imp 21288 89
imp 21289 89
imp 20603 21290
imp 21291 89
imp 21292 89
imp 466 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
= 5415 3223
imp 21302 89
imp 4926 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 4922 21308
imp 21309 89
imp 5413 21310
imp 21311 89
= 4292 20606
imp 21313 89
all 21314
imp 21315 89
+ 20611 757
= 17 21317
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21316 21322
imp 21323 89
imp 21324 89
imp 20603 21325
imp 21326 89
imp 21327 89
imp 466 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
= 9366 5184
imp 21337 89
imp 7741 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 2230 21343
imp 21344 89
imp 9364 21345
imp 21346 89
imp 1765 8324
imp 21347 21348
imp 21336 21349
imp 5412 21350
imp 21312 21351
imp 21301 21352
all 21353
= 5037 20721
imp 21355 89
all 21356
imp 21357 89
+ 20726 1469
= 17 21359
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
imp 21358 21364
imp 21365 89
imp 21366 89
imp 20718 21367
imp 21368 89
imp 21369 89
imp 466 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
= 5629 5331
imp 21379 89
imp 5072 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 5068 21385
imp 21386 89
imp 5627 21387
imp 21388 89
= 750 757
imp 1689 21390
= 20267 902
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
imp 20266 21396
imp 21397 89
imp 1695 21398
imp 21399 89
imp 21391 21400
imp 21401 89
= 1589 20721
imp 21403 89
all 21404
imp 21405 89
+ 20726 359
= 17 21407
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
imp 21406 21412
imp 21413 89
imp 21414 89
imp 20718 21415
imp 21416 89
imp 21417 89
imp 466 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 1765 4903
imp 6088 21427
imp 21426 21428
imp 21402 21429
imp 21389 21430
imp 21378 21431
all 21432
all 21433
= 5129 20810
imp 21435 89
all 21436
imp 21437 89
+ 20815 1390
= 17 21439
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
imp 21438 21444
imp 21445 89
imp 21446 89
imp 20807 21447
imp 21448 89
imp 21449 89
imp 466 21450
imp 21451 89
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
= 5787 5567
imp 21459 89
imp 5165 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 5161 21465
imp 21466 89
imp 5785 21467
imp 21468 89
= 112 902
imp 1689 21470
= 1701 935
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
imp 1699 21476
imp 21477 89
imp 1695 21478
imp 21479 89
imp 21471 21480
imp 21481 89
= 1589 20810
imp 21483 89
all 21484
imp 21485 89
+ 20815 359
= 17 21487
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
imp 21486 21492
imp 21493 89
imp 21494 89
imp 20807 21495
imp 21496 89
imp 21497 89
imp 466 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 6281 1767
imp 21506 21507
imp 21482 21508
imp 21469 21509
imp 21458 21510
all 21511
all 21512
all 21513
= 3139 20889
imp 21515 89
all 21516
imp 21517 89
+ 20894 1648
= 17 21519
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
imp 21518 21524
imp 21525 89
imp 21526 89
imp 20886 21527
imp 21528 89
imp 21529 89
imp 466 21530
imp 21531 89
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
all 21536
imp 21537 89
= 5937 5711
imp 21539 89
imp 5935 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 5931 21545
imp 21546 89
imp 5927 21547
imp 21548 89
= 1589 20889
imp 21550 89
all 21551
imp 21552 89
+ 20894 359
= 17 21554
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
imp 21553 21559
imp 21560 89
imp 21561 89
imp 20886 21562
imp 21563 89
imp 21564 89
imp 466 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 6490 1767
imp 21573 21574
imp 1712 21575
imp 21549 21576
imp 21538 21577
all 21578
all 21579
all 21580
all 21581
= 1415 21005
imp 21583 89
all 21584
imp 21585 89
+ 21010 902
= 17 21587
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 21586 21592
imp 21593 89
imp 21594 89
imp 21002 21595
imp 21596 89
imp 21597 89
imp 466 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
= 1589 21005
imp 21607 89
all 21608
imp 21609 89
+ 21010 359
= 17 21611
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
imp 21610 21616
imp 21617 89
imp 21618 89
imp 21002 21619
imp 21620 89
imp 21621 89
imp 466 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 6687 1767
imp 21630 21631
imp 1712 21632
imp 21087 21633
imp 21606 21634
all 21635
all 21636
all 21637
all 21638
all 21639
= 1415 21099
imp 21641 89
all 21642
imp 21643 89
+ 21104 902
= 17 21645
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
imp 21644 21650
imp 21651 89
imp 21652 89
imp 21095 21653
imp 21654 89
imp 21655 89
imp 466 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
= 1589 21099
imp 21665 89
all 21666
imp 21667 89
+ 21104 359
= 17 21669
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
imp 21668 21674
imp 21675 89
imp 21676 89
imp 21095 21677
imp 21678 89
imp 21679 89
imp 466 21680
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
imp 21685 89
all 21686
imp 21687 89
imp 6858 1767
imp 21688 21689
imp 1712 21690
imp 21158 21691
imp 21664 21692
all 21693
all 21694
all 21695
all 21696
all 21697
all 21698
spec 21699 1390 3529
spec 21640 359 21700
spec 21582 127 21701
spec 21514 112 21702
spec 21434 17 21703
spec 21354 5 21704
spec 21277 1 21705
mp 21236 21706 3529
mp 21212 21707 3529
mp 1712 21708 3529
mp 20376 21709 3529
mp 5560 21710 3529
mp 1765 21711 3529
subst 9737 1 750 21201 21712
= 935 127
imp 1689 21714
= 4940 450
imp 21716 89
all 21717
imp 21718 89
+ 1700 1416
= 21720 359
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21719 21725
imp 21726 89
imp 1695 21727
imp 21728 89
imp 21715 21729
imp 21730 89
= 1416 359
imp 1689 21732
= 5037 450
imp 21734 89
all 21735
imp 21736 89
+ 1700 1469
= 21738 750
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 21737 21743
imp 21744 89
imp 1695 21745
imp 21746 89
imp 21733 21747
imp 21748 89
imp 8615 7430
imp 21749 21750
imp 3973 104
imp 5988 21752
all 21753
= 1051 902
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
imp 952 21759
imp 21760 89
imp 274 21761
imp 21762 89
imp 2559 21763
imp 21764 89
imp 14503 104
imp 21765 21766
all 21767
all 21768
spec 1067 127 3529
spec 21769 450 21770
spec 21754 935 21771
spec 21751 112 21772
imp 1689 7430
= 21738 5
imp 21775 89
all 21776
imp 21777 89
imp 21778 89
imp 21737 21779
imp 21780 89
imp 1695 21781
imp 21782 89
imp 21774 21783
imp 21784 89
imp 13343 13248
* 3130 1639
+ 21787 1
= 21788 3168
imp 21789 89
imp 13352 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 13348 21795
imp 21796 89
imp 21786 21797
imp 21798 89
imp 20426 13343
* 3176 3130
+ 21801 1
= 21802 5184
imp 21803 89
imp 20435 21804
imp 21805 89
imp 21806 89
all 21807
imp 21808 89
imp 20431 21809
imp 21810 89
imp 21800 21811
imp 21812 89
= 4865 5184
imp 21814 89
imp 2674 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 2670 21820
imp 21821 89
imp 4864 21822
imp 21823 89
= 1469 1
imp 21824 21825
imp 21260 21826
imp 13122 21827
imp 5036 21828
imp 21813 21829
imp 6235 21830
imp 20538 20426
* 3246 3176
+ 21833 1
= 21834 3223
imp 21835 89
imp 20547 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
imp 20543 21841
imp 21842 89
imp 21832 21843
imp 21844 89
imp 6544 6335
* 2764 1648
+ 21847 1
= 21848 3176
imp 21849 89
imp 6553 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 6549 21855
imp 21856 89
imp 21846 21857
imp 21858 89
= 1390 1
imp 20757 21860
imp 20631 21861
imp 21859 21862
imp 5128 21863
imp 21845 21864
imp 6444 21865
all 21866
imp 20650 20538
* 3168 3246
+ 21869 1
= 21870 5331
imp 21871 89
imp 20659 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 20655 21877
imp 21878 89
imp 21868 21879
imp 21880 89
imp 13248 268
* 1639 112
+ 21883 1
= 21884 3246
imp 21885 89
imp 13257 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 13253 21891
imp 21892 89
imp 21882 21893
imp 21894 89
imp 20746 20847
imp 21895 21896
imp 5220 21897
imp 21881 21898
imp 6641 21899
all 21900
all 21901
imp 20766 20650
* 5184 3168
+ 21904 1
= 21905 5567
imp 21906 89
imp 20775 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 20771 21912
imp 21913 89
imp 21903 21914
imp 21915 89
imp 20835 20926
imp 21271 21917
imp 5298 21918
imp 21916 21919
imp 6812 21920
all 21921
all 21922
all 21923
= 20867 5711
imp 21925 89
imp 20865 21926
imp 21927 89
imp 21928 89
all 21929
imp 21930 89
imp 20861 21931
imp 21932 89
imp 20857 21933
imp 21934 89
imp 20914 21042
imp 1518 21936
imp 5366 21937
imp 21935 21938
imp 6960 21939
all 21940
all 21941
all 21942
all 21943
imp 21030 21136
imp 1518 21945
imp 20994 21946
imp 21087 21947
imp 20959 21948
all 21949
all 21950
all 21951
all 21952
all 21953
imp 21124 21170
imp 1518 21955
imp 1505 21956
imp 21158 21957
imp 21076 21958
all 21959
all 21960
all 21961
all 21962
all 21963
all 21964
= 1457 6289
imp 21966 89
imp 1455 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 1451 21972
imp 21973 89
imp 1447 21974
imp 21975 89
= 254 6289
imp 21977 89
imp 253 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
imp 301 21983
imp 21984 89
imp 297 21985
imp 21986 89
imp 21987 402
imp 1555 21988
imp 1518 21989
imp 1505 21990
imp 21976 21991
imp 1444 21992
all 21993
all 21994
all 21995
all 21996
all 21997
all 21998
all 21999
spec 1580 3246 3529
spec 22000 3130 22001
spec 21965 1390 22002
spec 21954 1639 22003
spec 21944 2764 22004
spec 21924 1469 22005
spec 21902 1416 22006
spec 21867 359 22007
spec 21831 127 22008
mp 6042 22009 3529
mp 21799 22010 3529
mp 5000 22011 3529
mp 13030 22012 3529
mp 21236 22013 3529
mp 21212 22014 3529
subst 21785 1416 127 22015 3529
mp 21731 21773 22016
mp 1712 22017 3529
subst 7430 112 750 21713 22018
mp 20260 3529 22019
intro 22020
gen 22021
mp 4897 4899 22022
intro 22023
dne 22024
mp 20259 3529 22025
intro 22026
gen 22027
mp 20242 20258 22028
intro 22029
dne 22030
mp 12110 3529 22031
intro 22032
gen 22033
mp 20228 20229 22034
intro 22035
dne 22036
mp 12109 3529 22037
intro 22038
gen 22039
mp 4897 4899 22040
intro 22041
dne 22042
mp 4900 3529 22043
intro 22044
gen 22045
mp 20173 20189 22046
intro 22047
dne 22048
mp 4895 3529 22049
intro 22050
gen 22051
mp 20158 20160 22052
intro 22053
dne 22054
intro 22055
intro 22056
intro 22057
intro 22058
intro 22059
intro 22060
gen 22061
gen 22062
gen 22063
gen 22064
gen 22065
gen 22066
gen 22067
intro 22068
intro 22069
intro 22070
intro 22071
gen 22072
gen 22073
gen 22074
gen 22075
gen 22076
gen 22077
mp 1860 20119 22078
intro 22079
= 17540 935
imp 22081 89
imp 253 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 301 22087
imp 22088 89
imp 19710 22089
imp 22090 89
imp 268 1328
+ 20083 1
= 22093 1416
imp 22094 89
imp 278 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 274 22100
imp 22101 89
imp 22092 22102
imp 22103 89
= 1070 1416
imp 22105 89
imp 278 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 274 22111
imp 22112 89
imp 1069 22113
imp 22114 89
imp 22115 1766
imp 22104 22116
= 147 1469
imp 22118 89
imp 394 22119
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
imp 610 22124
imp 22125 89
imp 1329 22126
imp 22127 89
= 396 1469
imp 22129 89
imp 394 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 610 22135
imp 22136 89
imp 7707 22137
imp 22138 89
imp 22139 104
imp 22128 22140
all 22141
= 1070 1390
imp 22143 89
imp 278 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 274 22149
imp 22150 89
imp 1069 22151
imp 22152 89
imp 22153 104
imp 1747 22154
all 22155
all 22156
spec 1086 902 3529
spec 22157 5 22158
spec 22142 17 22159
spec 22117 1 22160
imp 191 1328
= 19347 1416
imp 22163 89
imp 336 22164
imp 22165 89
imp 22166 89
all 22167
imp 22168 89
imp 223 22169
imp 22170 89
imp 22162 22171
imp 22172 89
s 8591
+ 22174 1
= 22175 1530
imp 22176 89
all 22177
imp 22178 89
+ 1535 8591
= 17 22180
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
imp 22179 22185
imp 22186 89
imp 22187 89
imp 1526 22188
imp 22189 89
imp 22190 89
imp 466 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
+ 1648 1390
= 169 22200
imp 22201 89
all 22202
imp 22203 89
imp 22204 1410
all 22205
all 22206
+ 1469 1416
s 22208
* 22209 5
s 22210
= 1589 22211
imp 22212 89
all 22213
imp 22214 89
* 1 22211
+ 22216 359
= 17 22217
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
imp 22215 22222
imp 22223 89
imp 22224 89
imp 22207 22225
imp 22226 89
imp 22227 89
imp 466 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
= 380 22211
imp 22237 89
all 22238
imp 22239 89
+ 22216 112
= 17 22241
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
imp 22240 22246
imp 22247 89
imp 22248 89
imp 22207 22249
imp 22250 89
imp 22251 89
imp 466 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22260 402
imp 22236 22261
+ 2764 1648
= 169 22263
imp 22264 89
all 22265
imp 22266 89
imp 22267 1410
all 22268
all 22269
s 1519
* 22271 5
s 22272
= 358 22273
imp 22274 89
all 22275
imp 22276 89
* 1 22273
+ 22278 127
= 17 22279
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 22277 22284
imp 22285 89
imp 22286 89
imp 22270 22287
imp 22288 89
imp 22289 89
imp 466 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
= 380 22273
imp 22299 89
all 22300
imp 22301 89
+ 22278 112
= 17 22303
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 22302 22308
imp 22309 89
imp 22310 89
imp 22270 22311
imp 22312 89
imp 22313 89
imp 466 22314
imp 22315 89
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
all 22320
imp 22321 89
imp 22322 104
imp 22298 22323
all 22324
+ 757 750
spec 7648 22326 7649
spec 22325 5 22327
spec 22262 1289 22328
mp 1555 22329 3529
= 10195 22211
imp 22331 89
all 22332
imp 22333 89
+ 22216 5614
= 17 22335
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
imp 22334 22340
imp 22341 89
imp 22342 89
imp 22207 22343
imp 22344 89
imp 22345 89
imp 466 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 7566 22354
s 12921
+ 22356 1
= 22357 10238
imp 22358 89
all 22359
imp 22360 89
+ 10243 12921
= 17 22362
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
imp 22361 22367
imp 22368 89
imp 22369 89
imp 10234 22370
imp 22371 89
imp 22372 89
imp 466 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
imp 2431 22381
all 22382
+ 1639 750
= 169 22384
imp 22385 89
all 22386
imp 22387 89
imp 22388 1410
all 22389
all 22390
+ 1648 127
s 22392
* 22393 5
s 22394
= 1291 22395
imp 22396 89
all 22397
imp 22398 89
* 1 22395
+ 22400 1289
= 17 22401
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
imp 22399 22406
imp 22407 89
imp 22408 89
imp 22391 22409
imp 22410 89
imp 22411 89
imp 466 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 2431 22420
all 22421
all 22422
imp 7616 22423
spec 10286 757 10287
spec 22424 359 22425
mp 1444 22426 3529
spec 22383 750 22427
spec 22355 112 22428
mp 1505 22429 3529
mp 22199 22330 22430
subst 331 5 1289 22431 11624
* 750 127
= 22433 0
imp 22434 191
= 219 2689
imp 22436 89
all 22437
imp 22438 89
= 7 8591
imp 22440 89
all 22441
imp 22442 89
* 2689 5
+ 22444 1
= 22445 1416
imp 22446 89
imp 22443 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22439 22452
imp 22453 89
imp 22435 22454
imp 22455 89
imp 11874 22456
imp 7836 22457
imp 2230 22458
imp 2670 22459
= 5428 1469
imp 22461 89
imp 4926 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 4922 22467
imp 22468 89
imp 5427 22469
imp 22470 89
= 9725 17
imp 22472 89
imp 1455 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 1451 22478
imp 22479 89
imp 9723 22480
imp 22481 89
= 2689 0
imp 22483 191
= 219 8591
imp 22485 89
all 22486
imp 22487 89
= 7 9009
imp 22489 89
all 22490
imp 22491 89
* 8591 5
+ 22493 1
= 22494 1469
imp 22495 89
imp 22492 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
imp 22488 22501
imp 22502 89
imp 22484 22503
imp 22504 89
imp 22482 22505
imp 22471 22506
imp 1451 22507
imp 4922 22508
all 22509
= 8475 1390
imp 22511 89
imp 5072 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 5068 22517
imp 22518 89
imp 8473 22519
imp 22520 89
= 2538 0
imp 22522 191
= 219 5614
imp 22524 89
all 22525
imp 22526 89
= 7 5758
imp 22528 89
all 22529
imp 22530 89
* 5614 5
+ 22532 1
= 22533 1390
imp 22534 89
imp 22531 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
imp 22527 22540
imp 22541 89
imp 22523 22542
imp 22543 89
imp 1351 22544
imp 22521 22545
imp 274 22546
imp 5068 22547
all 22548
all 22549
= 147 1648
imp 22551 89
imp 394 22552
imp 22553 89
imp 22554 89
all 22555
imp 22556 89
imp 610 22557
imp 22558 89
imp 1329 22559
imp 22560 89
= 1364 1648
imp 22562 89
imp 1362 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 1357 22568
imp 22569 89
imp 1353 22570
imp 22571 89
imp 1351 22572
imp 22561 22573
imp 274 22574
imp 610 22575
all 22576
all 22577
all 22578
spec 1383 902 3529
spec 22579 359 22580
spec 22550 112 22581
spec 22510 127 22582
spec 22460 17 22583
imp 7616 223
spec 9825 757 9827
spec 22585 359 22586
mp 1444 22587 3529
mp 1451 22584 22588
spec 9823 112 9828
mp 1505 22590 3529
mp 610 22589 22591
mp 1468 22592 3529
mp 1518 22593 3529
subst 22173 1289 5 22432 22594
mp 22091 22161 22595
mp 1566 22596 3529
intro 22597
intro 22598
intro 22599
intro 22600
intro 22601
intro 22602
gen 22603
gen 22604
gen 22605
gen 22606
gen 22607
gen 22608
gen 22609
gen 22610
gen 22611
mp 1581 22080 22612
intro 22613
imp 1158 223
all 22615
imp 1386 22616
all 22617
imp 1130 223
all 22619
ind 1386
imp 1920 1131
spec 1133 5 3529
spec 22622 1 22623
mp 1130 22624 3529
subst 1748 1 51 22625 4808
subst 223 51 1 22626 18818
intro 22627
gen 22628
mp 22620 22621 22629
imp 10114 1178
all 22631
all 22632
imp 22633 10134
imp 22634 89
imp 22635 89
imp 466 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
all 22642
imp 22643 89
= 5 4367
imp 22645 89
imp 19721 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22644 22651
imp 1005 1266
all 22653
all 22654
imp 22655 1147
imp 22656 89
imp 22657 89
imp 466 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 4424 89
imp 16712 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22666 22672
all 22673
spec 1219 17 3529
spec 22674 5 22675
spec 22652 1 22676
mp 1158 22677 3529
mp 1210 3529 3529
intro 22679
intro 22680
mp 1212 3529 22681
intro 22682
dne 22683
subst 331 5 1209 22684 11624
spec 528 1 3529
spec 527 112 22686
imp 19721 223
spec 22688 1 3529
mp 1208 3529 3529
intro 22690
intro 22691
mp 1212 3529 22692
intro 22693
dne 22694
mp 1208 22689 22695
mp 223 22687 22696
mp 610 22697 3529
subst 223 1209 5 22685 22698
mp 301 3529 22699
intro 22700
gen 22701
mp 1215 22678 22702
intro 22703
dne 22704
intro 22705
gen 22706
intro 22707
gen 22708
mp 22618 22630 22709
intro 22710
gen 22711
mp 1389 22614 22712
intro 22713
mp 1337 3529 3529
intro 22715
intro 22716
mp 1339 3529 22717
intro 22718
dne 22719
mp 610 22720 3529
= 385 0
imp 22722 269
= 219 1358
imp 22724 89
all 22725
imp 22726 89
= 7 1456
imp 22728 89
all 22729
imp 22730 89
* 1358 17
+ 22732 1
= 22733 750
imp 22734 89
imp 22731 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22727 22740
imp 22741 89
imp 22723 22742
imp 22743 89
= 147 112
imp 22745 89
imp 394 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 610 22751
imp 22752 89
imp 1329 22753
mp 22752 3529 3529
intro 22755
intro 22756
mp 22754 3529 22757
intro 22758
dne 22759
mp 610 22760 3529
= 1358 0
imp 22762 268
= 219 1456
imp 22764 89
all 22765
imp 22766 89
= 7 2675
imp 22768 89
all 22769
imp 22770 89
* 1456 112
+ 22772 1
= 22773 757
imp 22774 89
imp 22771 22775
imp 22776 89
imp 22777 89
all 22778
imp 22779 89
imp 22767 22780
imp 22781 89
imp 22763 22782
imp 22783 89
+ 9724 17
s 22785
+ 22786 1
= 22787 1456
imp 22788 89
all 22789
imp 22790 89
+ 10343 5
+ 22732 22792
= 22793 750
imp 22794 89
imp 22791 22795
imp 22796 89
= 1456 0
imp 22798 1328
= 219 2675
imp 22800 89
all 22801
imp 22802 89
= 7 5414
imp 22804 89
all 22805
imp 22806 89
* 2675 127
+ 22808 1
= 22809 902
imp 22810 89
imp 22807 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
imp 22803 22816
imp 22817 89
imp 22799 22818
imp 22819 89
imp 22777 22820
* 2675 5
+ 22822 1
= 22823 902
imp 22824 89
imp 22807 22825
imp 22826 89
= 2675 0
imp 22828 269
= 219 5414
imp 22830 89
all 22831
imp 22832 89
= 7 5628
imp 22834 89
all 22835
imp 22836 89
* 5414 17
+ 22838 1
= 22839 935
imp 22840 89
imp 22837 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 22833 22846
imp 22847 89
imp 22829 22848
imp 22849 89
imp 22827 22850
all 22851
imp 1559 3738
all 22853
all 22854
spec 295 750 3529
spec 22855 1358 22856
spec 22852 17 22857
spec 22821 22792 22858
* 750 6
+ 22860 1
= 22861 1456
imp 22862 89
all 22863
imp 22864 89
= 22787 22860
imp 22866 89
all 22867
imp 22868 89
+ 2586 112
s 22870
+ 22871 1
* 757 168
= 22872 22873
imp 22874 89
all 22875
imp 22876 89
+ 22873 1
= 22878 5
imp 22879 89
all 22880
imp 22881 89
= 22872 5
imp 22883 89
all 22884
imp 22885 89
imp 22882 22886
imp 22877 22887
+ 2583 127
s 22889
+ 22890 1
= 22891 17
imp 22892 89
all 22893
imp 22894 89
= 22891 5
imp 22896 89
all 22897
imp 22898 89
imp 108 22899
imp 22895 22900
all 22901
* 359 193
s 22792
spec 125 22904 3529
spec 22902 22903 22905
spec 22888 1358 22906
+ 9724 168
+ 22908 1
= 22909 22860
imp 22910 89
all 22911
imp 22912 89
= 22787 22908
imp 22914 89
all 22915
imp 22916 89
+ 2586 231
= 22872 22918
imp 22919 89
all 22920
imp 22921 89
+ 22918 1
= 22923 5
imp 22924 89
all 22925
imp 22926 89
imp 22927 22886
imp 22922 22928
+ 10343 6
spec 22902 22930 22905
spec 22929 22903 22931
= 22904 22930
= 22786 1
imp 22934 22886
spec 110 22904 3529
spec 22935 22930 22936
+ 4423 5
+ 51 22938
= 1 22908
= 22908 1
+ 4423 10000
+ 1088 219
+ 51 17934
= 22943 22944
+ 17939 8
+ 5 17944
= 22946 22947
all 22948
spec 34 4423 3529
spec 22949 51 22950
spec 22945 5 22951
+ 4423 6
+ 1088 168
= 22954 17934
refl 22953
law 22956
subst 22955 6 10000 10075 22957
+ 1 168
= 22908 22959
* 1 750
= 10360 22961
spec 66 359 3529
spec 22962 1 22963
refl 22930
law 22965
subst 22960 10343 4423 22964 22966
subst 22941 22953 22942 22958 22967
subst 22941 22942 22939 22952 22968
subst 22940 22930 22939 22969 22966
+ 22938 51
+ 1088 17
+ 22972 51
= 22973 1
+ 4423 10055
+ 1088 10059
= 22976 17934
refl 22975
law 22978
subst 22977 10055 10000 10058 22979
+ 22972 1
+ 1088 25
= 22981 22982
+ 17939 5
+ 22984 1
= 22985 22946
all 22986
spec 23 4423 3529
spec 22987 5 22988
spec 22983 51 22989
subst 22974 22975 22942 22980 22990
subst 22974 22942 22939 22952 22991
s 22938
= 1 22973
+ 22938 0
s 22995
+ 22972 0
s 22997
= 22998 193
add0 22938
law 23000
refl 22996
law 23002
subst 22999 22995 22938 23001 23003
addS 22938 0
law 23005
subst 22974 22996 22993 23004 23006
refl 22971
law 23008
subst 22994 22971 22993 23007 23009
= 22786 193
= 22785 42
refl 22792
law 23013
subst 23012 10343 4423 22964 23014
refl 22904
law 23016
subst 23011 22792 22938 23015 23017
subst 22934 22993 22971 23010 23018
subst 22934 22971 22939 22992 23019
subst 22934 22939 22930 22970 23020
mp 22933 22937 23021
mp 22917 22932 23022
+ 9724 750
+ 23024 1
= 23025 22860
imp 23026 89
all 23027
imp 23028 89
= 22909 23024
imp 23030 89
all 23031
imp 23032 89
+ 2586 757
= 22923 23034
imp 23035 89
all 23036
imp 23037 89
+ 23034 1
= 23039 5
imp 23040 89
all 23041
imp 23042 89
imp 23043 22927
imp 23038 23044
+ 2583 357
+ 23046 1
= 23047 17
imp 23048 89
all 23049
imp 23050 89
= 23047 5
imp 23052 89
all 23053
imp 23054 89
imp 108 23055
imp 23051 23056
all 23057
+ 10343 359
spec 125 22930 3529
spec 23058 23059 23060
spec 23045 22903 23061
= 9725 9724
imp 23063 89
all 23064
imp 23065 89
= 9741 2586
imp 23067 89
all 23068
imp 23069 89
+ 2586 5
= 22923 23071
imp 23072 89
all 23073
imp 23074 89
imp 10783 23075
imp 23070 23076
+ 2583 1
= 23078 2583
imp 23079 89
all 23080
imp 23081 89
+ 2583 17
+ 23083 1
+ 2583 5
= 23084 23085
imp 23086 89
all 23087
imp 23088 89
imp 108 23089
imp 23082 23090
all 23091
+ 14289 1
= 23093 112
imp 23094 89
all 23095
imp 23096 89
+ 14289 17
+ 23098 1
= 23099 135
imp 23100 89
all 23101
imp 23102 89
imp 108 23103
imp 23097 23104
all 23105
all 23106
spec 144 10343 3529
spec 23107 10343 23108
spec 23092 6 23109
spec 23077 359 23110
spec 92 10343 3529
mp 23066 23111 23112
mp 895 23113 3529
mp 23033 23062 23114
= 23059 22903
= 23024 1
imp 23117 23043
spec 110 23059 3529
spec 23118 22903 23119
+ 4423 359
= 1 22860
= 22860 1
* 359 219
* 750 10000
= 23125 1
+ 359 4423
+ 1 750
= 9495 23128
spec 15 359 3529
spec 23129 4423 23130
+ 16547 10343
* 750 51
+ 23133 9724
= 23134 1
+ 359 10343
+ 750 9724
= 23137 9495
refl 23136
law 23139
subst 23138 10343 4423 22964 23140
+ 1 9724
= 23134 23142
spec 53 359 3529
refl 23132
law 23145
subst 23143 16547 359 23144 23146
subst 23135 23136 23127 23141 23147
* 750 219
+ 23133 10360
= 23149 23150
* 757 8
+ 3005 11596
= 23152 23153
all 23154
spec 74 359 3529
spec 23155 51 23156
spec 23151 1 23157
subst 23126 23132 23127 23148 23158
subst 23126 23127 23121 23131 23159
= 22860 10360
refl 22903
law 23162
subst 23161 193 219 19873 23163
subst 23123 23124 23121 23160 23164
subst 23122 22903 23121 23165 23163
= 23024 23128
refl 23059
law 23168
subst 23167 10343 4423 22964 23169
subst 23117 23121 22903 23166 23170
mp 23116 23120 23171
mp 23029 23115 23172
mp 22913 23023 23173
mp 22869 22907 23174
= 9495 750
imp 23176 89
all 23177
imp 23178 89
= 9500 757
imp 23180 89
all 23181
imp 23182 89
= 22878 3005
imp 23184 89
all 23185
imp 23186 89
imp 186 23187
imp 23183 23188
= 10045 902
imp 23190 89
all 23191
imp 23192 89
= 5428 12093
imp 23194 89
all 23195
imp 23196 89
imp 108 23197
imp 23193 23198
all 23199
= 16834 112
imp 23201 89
all 23202
imp 23203 89
= 8475 148
imp 23205 89
all 23206
imp 23207 89
imp 108 23208
imp 23204 23209
all 23210
all 23211
spec 157 359 3529
spec 23212 359 23213
spec 23200 193 23214
spec 23189 127 23215
spec 92 359 3529
mp 23179 23216 23217
mp 394 23218 3529
mp 22865 23175 23219
mp 22791 3529 23220
+ 22772 22785
= 23222 1
* 359 147
+ 23224 5
+ 1289 5
* 750 23226
+ 23227 17
= 23228 1
+ 10360 17
= 23228 23230
refl 23225
law 23232
subst 23231 147 112 3529 23233
subst 23229 23226 750 3529 23234
* 127 359
* 17 23236
+ 5 23237
+ 4423 23238
= 1 23228
+ 4423 23237
+ 23241 5
* 359 750
* 112 23243
+ 1088 23244
+ 23245 17
= 23246 1
+ 23237 5
+ 4423 23248
+ 23244 17
+ 1088 23250
= 23251 17934
+ 23244 1
+ 1 23244
= 23253 23254
spec 15 23237 3529
spec 23255 5 23256
refl 23249
law 23258
subst 23252 23248 23238 23257 23259
+ 23245 1
+ 1088 23253
= 23261 23262
spec 22987 23237 22988
spec 23263 5 23264
subst 23247 23249 23239 23260 23265
= 23228 42
= 23227 1
* 17 127
+ 1 23269
* 359 23270
+ 5 1009
* 750 23272
= 23273 1
* 359 23269
+ 10343 23275
* 750 1009
+ 9724 23277
= 23278 1
+ 4423 23275
+ 1088 23277
= 23281 17934
= 23277 1
* 17 1358
* 112 1456
= 23285 313
spec 22962 127 22963
refl 23284
law 23288
subst 23286 1358 23236 23287 23289
* 10760 127
* 10770 1
* 112 10360
= 23292 23293
* 395 1
* 127 59
= 23295 23296
all 23297
spec 86 17 3529
spec 23298 359 23299
spec 23294 127 23300
* 9365 127
* 10844 359
= 23303 4423
spec 22962 17 22963
refl 23302
law 23306
subst 23304 9365 10760 23305 23307
= 1 23303
* 10844 1
* 750 313
= 23310 23311
* 3005 1
* 757 59
= 23313 23314
all 23315
spec 86 359 3529
spec 23316 17 23317
spec 23312 127 23318
subst 23309 23302 23275 23319 23307
subst 23283 23302 23291 23308 23320
subst 23283 23291 23284 23301 23321
subst 23283 23284 23237 23290 23322
refl 23280
law 23324
subst 23282 23275 23237 23323 23325
+ 1 23277
= 23278 23327
refl 23276
law 23329
subst 23328 10343 4423 22964 23330
subst 23279 23280 23241 23326 23331
spec 23155 1 23156
spec 10362 23269 23333
subst 23274 23276 23241 23332 23334
= 23227 10360
= 23226 1
+ 23269 1
+ 1009 1
+ 1 1009
= 23339 23340
spec 15 23269 3529
spec 23341 1 23342
= 23226 13
spec 10344 17 10345
refl 147
law 23346
subst 23344 146 23269 23345 23347
subst 23337 23338 23270 23343 23348
refl 23224
law 23350
subst 23336 147 23270 23349 23351
subst 23268 23271 23241 23335 23352
subst 23267 23224 23241 23353 23233
subst 23229 23242 23239 23266 23354
subst 23240 23225 23239 23355 23233
+ 23237 22938
+ 23244 22972
= 23358 1
+ 23244 17934
= 23360 23262
* 750 757
* 127 23362
+ 23363 8
+ 23363 1
+ 5 23365
= 23364 23366
all 23367
spec 34 23237 3529
spec 23368 4423 23369
spec 23361 5 23370
subst 23359 23249 23239 23260 23371
+ 23237 22792
+ 23244 22785
= 23374 23253
refl 23373
law 23376
subst 23375 22792 22938 23015 23377
+ 1 22785
= 23222 23379
= 22772 1
* 23236 17
* 23243 112
= 23383 1
* 127 10760
* 359 10770
= 23386 1
* 23269 359
* 1009 1
* 112 10343
= 23389 23390
spec 23298 127 23299
spec 23391 359 23392
* 146 359
* 1289 750
= 23395 22961
refl 23394
law 23397
subst 23396 146 23269 23345 23398
= 1 23395
* 1289 1
* 359 313
= 23401 23402
* 9724 1
* 750 59
= 23404 23405
all 23406
spec 86 127 3529
spec 23407 17 23408
spec 23403 359 23409
subst 23400 23394 23385 23410 23398
subst 23387 23394 23388 23399 23411
subst 23387 23388 23237 23393 23412
* 127 9365
* 359 10844
= 23415 10343
refl 23414
law 23417
subst 23416 9365 10760 23305 23418
* 23243 1
* 359 10360
= 23420 23421
spec 23407 359 23408
spec 23422 17 23423
subst 23384 23414 23385 23419 23424
subst 23384 23385 23237 23413 23425
= 22772 1209
refl 22732
law 23428
subst 23427 1358 23236 23287 23429
subst 23381 23382 23237 23426 23430
refl 22793
law 23432
subst 23380 22732 23237 23431 23433
subst 23223 23373 23357 23378 23434
subst 23223 23357 23239 23372 23435
subst 23223 23239 23225 23356 23436
subst 23223 23225 750 23235 23437
mp 22794 23221 23438
intro 23439
mp 22797 22859 23440
intro 23441
mp 22745 3529 3529
intro 23443
intro 23444
mp 22747 3529 23445
intro 23446
dne 23447
mp 22745 23442 23448
intro 23449
mp 394 3529 3529
intro 23451
intro 23452
mp 22747 3529 23453
intro 23454
dne 23455
mp 394 23450 23456
intro 23457
mp 22748 23458 3529
mp 22784 3529 23459
intro 23460
gen 23461
mp 22750 22761 23462
intro 23463
dne 23464
intro 23465
mp 1330 3529 3529
intro 23467
intro 23468
mp 1332 3529 23469
intro 23470
dne 23471
mp 1330 23466 23472
intro 23473
mp 1332 3529 23453
intro 23475
dne 23476
mp 394 23474 23477
intro 23478
mp 1333 23479 3529
mp 22744 3529 23480
intro 23481
gen 23482
mp 1335 22721 23483
intro 23484
dne 23485
intro 23486
intro 23487
intro 23488
intro 23489
gen 23490
gen 23491
gen 23492
gen 23493
gen 23494
mp 1384 22714 23495
intro 23496
+ 902 1001
= 169 23498
imp 23499 89
all 23500
imp 23501 89
imp 23502 1266
all 23503
all 23504
+ 750 357
s 23506
* 23507 5
s 23508
= 1291 23509
imp 23510 89
all 23511
imp 23512 89
* 1 23509
+ 23514 1289
= 17 23515
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 23513 23520
imp 23521 89
imp 23522 89
imp 23505 23523
imp 23524 89
imp 23525 89
imp 466 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
imp 22666 23534
all 23535
imp 1322 23536
all 23537
= 169 10018
imp 23539 89
all 23540
imp 23541 89
imp 23542 1178
all 23543
all 23544
s 385
+ 23546 1
s 15348
* 23548 5
s 23549
= 23547 23550
imp 23551 89
all 23552
imp 23553 89
* 1 23550
+ 23555 385
= 17 23556
imp 23557 89
all 23558
imp 23559 89
imp 23560 89
imp 23554 23561
imp 23562 89
imp 23563 89
imp 23545 23564
imp 23565 89
imp 23566 89
imp 466 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 18965 23575
all 23576
ind 1322
+ 902 0
= 169 23579
imp 23580 89
all 23581
imp 23582 89
imp 23583 1266
all 23584
all 23585
* 10017 5
s 23587
= 380 23588
imp 23589 89
all 23590
imp 23591 89
* 1 23588
+ 23593 112
= 17 23594
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
imp 23592 23599
imp 23600 89
imp 23601 89
imp 23586 23602
imp 23603 89
imp 23604 89
imp 466 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
= 1 69
= 70 17
imp 16943 1131
spec 1133 112 3529
spec 23616 1 23617
mp 18965 23618 3529
subst 1748 1 51 23619 4808
spec 53 5 3529
subst 23615 51 1 23620 23621
refl 59
law 23623
subst 23614 59 5 23622 23624
imp 749 1266
all 23626
all 23627
= 1589 8498
imp 23629 89
all 23630
imp 23631 89
+ 8503 359
= 17 23633
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 23632 23638
imp 23639 89
imp 23640 89
imp 23628 23641
imp 23642 89
imp 23643 89
imp 466 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
= 1 14629
refl 10063
law 23654
subst 23653 10063 17 12000 23655
subst 23652 17 10063 23656 3529
subst 23613 5 59 23625 23657
intro 23658
gen 23659
mp 23577 23578 23660
imp 10114 2265
all 23662
all 23663
imp 23664 10134
imp 23665 89
imp 23666 89
imp 466 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
= 5 22961
imp 23676 89
imp 18021 23677
imp 23678 89
imp 23679 89
all 23680
imp 23681 89
imp 23675 23682
imp 11297 1147
imp 23684 89
imp 23685 89
imp 466 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
* 1 757
= 5 23695
imp 23696 89
imp 11202 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23694 23702
all 23703
spec 1219 127 3529
spec 23704 5 23705
spec 23683 1 23706
mp 22666 23707 3529
+ 935 2940
= 169 23709
imp 23710 89
all 23711
imp 23712 89
imp 23713 2265
all 23714
all 23715
s 22433
+ 23717 1
+ 757 360
s 23719
* 23720 5
s 23721
= 23718 23722
imp 23723 89
all 23724
imp 23725 89
* 1 23722
+ 23727 22433
= 17 23728
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 23726 23733
imp 23734 89
imp 23735 89
imp 23716 23736
imp 23737 89
imp 23738 89
imp 466 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
+ 1416 1414
= 169 23748
imp 23749 89
all 23750
imp 23751 89
imp 23752 10957
all 23753
all 23754
s 23498
* 23756 5
s 23757
= 380 23758
imp 23759 89
all 23760
imp 23761 89
* 1 23758
+ 23763 112
= 17 23764
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 23762 23769
imp 23770 89
imp 23771 89
imp 23755 23772
imp 23773 89
imp 23774 89
imp 466 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
* 313 359
* 395 750
= 23785 1
* 112 4423
* 127 1088
= 23788 10335
subst 331 5 4423 3529 11624
refl 23787
law 23791
subst 23789 4423 5 23790 23792
* 1 1009
= 1 23788
= 23788 1
* 1209 359
* 1969 1
* 5 10335
= 23798 23799
spec 86 1 3529
spec 85 112 23801
spec 23800 359 23802
= 23785 22961
= 10335 4367
spec 66 112 3529
spec 23805 1 23806
refl 23784
law 23808
subst 23804 313 1209 23807 23809
= 1 23785
* 7742 1
* 359 59
= 23812 23813
all 23814
spec 86 112 3529
spec 23815 1 23816
spec 23297 359 23817
subst 23811 23784 23787 23818 23809
subst 23796 23784 23797 23810 23819
subst 23796 23797 23794 23803 23820
subst 23795 23787 23794 23821 23792
subst 23786 23797 23794 23803 23810
subst 23786 23794 23787 23822 23823
subst 23786 23787 148 23793 23824
imp 749 10957
all 23826
all 23827
* 2703 935
s 23829
+ 23830 1
= 23831 8498
imp 23832 89
all 23833
imp 23834 89
+ 8503 23829
= 17 23836
imp 23837 89
all 23838
imp 23839 89
imp 23840 89
imp 23835 23841
imp 23842 89
imp 23843 89
imp 23828 23844
imp 23845 89
imp 23846 89
imp 466 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
+ 127 168
= 17713 1
+ 17 127
+ 51 23858
+ 359 231
= 1 23860
= 23860 1
+ 127 10039
+ 359 14618
= 23864 1
+ 51 133
+ 51 17712
= 23867 219
= 2244 11482
spec 15 127 3529
spec 23869 17 23870
refl 23866
law 23872
subst 23868 133 23858 23871 23873
+ 359 219
+ 51 2244
= 23875 23876
+ 750 8
+ 5 9495
= 23878 23879
all 23880
spec 34 127 3529
spec 23881 51 23882
spec 23877 17 23883
subst 23865 23866 23859 23874 23884
= 23860 2244
= 231 1
spec 17641 51 17642
= 1 14621
= 14621 1
= 14630 193
refl 10064
law 23892
subst 23891 10063 17 12000 23893
addS 17 0
law 23895
subst 23890 10064 168 23894 23896
refl 10059
law 23898
subst 23889 10059 168 23897 23899
subst 23887 10059 10039 23888 23900
refl 23856
law 23902
subst 23886 168 10039 23901 23903
subst 23862 23863 23859 23885 23904
subst 23861 23856 23859 23905 23903
+ 23858 51
+ 112 359
+ 23908 51
= 23909 1
+ 51 127
+ 17 23911
+ 112 219
+ 51 113
= 23913 23914
+ 127 8
+ 5 128
= 23916 23917
all 23918
spec 34 17 3529
spec 23919 51 23920
spec 23915 127 23921
+ 17 14626
+ 359 51
+ 112 23924
= 23925 113
spec 23869 51 23870
refl 23923
law 23928
subst 23926 14626 23911 23927 23929
+ 23908 1
+ 112 2244
= 23931 23932
+ 17603 1
= 23934 23916
all 23935
spec 23 17 3529
spec 23936 127 23937
spec 23933 51 23938
subst 23910 23923 23912 23930 23939
subst 23910 23912 23859 23922 23940
s 23858
= 1 23909
+ 23858 0
s 23944
+ 23908 0
s 23946
= 23947 193
add0 23858
law 23949
refl 23945
law 23951
subst 23948 23944 23858 23950 23952
addS 23858 0
law 23954
subst 23910 23945 23942 23953 23955
refl 23907
law 23957
subst 23943 23907 23942 23956 23958
= 17713 193
refl 2351
law 23961
subst 23960 133 23858 23871 23962
subst 23857 23942 23907 23959 23963
subst 23857 23907 23859 23941 23964
subst 23857 23859 23856 23906 23965
+ 935 757
= 169 23967
imp 23968 89
all 23969
imp 23970 89
imp 23971 2265
all 23972
all 23973
+ 757 359
s 23975
* 23976 5
s 23977
= 18303 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 10844
= 17 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
imp 23991 89
imp 23974 23992
imp 23993 89
imp 23994 89
imp 466 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
+ 1416 902
= 169 24004
imp 24005 89
all 24006
imp 24007 89
imp 24008 10957
all 24009
all 24010
s 1281
* 24012 5
s 24013
= 380 24014
imp 24015 89
all 24016
imp 24017 89
* 1 24014
+ 24019 112
= 17 24020
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24018 24025
imp 24026 89
imp 24027 89
imp 24011 24028
imp 24029 89
imp 24030 89
imp 466 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
s 24004
= 169 24040
imp 24041 89
all 24042
imp 24043 89
imp 24044 10957
all 24045
all 24046
s 24012
* 24048 5
s 24049
= 11300 24050
imp 24051 89
all 24052
imp 24053 89
* 1 24050
+ 24055 11298
= 17 24056
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
imp 24054 24061
imp 24062 89
imp 24063 89
imp 24047 24064
imp 24065 89
imp 24066 89
imp 466 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
imp 24039 24075
spec 18137 133 18138
spec 24076 313 24077
= 18440 24014
imp 24079 89
all 24080
imp 24081 89
+ 24019 2541
= 17 24083
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 24082 24088
imp 24089 89
imp 24090 89
imp 24011 24091
imp 24092 89
imp 24093 89
imp 466 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 18021 24102
spec 24103 1 3529
mp 16712 24104 3529
mp 24003 24078 24105
subst 23855 2351 23856 23966 24106
subst 23783 23784 148 23825 24107
intro 24108
mp 4424 3529 3529
intro 24110
intro 24111
mp 22668 3529 24112
intro 24113
dne 24114
mp 4424 24109 24115
intro 24116
mp 16712 3529 3529
intro 24118
intro 24119
mp 22668 3529 24120
intro 24121
dne 24122
mp 16712 24117 24123
intro 24124
mp 22669 24125 3529
mp 23747 3529 24126
intro 24127
gen 24128
mp 22671 23708 24129
intro 24130
dne 24131
intro 24132
gen 24133
intro 24134
gen 24135
mp 23538 23661 24136
intro 24137
gen 24138
gen 24139
gen 24140
mp 1327 23497 24141
intro 24142
= 358 10120
imp 24144 89
all 24145
imp 24146 89
+ 10125 127
= 17 24148
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
imp 24147 24153
imp 24154 89
imp 24155 89
imp 22633 24156
imp 24157 89
imp 24158 89
imp 466 24159
imp 24160 89
imp 24161 89
all 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 22644 104
imp 24167 24168
all 24169
all 24170
imp 1248 24171
all 24172
= 358 453
imp 24174 89
all 24175
imp 24176 89
+ 458 127
= 17 24178
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
imp 24177 24183
imp 24184 89
imp 24185 89
imp 1909 24186
imp 24187 89
imp 24188 89
imp 466 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 1920 104
imp 24197 24198
all 24199
all 24200
ind 1248
imp 18965 1131
spec 1133 17 3529
spec 24203 1 24204
mp 1920 24205 3529
subst 1748 1 51 24206 4808
spec 24203 5 24204
mp 24197 24208 3529
subst 402 51 1 24207 24209
intro 24210
intro 24211
gen 24212
gen 24213
mp 24201 24202 24214
imp 4368 89
imp 19721 24216
imp 24217 89
imp 24218 89
all 24219
imp 11010 19314
imp 24221 89
imp 24222 89
imp 466 24223
imp 24224 89
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
all 24229
imp 24230 89
imp 10940 22667
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
imp 24231 24236
imp 19476 1147
imp 24238 89
imp 24239 89
imp 466 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 19417 23677
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24248 24253
all 24254
spec 1219 112 3529
spec 24255 17 24256
spec 24237 5 24257
mp 24167 24258 3529
= 17 4423
imp 24260 89
imp 10940 24261
imp 24262 89
imp 24263 89
all 24264
= 358 11016
imp 24266 89
all 24267
imp 24268 89
+ 11021 127
= 17 24270
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
imp 24269 24275
imp 24276 89
imp 24277 89
imp 11010 24278
imp 24279 89
imp 24280 89
imp 466 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 11048 16292
imp 24290 89
imp 24291 89
imp 466 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
all 24298
imp 24299 89
imp 18201 10634
imp 24301 89
imp 24302 89
imp 466 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
all 24309
imp 24310 89
imp 24311 23677
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
imp 24300 24316
spec 23704 112 23705
spec 24317 5 24318
mp 24289 24319 3529
* 17 750
= 24321 1
mp 24260 3529 3529
intro 24323
intro 24324
mp 24262 3529 24325
intro 24326
dne 24327
subst 311 17 4423 24328 5388
= 24321 22961
imp 10916 17157
imp 24331 89
imp 24332 89
imp 466 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
= 1589 2907
imp 24342 89
all 24343
imp 24344 89
+ 2912 359
= 17 24346
imp 24347 89
all 24348
imp 24349 89
imp 24350 89
imp 24345 24351
imp 24352 89
imp 24353 89
imp 18201 24354
imp 24355 89
imp 24356 89
imp 466 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
imp 24311 402
imp 24365 24366
imp 18531 104
imp 18234 24368
all 24369
spec 24370 5 3529
spec 24367 1 24371
= 112 486
imp 24373 89
imp 24341 24374
mp 24341 3529 3529
intro 24376
intro 24377
mp 24375 3529 24378
intro 24379
dne 24380
mp 24341 24372 24381
mp 10940 3529 3529
intro 24383
intro 24384
mp 24262 3529 24385
intro 24386
dne 24387
mp 10940 24382 24388
refl 486
law 24390
subst 24330 5 1 24389 24391
subst 24322 4423 17 24329 24392
mp 24373 3529 3529
intro 24394
intro 24395
mp 24375 3529 24396
intro 24397
dne 24398
subst 9737 486 17 24393 24399
mp 14425 3529 24400
intro 24401
gen 24402
mp 24265 24320 24403
intro 24404
dne 24405
mp 37 3529 24406
intro 24407
gen 24408
mp 24220 24259 24409
intro 24410
dne 24411
intro 24412
intro 24413
gen 24414
gen 24415
intro 24416
gen 24417
mp 24173 24215 24418
gen 24419
mp 1250 24143 24420
intro 24421
imp 24220 89
= 112 4423
imp 24424 89
imp 10940 24425
imp 24426 89
imp 24427 89
all 24428
imp 24429 89
* 360 17
s 24431
= 7 24432
imp 24433 89
all 24434
imp 24435 89
* 1 24432
+ 24437 5
= 112 24438
imp 24439 89
all 24440
imp 24441 89
imp 24442 89
imp 24436 24443
imp 24444 89
imp 24445 89
all 24446
= 359 478
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
imp 476 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
all 24457
spec 589 5 3529
spec 24458 1 24459
spec 587 112 24460
= 127 22961
imp 24462 89
imp 24311 24463
imp 24464 89
imp 24465 89
all 24466
imp 24467 89
spec 24466 1 3529
= 127 459
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
imp 457 24474
imp 24475 89
= 750 478
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
imp 476 24481
imp 24482 89
= 750 1258
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
imp 1257 24488
imp 24489 89
imp 24483 24490
imp 1585 24491
all 24492
all 24493
= 169 1591
imp 24495 89
all 24496
imp 24497 89
+ 1596 17
= 127 24499
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
imp 24498 24504
imp 24505 89
imp 24506 89
imp 24494 24507
imp 24508 89
imp 24509 89
imp 24476 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
spec 10938 17 3529
= 451 10796
imp 24517 89
all 24518
imp 24519 89
* 1 10796
+ 24521 51
= 112 24522
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
imp 24520 24527
imp 24528 89
* 489 127
s 24530
= 1165 24531
imp 24532 89
all 24533
imp 24534 89
* 1 24531
+ 24536 1163
= 359 24537
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
imp 24535 24542
imp 24543 89
imp 959 24544
imp 1162 24545
all 24546
all 24547
imp 24548 24446
imp 24549 89
imp 24550 89
imp 24529 24551
imp 24552 89
spec 24513 5 3529
mp 24529 3529 3529
= 380 1414
imp 24556 89
all 24557
imp 24558 89
= 7 630
imp 24560 89
all 24561
imp 24562 89
* 1 630
+ 24564 5
= 750 24565
imp 24566 89
all 24567
imp 24568 89
imp 24569 89
imp 24563 24570
imp 24571 89
* 2096 359
s 24573
= 1253 24574
imp 24575 89
all 24576
imp 24577 89
* 1 24574
+ 24579 1251
= 750 24580
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
imp 24578 24585
imp 24586 89
imp 24572 24587
imp 24559 24588
* 489 750
s 24590
= 2252 24591
imp 24592 89
all 24593
imp 24594 89
* 1 24591
+ 24596 2250
= 757 24597
imp 24598 89
all 24599
imp 24600 89
imp 24601 89
imp 24595 24602
imp 24603 89
imp 766 24604
imp 11045 24605
all 24606
spec 24607 5 3529
spec 24589 1 24608
= 9500 2940
imp 24610 89
all 24611
imp 24612 89
= 380 902
imp 24614 89
all 24615
imp 24616 89
= 10045 5
imp 24618 89
all 24619
imp 24620 89
imp 24621 10783
imp 24617 24622
spec 10792 750 10793
spec 24623 1001 24624
mp 1162 24625 3529
spec 102 750 3529
mp 24613 24626 24627
mp 10114 24609 24628
mp 959 24629 3529
intro 24630
intro 24631
gen 24632
gen 24633
mp 24548 3529 24634
mp 24445 24635 3529
intro 24636
mp 24550 24555 24637
intro 24638
mp 24553 24554 24639
intro 24640
mp 24515 24516 24641
intro 24642
mp 10940 3529 24643
* 10118 17
s 24645
= 1090 24646
imp 24647 89
all 24648
imp 24649 89
* 1 24646
+ 24651 1088
= 112 24652
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 24650 24657
imp 24658 89
= 358 24646
imp 24660 89
all 24661
imp 24662 89
+ 24651 127
= 112 24664
imp 24665 89
all 24666
imp 24667 89
imp 24668 89
imp 24663 24669
imp 24670 89
* 11014 112
s 24672
= 1589 24673
imp 24674 89
all 24675
imp 24676 89
* 1 24673
+ 24678 359
= 127 24679
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
imp 24677 24684
imp 24685 89
= 7 24673
imp 24687 89
all 24688
imp 24689 89
+ 24678 5
= 127 24691
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
imp 24690 24696
imp 24697 89
imp 24698 9737
imp 24686 24699
* 11052 127
s 24701
= 169 24702
imp 24703 89
all 24704
imp 24705 89
* 1 24702
+ 24707 17
= 359 24708
imp 24709 89
all 24710
imp 24711 89
imp 24712 89
imp 24706 24713
imp 24714 89
= 7 24702
imp 24716 89
all 24717
imp 24718 89
+ 24707 5
= 359 24720
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
imp 24719 24725
imp 24726 89
imp 24727 104
imp 24715 24728
all 24729
= 169 630
imp 24731 89
all 24732
imp 24733 89
+ 24564 17
= 750 24735
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
imp 24734 24740
imp 24741 89
imp 24572 104
imp 24742 24743
all 24744
all 24745
= 757 704
imp 24747 89
all 24748
imp 24749 89
imp 24750 89
imp 702 24751
imp 24752 89
= 757 830
imp 24754 89
all 24755
imp 24756 89
imp 24757 89
imp 829 24758
imp 24759 89
imp 24760 104
imp 24753 24761
all 24762
all 24763
all 24764
spec 843 17 3529
spec 24765 5 24766
spec 24746 357 24767
spec 24730 112 24768
spec 24700 4423 24769
mp 24671 24770 3529
= 1477 1001
imp 24772 89
all 24773
imp 24774 89
* 1001 112
s 24776
= 7 24777
imp 24778 89
all 24779
imp 24780 89
* 1 24777
+ 24782 5
= 127 24783
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
imp 24781 24788
imp 24789 89
= 972 24673
imp 24791 89
all 24792
imp 24793 89
+ 24678 970
= 127 24795
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
imp 24794 24800
imp 24801 89
imp 24790 24802
imp 24775 24803
imp 10114 24545
all 24805
spec 24806 127 3529
spec 24804 1 24807
spec 92 357 3529
mp 16276 24808 24809
mp 24445 24810 3529
mp 24659 24771 24811
mp 24424 24644 24812
intro 24813
mp 24427 24469 24814
intro 24815
mp 24468 3529 24816
intro 24817
gen 24818
mp 24447 24461 24819
intro 24820
dne 24821
intro 24822
mp 1146 3529 3529
intro 24824
intro 24825
mp 1148 3529 24826
intro 24827
dne 24828
mp 1146 24823 24829
intro 24830
mp 1008 3529 3529
intro 24832
intro 24833
mp 1148 3529 24834
intro 24835
dne 24836
mp 1008 24831 24837
intro 24838
mp 1149 3529 3529
intro 24840
intro 24841
mp 1151 3529 24842
intro 24843
dne 24844
mp 1149 24839 24845
intro 24846
mp 466 3529 3529
intro 24848
intro 24849
mp 1151 3529 24850
intro 24851
dne 24852
mp 466 24847 24853
intro 24854
mp 1152 24855 3529
mp 24430 3529 24856
intro 24857
gen 24858
mp 1154 3529 24859
intro 24860
dne 24861
mp 24423 3529 24862
intro 24863
gen 24864
mp 1157 3529 24865
intro 24866
dne 24867
intro 24868
gen 24869
gen 24870
gen 24871
mp 1220 24422 24872
intro 24873
= 358 10796
imp 24875 89
all 24876
imp 24877 89
+ 24521 127
= 112 24879
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
imp 24878 24884
imp 24885 89
= 7 10796
imp 24887 89
all 24888
imp 24889 89
+ 24521 5
= 112 24891
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
imp 24890 24896
imp 24897 89
imp 24898 1766
imp 24886 24899
= 169 10806
imp 24901 89
all 24902
imp 24903 89
* 1 10806
+ 24905 17
= 127 24906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 24904 24911
imp 24912 89
= 7 10806
imp 24914 89
all 24915
imp 24916 89
+ 24905 5
= 127 24918
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 24917 24923
imp 24924 89
imp 24925 104
imp 24913 24926
all 24927
= 750 704
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
imp 702 24933
imp 24934 89
= 750 830
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
imp 829 24940
imp 24941 89
imp 24942 104
imp 24935 24943
all 24944
all 24945
all 24946
spec 843 5 3529
spec 24947 1 24948
spec 841 0 24949
spec 24928 17 24950
spec 24900 51 24951
mp 1118 24952 3529
mp 466 24953 3529
intro 24954
mp 1118 3529 3529
intro 24956
intro 24957
mp 1120 3529 24958
intro 24959
dne 24960
mp 1118 24955 24961
intro 24962
mp 1106 3529 3529
intro 24964
intro 24965
mp 1120 3529 24966
intro 24967
dne 24968
mp 1106 24963 24969
intro 24970
mp 1121 3529 3529
intro 24972
intro 24973
mp 1123 3529 24974
intro 24975
dne 24976
mp 1121 24971 24977
intro 24978
mp 1123 3529 24850
intro 24980
dne 24981
mp 466 24979 24982
intro 24983
mp 1124 24984 3529
mp 2551 3529 24985
intro 24986
gen 24987
mp 1126 3529 24988
intro 24989
dne 24990
mp 2776 3529 24991
intro 24992
gen 24993
mp 1129 3529 24994
intro 24995
dne 24996
intro 24997
gen 24998
gen 24999
mp 1134 24874 25000
intro 25001
mp 288 3529 3529
intro 25003
intro 25004
mp 290 3529 25005
intro 25006
dne 25007
mp 274 25008 11546
mp 610 22720 14210
imp 14425 187
+ 385 5
= 25012 359
imp 25013 89
imp 749 25014
imp 25015 89
= 380 750
imp 25017 89
all 25018
imp 25019 89
+ 1358 17
= 25021 750
imp 25022 89
imp 25020 25023
imp 25024 89
= 17328 750
imp 25026 89
imp 7741 25027
imp 25028 89
imp 14445 403
imp 25030 89
imp 25029 25031
imp 25025 25032
= 358 757
imp 25034 89
all 25035
imp 25036 89
+ 1456 112
= 25038 757
imp 25039 89
imp 25037 25040
imp 25041 89
= 359 5
imp 1766 89
imp 25043 25044
imp 25045 89
imp 9729 25046
imp 25042 25047
all 25048
+ 2675 17
= 25050 902
imp 25051 89
imp 24617 25052
imp 25053 89
imp 20261 403
imp 25055 89
imp 9756 25056
imp 25054 25057
all 25058
all 25059
= 380 935
imp 25061 89
all 25062
imp 25063 89
= 23083 935
imp 25065 89
imp 25064 25066
imp 25067 89
= 12094 935
imp 25069 89
imp 4926 25070
imp 25071 89
imp 25072 405
imp 25068 25073
all 25074
all 25075
all 25076
= 386 1416
imp 25078 89
imp 384 25079
imp 25080 89
imp 7711 405
imp 25081 25082
all 25083
all 25084
all 25085
all 25086
spec 412 359 3529
spec 25087 127 25088
spec 25077 112 25089
spec 25060 5 25090
spec 25049 17 25091
spec 25033 1 25092
mp 25016 25093 3529
mp 1333 25094 3529
mp 14425 3529 3529
intro 25096
intro 25097
mp 25011 25095 25098
intro 25099
dne 25100
intro 25101
mp 1330 25102 23472
intro 25103
mp 394 25104 23477
intro 25105
mp 1333 25106 3529
mp 14425 3529 25107
intro 25108
gen 25109
mp 1335 25010 25110
intro 25111
dne 25112
intro 25113
mp 281 3529 3529
intro 25115
intro 25116
mp 283 3529 25117
intro 25118
dne 25119
mp 281 25114 25120
intro 25121
mp 278 3529 3529
intro 25123
intro 25124
mp 283 3529 25125
intro 25126
dne 25127
mp 278 25122 25128
intro 25129
mp 284 25130 3529
mp 37 3529 25131
intro 25132
gen 25133
mp 286 25009 25134
intro 25135
dne 25136
mp 104 3529 25137
intro 25138
mp 1069 3529 3529
intro 25140
intro 25141
mp 1080 3529 25142
intro 25143
dne 25144
mp 268 25145 3529
subst 1748 1 0 25146 4808
mp 270 3529 3529
intro 25148
intro 25149
mp 290 3529 25150
intro 25151
dne 25152
mp 268 25153 3529
subst 402 0 1 25147 25154
mp 104 3529 25155
intro 25156
mp 11507 25139 25157
intro 25158
dne 25159
intro 25160
intro 25161
gen 25162
gen 25163
gen 25164
gen 25165
mp 1087 25002 25166
intro 25167
= 380 127
imp 25169 89
all 25170
imp 25171 89
imp 25172 1053
imp 25173 89
= 15918 359
imp 25175 89
all 25176
imp 25177 89
imp 25178 89
imp 15917 25179
imp 25180 89
imp 384 25176
imp 25182 89
imp 14425 89
imp 104 25184
= 358 359
imp 25186 89
all 25187
imp 25188 89
+ 395 112
= 25190 359
imp 25191 89
imp 25189 25192
imp 25193 89
+ 9365 127
= 25195 750
imp 25196 89
imp 3109 25197
imp 25198 89
imp 9737 89
imp 37 25200
imp 25201 89
imp 11867 25202
imp 25199 25203
+ 10844 359
= 25205 757
imp 25206 89
imp 9542 25207
imp 25208 89
imp 8324 89
imp 401 25210
imp 25211 89
imp 9729 25212
imp 25209 25213
all 25214
+ 2703 17
= 25216 902
imp 25217 89
imp 24617 25218
imp 25219 89
imp 4895 403
imp 25221 89
imp 9756 25222
imp 25220 25223
all 25224
all 25225
spec 25077 5 25089
spec 25226 112 25227
spec 25215 1 25228
spec 25204 17 25229
mp 25194 25230 3529
mp 25183 25231 3529
mp 25185 25232 25098
intro 25233
dne 25234
intro 25235
mp 384 3529 3529
mp 25175 25237 3529
intro 25238
mp 25183 25236 25239
mp 14425 3529 25240
intro 25241
gen 25242
mp 25177 3529 25243
intro 25244
dne 25245
intro 25246
mp 25178 3529 3529
intro 25248
intro 25249
mp 25180 3529 25250
intro 25251
dne 25252
mp 25178 25247 25253
intro 25254
mp 15917 3529 3529
intro 25256
intro 25257
mp 25180 3529 25258
intro 25259
dne 25260
mp 15917 25255 25261
intro 25262
imp 1328 2734
imp 610 25181
imp 25265 89
imp 25264 25266
mp 25265 3529 3529
intro 25268
intro 25269
mp 25267 3529 25270
intro 25271
dne 25272
mp 610 25273 14210
mp 25181 25263 25274
intro 25275
mp 25172 3529 3529
mp 1052 25277 3529
intro 25278
mp 25174 25276 25279
mp 37 3529 25280
intro 25281
gen 25282
mp 1054 3529 25283
intro 25284
dne 25285
intro 25286
mp 1055 3529 3529
intro 25288
intro 25289
mp 1057 3529 25290
intro 25291
dne 25292
mp 1055 25287 25293
intro 25294
mp 952 3529 3529
intro 25296
intro 25297
mp 1057 3529 25298
intro 25299
dne 25300
mp 952 25295 25301
intro 25302
mp 1059 3529 3529
intro 25304
intro 25305
mp 1061 3529 25306
intro 25307
dne 25308
mp 274 25309 11546
mp 1058 25303 25310
mp 104 3529 25311
intro 25312
mp 312 3529 3529
intro 25314
intro 25315
mp 324 3529 25316
intro 25317
dne 25318
mp 268 25319 3529
subst 1748 1 112 25320 4808
mp 1050 3529 3529
intro 25322
intro 25323
mp 1061 3529 25324
intro 25325
dne 25326
mp 268 25327 3529
subst 402 112 1 25321 25328
mp 104 3529 25329
intro 25330
mp 11507 25313 25331
intro 25332
dne 25333
intro 25334
intro 25335
gen 25336
gen 25337
gen 25338
gen 25339
mp 1068 25168 25340
intro 25341
imp 1158 89
all 25343
imp 25344 89
imp 1046 25345
all 25346
imp 1130 89
all 25348
imp 25349 89
ind 1046
spec 25348 51 3529
mp 520 25352 20114
intro 25353
mp 25350 25351 25354
imp 22644 89
all 25356
imp 25357 89
spec 25356 3361 3529
= 19376 10120
imp 25360 89
all 25361
imp 25362 89
+ 10125 10770
= 17 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25363 25369
imp 25370 89
imp 25371 89
imp 22633 25372
imp 25373 89
imp 25374 89
imp 466 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 1208 25383
= 19448 1014
imp 25385 89
all 25386
imp 25387 89
+ 1019 19446
= 17 25389
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
imp 25388 25394
imp 25395 89
imp 25396 89
imp 22655 25397
imp 25398 89
imp 25399 89
imp 466 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 1280 25408
all 25409
spec 1042 17 3529
spec 25410 5 25411
spec 25384 1 25412
mp 1000 25413 3529
mp 1039 25359 25414
intro 25415
mp 25358 3529 25416
intro 25417
gen 25418
mp 1045 3529 25419
intro 25420
dne 25421
intro 25422
gen 25423
mp 25347 25355 25424
gen 25425
mp 1048 25342 25426
intro 25427
* 127 750
s 25429
+ 25430 1
= 25431 10120
imp 25432 89
all 25433
imp 25434 89
+ 10125 25429
= 17 25436
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
imp 25435 25441
imp 25442 89
imp 25443 89
imp 22633 25444
imp 25445 89
imp 25446 89
imp 466 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
* 359 757
s 25456
+ 25457 1
= 25458 11016
imp 25459 89
all 25460
imp 25461 89
+ 11021 25456
= 17 25463
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
imp 25462 25468
imp 25469 89
imp 25470 89
imp 11010 25471
imp 25472 89
imp 25473 89
imp 466 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
= 7 627
imp 25483 89
all 25484
imp 25485 89
* 1 627
+ 25487 5
= 750 25488
imp 25489 89
all 25490
imp 25491 89
imp 25492 89
imp 25486 25493
imp 25494 89
imp 25495 485
imp 11007 25496
all 25497
all 25498
imp 25499 89
imp 25470 25500
imp 25501 89
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
all 25506
imp 766 485
imp 11045 25508
all 25509
all 25510
imp 25511 89
imp 16291 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 25517 89
all 25518
imp 25519 89
= 935 904
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
imp 901 25525
imp 25526 89
imp 25527 485
imp 895 25528
all 25529
all 25530
imp 25531 89
imp 891 25532
imp 25533 89
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
all 25540
all 25541
spec 927 5 3529
spec 25542 1 25543
spec 925 231 25544
spec 25520 23269 25545
* 750 902
s 25547
+ 25548 1
= 25549 11054
imp 25550 89
all 25551
imp 25552 89
+ 11059 25547
= 17 25554
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
imp 25553 25559
imp 25560 89
imp 25561 89
imp 11048 25562
imp 25563 89
imp 25564 89
imp 466 25565
imp 25566 89
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
* 757 935
s 25574
+ 25575 1
= 25576 11093
imp 25577 89
all 25578
imp 25579 89
+ 11098 25574
= 17 25581
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
imp 25580 25586
imp 25587 89
imp 25588 89
imp 11090 25589
imp 25590 89
imp 25591 89
imp 466 25592
imp 25593 89
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
all 25598
imp 25599 89
= 112 459
imp 25601 89
all 25602
imp 25603 89
imp 25604 89
imp 457 25605
imp 25606 89
= 359 2257
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
imp 2256 25612
imp 25613 89
imp 24454 25614
imp 11045 25615
all 25616
all 25617
= 112 25554
imp 25619 89
all 25620
imp 25621 89
imp 25622 89
imp 25553 25623
imp 25624 89
imp 25625 89
imp 25618 25626
imp 25627 89
imp 25628 89
imp 25607 25629
imp 25630 89
imp 25631 89
all 25632
imp 25633 89
spec 25598 5 3529
spec 25632 1 3529
= 451 10806
imp 25637 89
all 25638
imp 25639 89
+ 24905 51
= 127 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
imp 25640 25646
imp 25647 89
= 219 1001
imp 25649 89
all 25650
imp 25651 89
= 219 2940
imp 25653 89
all 25654
imp 25655 89
= 7 10857
imp 25657 89
all 25658
imp 25659 89
* 1 10857
+ 25661 5
= 359 25662
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
imp 25660 25667
imp 25668 89
imp 25669 24898
imp 25656 25670
spec 25498 0 3529
spec 25671 51 25672
spec 229 359 3529
mp 25652 25673 25674
mp 25648 25675 3529
mp 466 3529 25676
imp 2558 89
* 489 359
s 25679
= 1253 25680
imp 25681 89
all 25682
imp 25683 89
* 1 25680
+ 25685 1251
= 750 25686
imp 25687 89
all 25688
imp 25689 89
imp 25690 89
imp 25684 25691
imp 25692 89
+ 489 1
= 25694 1414
imp 25695 89
all 25696
imp 25697 89
= 2097 1478
imp 25699 89
all 25700
imp 25701 89
* 2096 750
s 25703
= 7 25704
imp 25705 89
all 25706
imp 25707 89
* 1 25704
+ 25709 5
= 757 25710
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
imp 25708 25715
imp 25716 89
* 2096 127
s 25718
= 7 25719
imp 25720 89
all 25721
imp 25722 89
* 1 25719
+ 25724 5
= 359 25725
imp 25726 89
all 25727
imp 25728 89
imp 25729 89
imp 25723 25730
imp 25731 89
imp 25717 25732
imp 25702 25733
* 1 902
imp 911 25495
imp 11087 25736
all 25737
spec 25738 6 3529
spec 25734 25735 25739
= 2097 6
imp 25741 89
all 25742
imp 25743 89
imp 10783 25744
spec 175 6 3529
spec 25745 757 25746
mp 1585 25747 3529
mp 25698 25740 25748
* 231 750
s 25750
= 7 25751
imp 25752 89
all 25753
imp 25754 89
* 1 25751
+ 25756 5
= 757 25757
imp 25758 89
all 25759
imp 25760 89
imp 25761 89
imp 25755 25762
imp 25763 89
= 2252 25704
imp 25765 89
all 25766
imp 25767 89
+ 25709 2250
= 757 25769
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 25768 25774
imp 25775 89
imp 25764 25776
imp 25064 25777
* 489 757
s 25779
= 10944 25780
imp 25781 89
all 25782
imp 25783 89
* 1 25780
+ 25785 10942
= 902 25786
imp 25787 89
all 25788
imp 25789 89
imp 25790 89
imp 25784 25791
imp 25792 89
imp 911 25793
imp 2902 25794
all 25795
spec 25796 5 3529
spec 25778 1 25797
mp 1585 25798 3529
all 25738
imp 11141 945
all 25801
all 25802
= 380 1478
imp 25804 89
all 25805
imp 25806 89
imp 837 25764
imp 25807 25808
imp 25803 25809
= 169 4380
imp 25811 89
all 25812
imp 25813 89
* 168 935
s 25815
= 7 25816
imp 25817 89
all 25818
imp 25819 89
* 1 25816
+ 25821 5
= 1416 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25820 25827
imp 25828 89
imp 25829 911
imp 25814 25830
all 25831
all 25832
imp 25495 911
imp 11087 25834
imp 25833 25835
all 25836
* 168 1416
s 25838
= 7 25839
imp 25840 89
all 25841
imp 25842 89
* 1 25839
+ 25844 5
= 1469 25845
imp 25846 89
all 25847
imp 25848 89
imp 25849 89
imp 25843 25850
imp 25851 89
imp 25852 944
imp 749 25853
all 25854
all 25855
imp 766 944
imp 952 25857
imp 25856 25858
all 25859
all 25860
* 168 1469
s 25862
= 7 25863
imp 25864 89
all 25865
imp 25866 89
* 1 25863
+ 25868 5
= 1390 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25867 25874
imp 25875 89
= 1416 759
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
imp 756 25881
imp 25882 89
imp 25876 25883
imp 749 25884
all 25885
all 25886
= 902 856
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 854 25892
imp 25893 89
imp 25894 25829
imp 952 25895
imp 25887 25896
all 25897
all 25898
all 25899
* 168 1390
s 25901
= 7 25902
imp 25903 89
all 25904
imp 25905 89
* 1 25902
+ 25907 5
= 1648 25908
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
imp 25906 25913
imp 25914 89
imp 25915 766
imp 749 25916
all 25917
all 25918
imp 959 25852
imp 952 25920
imp 25919 25921
all 25922
all 25923
all 25924
all 25925
= 2764 937
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
imp 934 25931
imp 25932 89
imp 25933 766
imp 749 25934
all 25935
all 25936
= 1390 759
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
imp 756 25942
imp 25943 89
imp 959 25944
imp 952 25945
imp 25937 25946
all 25947
all 25948
all 25949
all 25950
all 25951
spec 968 359 3529
spec 25952 127 25953
spec 25926 112 25954
spec 25900 17 25955
spec 25861 2940 25956
spec 25837 5 25957
spec 25810 1 25958
mp 25800 25959 3529
mp 11007 25960 3529
mp 485 25961 3529
mp 25495 25799 25962
mp 25693 25749 25963
intro 25964
= 25 902
imp 25966 89
all 25967
imp 25968 89
imp 403 10783
imp 121 25970
spec 210 5 3529
spec 25971 757 25972
spec 12872 757 12873
mp 11007 25974 3529
mp 25969 25973 25975
mp 25678 25976 3529
mp 1585 25965 25977
mp 1265 3529 25978
intro 25979
* 17 1416
s 25981
+ 25982 1
* 19058 127
s 25984
= 25983 25985
imp 25986 89
all 25987
imp 25988 89
* 1 25985
+ 25990 25981
= 359 25991
imp 25992 89
all 25993
imp 25994 89
imp 25995 89
imp 25989 25996
imp 25997 89
subst 331 5 757 3529 11624
* 11161 127
s 26000
= 2252 26001
imp 26002 89
all 26003
imp 26004 89
* 1 26001
+ 26006 2250
= 359 26007
imp 26008 89
all 26009
imp 26010 89
imp 26011 89
imp 26005 26012
imp 26013 89
* 1414 112
s 26015
= 7 26016
imp 26017 89
all 26018
imp 26019 89
* 1 26016
+ 26021 5
= 127 26022
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
imp 26020 26027
imp 26028 89
= 4292 26016
imp 26030 89
all 26031
imp 26032 89
+ 26021 757
= 127 26034
imp 26035 89
all 26036
imp 26037 89
imp 26038 89
imp 26033 26039
imp 26040 89
* 1478 127
s 26042
= 1415 26043
imp 26044 89
all 26045
imp 26046 89
* 1 26043
+ 26048 902
= 359 26049
imp 26050 89
all 26051
imp 26052 89
imp 26053 89
imp 26047 26054
imp 26055 89
= 7 26043
imp 26057 89
all 26058
imp 26059 89
+ 26048 5
= 359 26061
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
imp 26060 26066
imp 26067 89
imp 26068 13967
imp 26056 26069
* 1417 359
s 26071
= 169 26072
imp 26073 89
all 26074
imp 26075 89
* 1 26072
+ 26077 17
= 750 26078
imp 26079 89
all 26080
imp 26081 89
imp 26082 89
imp 26076 26083
imp 26084 89
= 7 26072
imp 26086 89
all 26087
imp 26088 89
+ 26077 5
= 750 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 26089 26095
imp 26096 89
imp 26097 104
imp 26085 26098
all 26099
= 169 25751
imp 26101 89
all 26102
imp 26103 89
+ 25756 17
= 757 26105
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 26104 26110
imp 26111 89
imp 25764 104
imp 26112 26113
all 26114
all 26115
= 902 704
imp 26117 89
all 26118
imp 26119 89
imp 26120 89
imp 702 26121
imp 26122 89
= 902 830
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
imp 829 26128
imp 26129 89
imp 26130 104
imp 26123 26131
all 26132
all 26133
all 26134
spec 843 112 3529
spec 26135 17 26136
spec 26116 757 26137
spec 26100 750 26138
spec 26070 1 26139
* 1414 359
s 26141
= 4292 26142
imp 26143 89
all 26144
imp 26145 89
* 1 26142
+ 26147 757
= 750 26148
imp 26149 89
all 26150
imp 26151 89
imp 26152 89
imp 26146 26153
imp 26154 89
= 1415 1414
imp 26156 89
all 26157
imp 26158 89
= 2640 1478
imp 26160 89
all 26161
imp 26162 89
* 1478 750
s 26164
= 7 26165
imp 26166 89
all 26167
imp 26168 89
* 1 26165
+ 26170 5
= 757 26171
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 26169 26176
imp 26177 89
imp 26178 26068
imp 26163 26179
spec 25738 757 3529
spec 26180 750 26181
spec 92 2940 3529
mp 26159 26182 26183
mp 26155 26184 3529
mp 26041 26140 26185
= 169 667
imp 26187 89
all 26188
imp 26189 89
* 1 667
+ 26191 17
= 359 26192
imp 26193 89
all 26194
imp 26195 89
imp 26196 89
imp 26190 26197
imp 26198 89
subst 26199 5 757 3529 3529
mp 26029 26186 26200
subst 26014 750 1 26201 3529
subst 25998 757 5 25999 26202
mp 1265 3529 26203
intro 26204
mp 25678 25980 26205
intro 26206
dne 26207
intro 26208
intro 26209
gen 26210
gen 26211
mp 11010 3529 26212
mp 25470 26213 3529
intro 26214
mp 25473 25677 26215
intro 26216
mp 25476 25636 26217
intro 26218
mp 25634 25635 26219
intro 26220
intro 26221
mp 25499 3529 3529
intro 26223
intro 26224
mp 25501 3529 26225
intro 26226
dne 26227
mp 25499 26222 26228
intro 26229
mp 25470 3529 3529
intro 26231
intro 26232
mp 25501 3529 26233
intro 26234
dne 26235
mp 25470 26230 26236
intro 26237
mp 25502 26238 3529
mp 25600 3529 26239
intro 26240
gen 26241
mp 25504 3529 26242
intro 26243
dne 26244
mp 25573 3529 26245
intro 26246
gen 26247
mp 25507 25546 26248
intro 26249
dne 26250
intro 26251
mp 891 3529 3529
intro 26253
intro 26254
mp 990 3529 26255
intro 26256
dne 26257
mp 891 26252 26258
intro 26259
mp 988 3529 3529
intro 26261
intro 26262
mp 990 3529 26263
intro 26264
dne 26265
mp 988 26260 26266
intro 26267
mp 991 3529 3529
intro 26269
intro 26270
mp 993 3529 26271
intro 26272
dne 26273
mp 991 26268 26274
intro 26275
mp 993 3529 24850
intro 26277
dne 26278
mp 466 26276 26279
intro 26280
mp 994 26281 3529
mp 25482 3529 26282
intro 26283
gen 26284
mp 996 3529 26285
intro 26286
dne 26287
mp 25455 3529 26288
intro 26289
gen 26290
mp 999 3529 26291
intro 26292
dne 26293
intro 26294
gen 26295
gen 26296
gen 26297
mp 1043 25428 26298
intro 26299
* 231 757
s 26301
= 7 26302
imp 26303 89
all 26304
imp 26305 89
* 1 26302
+ 26307 5
= 902 26308
imp 26309 89
all 26310
imp 26311 89
imp 26312 89
imp 26306 26313
imp 26314 89
imp 26315 89
all 26316
imp 944 89
all 26318
imp 26319 89
= 1416 478
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
imp 476 26325
imp 26326 89
imp 26327 89
all 26328
imp 26329 89
all 26330
spec 589 750 3529
spec 26331 359 26332
spec 26320 5 26333
= 169 26302
imp 26335 89
all 26336
imp 26337 89
+ 26307 17
= 902 26339
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
imp 26338 26344
imp 26345 89
* 357 902
s 26347
= 7 26348
imp 26349 89
all 26350
imp 26351 89
* 1 26348
+ 26353 5
= 935 26354
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
imp 26352 26359
imp 26360 89
* 357 750
s 26362
= 169 26363
imp 26364 89
all 26365
imp 26366 89
* 1 26363
+ 26368 17
= 757 26369
imp 26370 89
all 26371
imp 26372 89
imp 26373 89
imp 26367 26374
imp 26375 89
= 7 26363
imp 26377 89
all 26378
imp 26379 89
+ 26368 5
= 757 26381
imp 26382 89
all 26383
imp 26384 89
imp 26385 89
imp 26380 26386
imp 26387 89
imp 26388 104
imp 26376 26389
* 360 757
s 26391
= 169 26392
imp 26393 89
all 26394
imp 26395 89
* 1 26392
+ 26397 17
= 902 26398
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
imp 26396 26403
imp 26404 89
= 7 26392
imp 26406 89
all 26407
imp 26408 89
+ 26397 5
= 902 26410
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
imp 26409 26415
imp 26416 89
imp 26417 104
imp 26405 26418
all 26419
* 231 902
s 26421
= 169 26422
imp 26423 89
all 26424
imp 26425 89
* 1 26422
+ 26427 17
= 935 26428
imp 26429 89
all 26430
imp 26431 89
imp 26432 89
imp 26426 26433
imp 26434 89
= 7 26422
imp 26436 89
all 26437
imp 26438 89
+ 26427 5
= 935 26440
imp 26441 89
all 26442
imp 26443 89
imp 26444 89
imp 26439 26445
imp 26446 89
imp 26447 104
imp 26435 26448
all 26449
all 26450
= 1416 704
imp 26452 89
all 26453
imp 26454 89
imp 26455 89
imp 702 26456
imp 26457 89
= 1416 830
imp 26459 89
all 26460
imp 26461 89
imp 26462 89
imp 829 26463
imp 26464 89
imp 26465 104
imp 26458 26466
all 26467
all 26468
all 26469
spec 843 359 3529
spec 26470 127 26471
spec 26451 17 26472
spec 26420 1 26473
spec 26390 5 26474
imp 26361 26388
imp 25189 26476
imp 895 25830
all 26478
spec 26479 17 3529
spec 26477 1 26480
mp 25172 26481 3529
mp 26315 26482 3529
mp 24572 26475 26483
mp 24742 26484 3529
subst 26361 1 5 26485 3529
mp 26346 3529 26486
intro 26487
gen 26488
mp 26317 26334 26489
intro 26490
dne 26491
intro 26492
intro 26493
intro 26494
gen 26495
gen 26496
gen 26497
gen 26498
gen 26499
gen 26500
gen 26501
mp 969 26300 26502
intro 26503
imp 614 556
imp 223 26505
all 26506
+ 359 17
+ 26508 1
= 26509 5
imp 26510 89
all 26511
imp 26512 89
imp 26513 89
imp 26507 26514
imp 26515 89
imp 26516 89
imp 223 26517
imp 26518 89
imp 26519 89
all 26520
+ 750 112
+ 26522 1
= 26523 5
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
imp 559 26528
imp 26529 89
imp 26530 89
imp 223 26531
imp 26532 89
imp 26533 89
all 26534
imp 26535 89
spec 569 113 3529
spec 26536 5 26537
imp 944 485
imp 1162 26539
all 26540
all 26541
imp 26542 89
imp 1232 26543
imp 26544 89
imp 26545 89
all 26546
imp 26547 89
imp 26548 89
all 26549
imp 26550 89
imp 911 863
imp 895 26552
all 26553
all 26554
imp 26555 89
all 26556
imp 2296 556
imp 223 26558
all 26559
imp 944 863
imp 1162 26561
all 26562
all 26563
imp 26564 89
all 26565
imp 26566 89
imp 16581 26567
imp 26560 26568
imp 223 26569
imp 25829 863
imp 749 26571
all 26572
all 26573
imp 26574 89
all 26575
imp 26576 89
imp 9504 26577
imp 559 26578
imp 223 26579
all 26580
= 1469 759
imp 26582 89
all 26583
imp 26584 89
imp 26585 89
imp 756 26586
imp 26587 89
imp 26588 863
imp 749 26589
all 26590
all 26591
imp 26592 89
all 26593
imp 26594 89
imp 24621 26595
imp 559 26596
imp 223 26597
all 26598
all 26599
spec 876 127 3529
spec 26600 112 26601
spec 26581 17 26602
spec 26570 1 26603
mp 223 26604 3529
mp 26507 26605 3529
= 2244 26508
imp 26607 89
all 26608
imp 26609 89
= 9495 26522
imp 26611 89
all 26612
imp 26613 89
imp 26527 16581
imp 26614 26615
= 9500 17
imp 26617 89
all 26618
imp 26619 89
imp 108 9504
imp 26620 26621
all 26622
spec 125 127 3529
spec 26623 17603 26624
spec 26616 1 26625
= 17603 17603
spec 26608 5 3529
refl 17603
law 26629
mp 26627 26628 26630
intro 26631
mp 26610 26626 26632
mp 26513 26633 3529
mp 14193 26606 26634
imp 25829 485
imp 1585 26636
all 26637
all 26638
imp 26639 89
imp 1604 26640
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
all 26646
imp 26647 89
* 360 112
s 26649
= 358 26650
imp 26651 89
all 26652
imp 26653 89
* 1 26650
+ 26655 127
= 5 26656
imp 26657 89
all 26658
imp 26659 89
imp 26660 89
imp 26654 26661
imp 26662 89
= 127 25488
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
imp 25486 26668
imp 26669 89
= 112 25488
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
imp 25486 26675
imp 26676 89
imp 26670 26677
imp 1162 26678
all 26679
all 26680
imp 26681 89
imp 26663 26682
imp 26683 89
imp 26684 89
all 26685
imp 2296 662
imp 223 26687
all 26688
imp 9522 735
imp 223 26690
all 26691
* 1001 127
s 26693
= 169 26694
imp 26695 89
all 26696
imp 26697 89
* 1 26694
+ 26699 17
= 5 26700
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
imp 26698 26705
imp 26706 89
= 359 759
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 756 26712
imp 26713 89
imp 26714 773
imp 1585 26715
all 26716
all 26717
imp 26718 89
imp 26707 26719
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
imp 552 26724
imp 26692 26725
imp 274 26726
imp 552 618
imp 223 26728
all 26729
= 5 24735
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
imp 24734 26735
imp 26736 89
= 750 904
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
imp 901 26742
imp 26743 89
= 112 904
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
imp 901 26749
imp 26750 89
imp 26744 26751
imp 749 26752
all 26753
all 26754
imp 26755 89
imp 26737 26756
imp 26757 89
imp 26758 89
all 26759
imp 26760 89
imp 614 26761
imp 26730 26762
imp 610 26763
all 26764
spec 789 1 3529
spec 788 5 26766
spec 26765 112 26767
spec 26727 17 26768
mp 301 26769 3529
mp 26689 26770 3529
= 26523 17
imp 26772 89
all 26773
imp 26774 89
= 113 26522
imp 26776 89
all 26777
imp 26778 89
+ 757 127
= 128 26780
imp 26781 89
all 26782
imp 26783 89
+ 26780 1
= 26785 5
imp 26786 89
all 26787
imp 26788 89
imp 26789 848
imp 26784 26790
spec 16590 26508 16591
spec 26791 5 26792
+ 17 359
= 26794 26508
spec 26777 359 3529
spec 17641 359 17642
mp 26795 26796 26797
intro 26798
mp 26779 26793 26799
mp 26775 26800 3529
mp 117 26771 26801
imp 25852 485
imp 2936 26803
all 26804
all 26805
imp 26806 89
imp 3383 26807
imp 26808 89
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
all 26813
imp 26814 89
spec 26813 1 3529
imp 944 26677
imp 1162 26817
all 26818
all 26819
imp 26820 89
imp 26663 26821
imp 26822 89
spec 26643 17 3529
mp 26663 3529 3529
= 359 25757
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
imp 25755 26830
imp 26831 89
= 127 25757
imp 26833 89
all 26834
imp 26835 89
imp 26836 89
imp 25755 26837
imp 26838 89
imp 26832 26839
imp 24617 26840
= 359 904
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
imp 901 26846
imp 26847 89
imp 26744 26848
imp 2936 26849
all 26850
spec 26851 5 3529
spec 26841 1 26852
mp 1162 26853 3529
* 231 935
s 26855
= 7 26856
imp 26857 89
all 26858
imp 26859 89
* 1 26856
+ 26861 5
= 1416 26862
imp 26863 89
all 26864
imp 26865 89
imp 26866 89
imp 26860 26867
imp 26868 89
imp 26869 26832
imp 24617 26870
imp 25852 26744
imp 2936 26872
all 26873
spec 26874 5 3529
spec 26871 1 26875
mp 1162 26876 3529
mp 944 26877 3529
mp 26670 26854 26878
intro 26879
intro 26880
gen 26881
gen 26882
mp 26820 26825 26883
intro 26884
mp 26823 26824 26885
intro 26886
mp 26645 26816 26887
intro 26888
intro 26889
mp 26681 3529 3529
intro 26891
intro 26892
mp 26683 3529 26893
intro 26894
dne 26895
mp 26681 26890 26896
intro 26897
intro 26825
intro 26899
mp 26683 3529 26900
intro 26901
dne 26902
mp 26663 26898 26903
intro 26904
mp 26684 26905 3529
mp 26815 3529 26906
intro 26907
gen 26908
mp 26686 26802 26909
intro 26910
dne 26911
mp 26648 3529 26912
intro 26913
gen 26914
mp 26557 26635 26915
intro 26916
dne 26917
intro 26918
mp 26513 3529 3529
intro 26920
intro 26921
mp 26515 3529 26922
intro 26923
dne 26924
mp 26513 26919 26925
intro 26926
mp 26507 3529 3529
intro 26928
intro 26929
mp 26515 3529 26930
intro 26931
dne 26932
mp 26507 26927 26933
intro 26934
mp 26516 3529 3529
intro 26936
intro 26937
mp 26518 3529 26938
intro 26939
dne 26940
mp 26516 26935 26941
intro 26942
intro 20046
intro 26944
mp 26518 3529 26945
intro 26946
dne 26947
mp 223 26943 26948
intro 26949
mp 26519 26950 3529
mp 26551 3529 26951
intro 26952
gen 26953
mp 26521 26538 26954
intro 26955
dne 26956
gen 26957
gen 26958
gen 26959
gen 26960
mp 928 26504 26961
intro 26962
imp 911 26677
imp 15917 26964
all 26965
all 26966
imp 26967 89
all 26968
imp 26969 89
imp 552 26970
all 26971
spec 26971 5 3529
mp 10876 26973 10991
intro 26974
= 169 357
imp 26976 89
all 26977
imp 26978 89
imp 26979 26964
all 26980
all 26981
imp 26982 89
all 26983
imp 26984 89
imp 253 26985
imp 26971 26986
all 26987
= 2 17
imp 26989 89
all 26990
imp 26991 89
imp 470 864
all 26993
all 26994
imp 26995 89
all 26996
imp 26997 89
imp 26992 26998
ind 26971
= 0 478
imp 27001 89
all 27002
imp 27003 89
imp 27004 89
imp 476 27005
imp 27006 89
imp 25495 27007
imp 470 27008
all 27009
all 27010
spec 26996 0 3529
= 169 17
imp 27013 89
all 27014
imp 27015 89
spec 181 5 3529
= 380 0
imp 27018 89
all 27019
imp 27020 89
imp 97 10783
imp 27021 27022
spec 10792 0 10793
spec 27023 5 27024
mp 470 27025 3529
spec 97 5 3529
mp 26992 27026 27027
mp 27016 27017 27028
intro 27029
dne 27030
intro 27031
intro 27032
gen 27033
gen 27034
mp 27011 27012 27035
intro 27036
intro 27037
mp 26999 27000 27038
= 169 360
imp 27040 89
all 27041
imp 27042 89
imp 944 773
imp 27043 27044
all 27045
all 27046
imp 27047 89
all 27048
imp 27049 89
imp 25764 89
all 27051
imp 911 89
all 27053
imp 27054 89
= 935 478
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
imp 476 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
all 27065
spec 589 359 3529
spec 27066 127 27067
spec 27055 5 27068
imp 25829 26751
imp 1005 27070
all 27071
all 27072
imp 27073 89
all 27074
imp 27075 89
* 357 359
s 27077
= 169 27078
imp 27079 89
all 27080
imp 27081 89
* 1 27078
+ 27083 17
= 5 27084
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 27082 27089
imp 27090 89
imp 26848 26751
imp 895 27092
all 27093
all 27094
imp 27095 89
imp 27091 27096
imp 27097 89
imp 27098 89
all 27099
= 59 750
imp 27101 89
all 27102
imp 27103 89
imp 2296 27104
imp 223 27105
all 27106
* 360 750
s 27108
= 169 27109
imp 27110 89
all 27111
imp 27112 89
* 1 27109
+ 27114 17
= 5 27115
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
imp 27113 27120
imp 27121 89
= 750 937
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
imp 934 27127
imp 27128 89
= 112 937
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
imp 934 27134
imp 27135 89
imp 27129 27136
imp 1162 27137
all 27138
all 27139
imp 27140 89
imp 27122 27141
imp 27142 89
imp 27143 89
all 27144
imp 27145 89
imp 2296 27146
imp 27107 27147
imp 2230 27148
= 59 757
imp 27150 89
all 27151
imp 27152 89
imp 552 27153
imp 223 27154
all 27155
= 5 26339
imp 27157 89
all 27158
imp 27159 89
imp 27160 89
imp 26338 27161
imp 27162 89
= 757 25822
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
imp 25820 27168
imp 27169 89
= 112 25822
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
imp 25820 27175
imp 27176 89
imp 27170 27177
imp 749 27178
all 27179
all 27180
imp 27181 89
imp 27163 27182
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
imp 9522 27187
imp 27156 27188
imp 1451 27189
all 27190
= 902 759
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
imp 756 27196
imp 27197 89
imp 27198 773
imp 749 27199
all 27200
all 27201
imp 27202 89
imp 745 27203
imp 27204 89
imp 27205 89
all 27206
imp 27207 89
imp 552 27208
imp 738 27209
imp 274 27210
all 27211
all 27212
spec 789 5 3529
spec 27213 112 27214
spec 27191 17 27215
spec 27149 1 27216
mp 610 27217 3529
imp 16022 27104
imp 223 27219
spec 27220 1 3529
mp 223 27221 3529
imp 14193 108
imp 16761 27223
spec 124 112 19637
spec 27224 359 27225
mp 614 27226 3529
mp 16577 27227 3529
mp 9522 27222 27228
intro 27229
intro 27230
gen 27231
mp 621 27218 27232
= 9500 127
imp 27234 89
all 27235
imp 27236 89
imp 24621 108
imp 25969 27238
spec 124 750 19637
spec 27239 112 27240
* 357 757
s 27242
= 7 27243
imp 27244 89
all 27245
imp 27246 89
* 1 27243
+ 27248 5
= 902 27249
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
imp 27247 27254
imp 27255 89
imp 27256 16312
imp 944 16355
all 27258
= 8 1416
imp 27260 89
all 27261
imp 27262 89
imp 26327 27263
all 27264
all 27265
spec 794 750 3529
spec 27266 359 27267
spec 27259 17 27268
spec 27257 1 27269
mp 25764 27270 3529
mp 16022 27241 27271
mp 27237 27272 3529
mp 614 27233 27273
imp 25852 27136
imp 10114 27275
all 27276
all 27277
imp 27278 89
all 27279
imp 27280 89
spec 27279 1 3529
imp 5799 89
= 380 757
imp 27284 89
all 27285
imp 27286 89
= 750 26440
imp 27288 89
all 27289
imp 27290 89
imp 27291 89
imp 26439 27292
imp 27293 89
= 127 26440
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 26439 27299
imp 27300 89
imp 27294 27301
imp 27287 27302
= 359 25822
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
imp 25820 27308
imp 27309 89
imp 27170 27310
imp 1585 27311
all 27312
spec 27313 5 3529
spec 27303 1 27314
mp 895 27315 3529
* 231 1416
s 27317
= 7 27318
imp 27319 89
all 27320
imp 27321 89
* 1 27318
+ 27323 5
= 1469 27324
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
imp 27322 27329
imp 27330 89
imp 27331 27294
imp 27287 27332
imp 25876 27170
imp 1585 27334
all 27335
spec 27336 5 3529
spec 27333 1 27337
mp 895 27338 3529
mp 25829 27339 3529
mp 26848 27316 27340
intro 27341
spec 25971 359 25972
spec 12872 359 12873
mp 1005 27344 3529
mp 16601 27343 27345
mp 27283 27346 3529
mp 895 27342 27347
mp 26751 3529 27348
intro 27349
* 6 902
s 27351
= 169 27352
imp 27353 89
all 27354
imp 27355 89
* 1 27352
+ 27357 17
= 127 27358
imp 27359 89
all 27360
imp 27361 89
imp 27362 89
imp 27356 27363
imp 27364 89
subst 331 5 359 3529 11624
* 1001 935
s 27367
= 7 27368
imp 27369 89
all 27370
imp 27371 89
* 1 27368
+ 27373 5
= 1416 27374
imp 27375 89
all 27376
imp 27377 89
imp 27378 89
imp 27372 27379
imp 27380 89
* 2940 902
s 27382
= 7 27383
imp 27384 89
all 27385
imp 27386 89
* 1 27383
+ 27388 5
= 127 27389
imp 27390 89
all 27391
imp 27392 89
imp 27393 89
imp 27387 27394
imp 27395 89
= 358 27368
imp 27397 89
all 27398
imp 27399 89
+ 27373 127
= 1416 27401
imp 27402 89
all 27403
imp 27404 89
imp 27405 89
imp 27400 27406
imp 27407 89
* 2940 1416
s 27409
= 1589 27410
imp 27411 89
all 27412
imp 27413 89
* 1 27410
+ 27415 359
= 1469 27416
imp 27417 89
all 27418
imp 27419 89
imp 27420 89
imp 27414 27421
imp 27422 89
= 7 27410
imp 27424 89
all 27425
imp 27426 89
+ 27415 5
= 1469 27428
imp 27429 89
all 27430
imp 27431 89
imp 27432 89
imp 27427 27433
imp 27434 89
imp 27435 9737
imp 27423 27436
* 1414 1469
s 27438
= 169 27439
imp 27440 89
all 27441
imp 27442 89
* 1 27439
+ 27444 17
= 1390 27445
imp 27446 89
all 27447
imp 27448 89
imp 27449 89
imp 27443 27450
imp 27451 89
= 7 27439
imp 27453 89
all 27454
imp 27455 89
+ 27444 5
= 1390 27457
imp 27458 89
all 27459
imp 27460 89
imp 27461 89
imp 27456 27462
imp 27463 89
imp 27464 104
imp 27452 27465
all 27466
* 231 1390
s 27468
= 169 27469
imp 27470 89
all 27471
imp 27472 89
* 1 27469
+ 27474 17
= 1648 27475
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
imp 27473 27480
imp 27481 89
= 7 27469
imp 27483 89
all 27484
imp 27485 89
+ 27474 5
= 1648 27487
imp 27488 89
all 27489
imp 27490 89
imp 27491 89
imp 27486 27492
imp 27493 89
imp 27494 104
imp 27482 27495
all 27496
all 27497
= 2764 704
imp 27499 89
all 27500
imp 27501 89
imp 27502 89
imp 702 27503
imp 27504 89
= 2764 830
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
imp 829 27510
imp 27511 89
imp 27512 104
imp 27505 27513
all 27514
all 27515
all 27516
spec 843 935 3529
spec 27517 902 27518
spec 27498 359 27519
spec 27467 112 27520
spec 27437 1 27521
mp 27408 27522 3529
mp 27381 27523 3529
subst 27396 112 1 27524 3529
intro 27525
* 6 1416
s 27527
= 169 27528
imp 27529 89
all 27530
imp 27531 89
* 1 27528
+ 27533 17
= 1469 27534
imp 27535 89
all 27536
imp 27537 89
imp 27538 89
imp 27532 27539
imp 27540 89
subst 2604 359 5 27366 9529
subst 27541 5 359 27542 3529
mp 27381 27526 27543
subst 27365 359 5 27366 27544
mp 26751 3529 27545
intro 27546
mp 27283 27350 27547
intro 27548
dne 27549
intro 27550
intro 27551
gen 27552
gen 27553
mp 27073 27282 27554
intro 27555
intro 27556
mp 27095 3529 3529
intro 27558
intro 27559
mp 27097 3529 27560
intro 27561
dne 27562
mp 27095 27557 27563
intro 27564
mp 27091 3529 3529
intro 27566
intro 27567
mp 27097 3529 27568
intro 27569
dne 27570
mp 27091 27565 27571
intro 27572
mp 27098 27573 3529
mp 27281 3529 27574
intro 27575
gen 27576
mp 27100 27274 27577
intro 27578
dne 27579
mp 27076 3529 27580
intro 27581
gen 27582
mp 27052 27069 27583
intro 27584
dne 27585
mp 27050 3529 27586
intro 27587
gen 27588
mp 26969 19968 27589
intro 27590
dne 27591
intro 27592
= 25 168
imp 27594 89
all 27595
imp 27596 89
imp 186 108
imp 27597 27598
spec 124 193 19637
spec 27599 17 27600
spec 102 1 3529
mp 102 27601 27602
mp 253 27603 3529
mp 552 27593 27604
intro 27605
intro 27606
gen 27607
mp 26988 27039 27608
mp 26972 26975 27609
intro 27610
intro 27611
intro 27612
gen 27613
gen 27614
gen 27615
gen 27616
mp 877 26963 27617
intro 27618
+ 712 5
= 27620 359
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
imp 829 27625
imp 27626 89
+ 712 17
= 27628 359
imp 27629 89
all 27630
imp 27631 89
imp 27632 89
imp 702 27633
imp 27634 89
= 380 27078
imp 27636 89
all 27637
imp 27638 89
* 27078 1
+ 27640 112
= 27641 750
imp 27642 89
all 27643
imp 27644 89
imp 27645 89
imp 27639 27646
imp 27647 89
= 7 27078
imp 27649 89
all 27650
imp 27651 89
+ 27640 5
= 27653 750
imp 27654 89
all 27655
imp 27656 89
imp 27657 89
imp 27652 27658
imp 27659 89
imp 27660 402
imp 27648 27661
* 27109 1
+ 27663 17
= 27664 757
imp 27665 89
all 27666
imp 27667 89
imp 27668 89
imp 27113 27669
imp 27670 89
= 7 27109
imp 27672 89
all 27673
imp 27674 89
+ 27663 5
= 27676 757
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
imp 27675 27681
imp 27682 89
imp 27683 104
imp 27671 27684
all 27685
= 800 902
imp 27687 89
all 27688
imp 27689 89
imp 27690 89
imp 799 27691
imp 27692 89
= 237 902
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
imp 235 27698
imp 27699 89
imp 27700 104
imp 27693 27701
all 27702
all 27703
spec 819 127 3529
spec 27704 471 27705
spec 27686 5 27706
spec 27662 1 27707
+ 27083 5
= 750 27709
imp 27710 89
all 27711
imp 27712 89
imp 27713 89
imp 27652 27714
imp 27715 89
imp 27716 27660
* 752 1
+ 27718 5
= 27719 757
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
imp 756 27724
imp 27725 89
imp 766 27726
all 27727
= 902 478
imp 27729 89
all 27730
imp 27731 89
imp 27732 89
imp 476 27733
imp 27734 89
= 572 902
imp 27736 89
all 27737
imp 27738 89
imp 27739 89
imp 476 27740
imp 27741 89
imp 27735 27742
all 27743
all 27744
spec 824 127 3529
spec 27745 112 27746
spec 27728 17 27747
spec 27717 5 27748
mp 711 27749 3529
mp 27635 27708 27750
spec 27717 1 27748
mp 837 27752 3529
mp 27627 27751 27753
intro 27754
intro 27755
gen 27756
gen 27757
gen 27758
gen 27759
gen 27760
mp 844 27619 27761
intro 27762
mp 476 3529 3529
intro 27764
intro 27765
mp 484 3529 27766
intro 27767
dne 27768
mp 476 3529 27769
mp 482 3529 3529
intro 27771
intro 27772
mp 484 3529 27773
intro 27774
dne 27775
spec 27630 1 3529
* 670 5
+ 27778 17
= 27779 1
subst 3024 127 478 3529 16648
= 27779 42
= 712 703
spec 66 472 3529
spec 27783 1 27784
refl 572
law 27786
subst 27782 571 477 27785 27787
subst 27780 478 127 27781 27788
mp 573 27777 27789
intro 27790
mp 27632 3529 27791
intro 27792
gen 27793
mp 481 27776 27794
intro 27795
dne 27796
mp 576 27770 27797
intro 27798
intro 27799
gen 27800
gen 27801
gen 27802
gen 27803
mp 825 27763 27804
intro 27805
imp 370 89
all 27807
+ 365 17
= 366 27809
= 14622 17640
imp 27811 14445
= 11482 13
imp 27813 25043
all 27814
spec 46 112 3529
spec 27815 17 27816
spec 27812 365 27817
+ 24431 127
= 27819 1
* 360 1
+ 27821 112
+ 24431 112
= 27822 27823
spec 16115 1 16116
= 380 360
imp 27826 89
all 27827
imp 27828 89
= 358 1001
imp 27830 89
all 27831
imp 27832 89
+ 1182 112
= 27834 750
+ 27821 127
= 27836 750
imp 27837 204
imp 27835 27838
imp 27833 27839
= 1589 2940
imp 27841 89
all 27842
imp 27843 89
+ 1590 127
= 27845 757
* 1001 1
+ 27847 359
= 27848 757
imp 27849 204
imp 27846 27850
imp 27844 27851
all 27852
= 1477 1414
imp 27854 89
all 27855
imp 27856 89
+ 2941 359
= 27858 902
* 2940 1
+ 27860 17
= 27861 902
imp 27862 204
imp 27859 27863
imp 27857 27864
all 27865
all 27866
= 358 1478
imp 27868 89
all 27869
imp 27870 89
+ 2906 112
= 27872 935
* 1414 1
+ 27874 17
= 27875 935
imp 27876 204
imp 27873 27877
imp 27871 27878
all 27879
all 27880
all 27881
= 366 1416
= 369 1416
imp 27884 204
imp 27883 27885
imp 364 27886
all 27887
all 27888
all 27889
all 27890
spec 378 359 3529
spec 27891 127 27892
spec 27882 17 27893
spec 27867 112 27894
spec 27853 1 27895
spec 27840 5 27896
mp 27829 27897 3529
mp 370 27898 3529
mp 367 27899 3529
mp 108 27825 27900
= 1589 1001
imp 27902 89
all 27903
imp 27904 89
= 27819 750
= 27822 750
imp 27907 552
imp 27906 27908
imp 27905 27909
= 1477 2940
imp 27911 89
all 27912
imp 27913 89
+ 1590 359
= 27915 757
+ 27847 127
= 27917 757
imp 27918 204
imp 27916 27919
imp 27914 27920
all 27921
= 4292 1414
imp 27923 89
all 27924
imp 27925 89
+ 2941 750
= 27927 902
imp 27928 27863
imp 27926 27929
all 27930
all 27931
spec 27882 112 27893
spec 27932 17 27933
spec 27922 5 27934
spec 27910 1 27935
mp 364 27936 3529
mp 367 27937 3529
mp 370 27938 3529
mp 204 27901 27939
subst 331 5 1 27940 11624
subst 1748 1 5 27941 4808
refl 27809
law 27943
subst 27824 5 1 27942 27944
= 1 27834
refl 369
law 27947
subst 27946 369 359 3529 27948
subst 4903 369 27809 27945 27949
subst 27820 359 27809 27950 3529
mp 27810 27818 27951
mp 14425 3529 27952
intro 27953
gen 27954
mp 27808 3529 27955
intro 27956
dne 27957
mp 37 3529 27958
intro 27959
gen 27960
mp 803 3529 27961
intro 27962
dne 27963
intro 27964
mp 811 3529 3529
intro 27966
intro 27967
mp 813 3529 27968
intro 27969
dne 27970
mp 811 27965 27971
intro 27972
mp 235 3529 3529
intro 27974
intro 27975
mp 813 3529 27976
intro 27977
dne 27978
mp 235 27973 27979
intro 27980
mp 814 27981 3529
intro 27982
mp 804 3529 3529
intro 27984
intro 27985
mp 806 3529 27986
intro 27987
dne 27988
mp 804 27983 27989
intro 27990
mp 799 3529 3529
intro 27992
intro 27993
mp 806 3529 27994
intro 27995
dne 27996
mp 799 27991 27997
intro 27998
mp 807 27999 3529
intro 28000
intro 28001
gen 28002
gen 28003
gen 28004
gen 28005
mp 820 27806 28006
intro 28007
+ 5 477
= 28009 127
spec 16759 477 3529
* 5 670
+ 17 28012
= 28013 1
spec 10056 477 10057
subst 28014 478 127 27781 28015
mp 28010 28011 28016
intro 28017
mp 16761 3529 28018
intro 28019
gen 28020
mp 481 27776 28021
intro 28022
dne 28023
intro 28024
gen 28025
gen 28026
gen 28027
gen 28028
mp 795 28008 28029
intro 28030
* 6 359
s 28032
* 28033 1
* 27078 17
s 28035
= 28034 28036
imp 28037 89
all 28038
imp 28039 89
imp 278 28040
all 28041
imp 28042 89
all 28043
imp 204 618
imp 223 28045
all 28046
* 6 750
s 28048
* 28049 1
* 25751 17
s 28051
= 28050 28052
imp 28053 89
all 28054
imp 28055 89
imp 253 28056
all 28057
imp 28058 89
all 28059
imp 28060 89
imp 28047 28061
imp 610 28062
spec 684 17 3529
spec 28063 5 28064
mp 274 28065 3529
mp 738 28066 3529
+ 27083 112
= 5 28068
imp 28069 89
all 28070
imp 28071 89
imp 28072 89
imp 27639 28073
imp 28074 89
imp 911 26751
imp 895 28076
all 28077
all 28078
imp 28079 89
imp 28075 28080
imp 28081 89
imp 28082 89
all 28083
imp 28084 89
s 27778
* 669 359
+ 28087 17
* 28086 28088
+ 359 28089
= 28090 704
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
imp 702 28095
imp 28096 89
* 27109 112
s 28098
* 27108 757
+ 28100 127
* 28099 28101
+ 757 28102
= 28103 759
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
imp 756 28108
imp 28109 89
imp 766 28110
imp 749 28111
all 28112
all 28113
imp 28114 89
imp 28097 28115
imp 28116 89
s 571
* 471 127
+ 28119 5
* 28118 28120
+ 127 28121
spec 28083 28122 3529
= 25 669
imp 28124 89
all 28125
imp 28126 89
imp 121 12871
spec 175 5 3529
spec 28128 471 28129
= 128 669
imp 28131 89
all 28132
imp 28133 89
= 25 127
imp 28135 89
all 28136
imp 28137 89
imp 14193 121
imp 16532 28139
spec 17101 112 17102
spec 28140 471 28141
mp 28138 28142 3529
+ 10856 1
= 28144 669
imp 28145 89
all 28146
imp 28147 89
= 128 10856
imp 28149 89
all 28150
imp 28151 89
= 2244 14598
imp 28153 89
all 28154
imp 28155 89
= 15102 5
imp 28157 89
all 28158
imp 28159 89
imp 28160 14193
imp 28156 28161
= 9495 17
imp 28163 89
all 28164
imp 28165 89
imp 108 16581
imp 28166 28167
all 28168
spec 125 112 3529
spec 28169 4242 28170
spec 28162 471 28171
= 112 4242
imp 9737 14193
spec 110 112 3529
spec 28174 4242 28175
= 1 10856
refl 4242
law 28178
subst 28177 4242 112 14646 28179
mp 28173 28176 28180
mp 28152 28172 28181
= 219 357
imp 28183 89
all 28184
imp 28185 89
= 15102 365
imp 28187 89
all 28188
imp 28189 89
imp 14193 28190
imp 28186 28191
= 219 360
imp 28193 89
all 28194
imp 28195 89
= 4072 1182
imp 28197 89
all 28198
imp 28199 89
imp 108 28200
imp 28196 28201
all 28202
= 4072 148
imp 28204 89
all 28205
imp 28206 89
imp 108 28207
imp 274 28208
all 28209
all 28210
spec 157 51 3529
spec 28211 168 28212
spec 28203 112 28213
spec 28192 112 28214
spec 229 17 3529
mp 19191 28215 28216
mp 14687 28217 14708
mp 28148 28182 28218
mp 28134 28143 28219
mp 28127 28130 28220
mp 702 3529 28221
* 1 28120
+ 28223 127
* 28224 472
+ 28225 5
= 28122 28226
spec 28092 28224 3529
s 712
* 28229 28088
+ 359 28230
* 1 28088
+ 28232 359
* 28233 670
+ 28234 17
= 28231 28235
s 27640
* 27077 750
+ 28238 5
* 28237 28239
+ 750 28240
* 1 28239
+ 28242 750
* 28243 27078
+ 28244 5
= 28241 28245
all 28246
s 27663
* 27108 17
+ 28249 5
* 28248 28250
+ 17 28251
* 1 28250
+ 28253 17
* 28254 27109
+ 28255 5
= 28252 28256
all 28257
all 28258
spec 697 471 3529
spec 28259 127 28260
spec 28247 5 28261
spec 28236 1 28262
mp 28227 28228 28263
intro 28264
mp 28094 28222 28265
intro 28266
mp 28097 3529 28267
= 27718 28102
imp 28269 89
all 28270
imp 28271 89
* 26302 1
= 28273 5
imp 28274 89
all 28275
imp 28276 89
+ 902 5
= 28278 26339
imp 28279 89
all 28280
imp 28281 89
imp 28282 89
imp 26338 28283
imp 28284 89
imp 28277 28285
imp 26346 28286
+ 28238 112
* 28036 28288
= 169 26348
imp 28290 89
all 28291
imp 28292 89
+ 26353 17
= 935 28294
imp 28295 89
all 28296
imp 28297 89
imp 28298 89
imp 28293 28299
imp 28300 89
* 26348 1
= 28302 5
imp 28303 89
all 28304
imp 28305 89
+ 935 5
= 28307 28294
imp 28308 89
all 28309
imp 28310 89
imp 28311 89
imp 28293 28312
imp 28313 89
imp 28306 28314
imp 28301 28315
all 28316
= 169 26856
imp 28318 89
all 28319
imp 28320 89
+ 26861 17
= 1416 28322
imp 28323 89
all 28324
imp 28325 89
imp 28326 89
imp 28321 28327
imp 28328 89
* 26856 1
= 28330 5
imp 28331 89
all 28332
imp 28333 89
+ 1416 5
= 28335 28322
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
imp 28321 28340
imp 28341 89
imp 28334 28342
imp 28329 28343
all 28344
all 28345
= 1469 704
imp 28347 89
all 28348
imp 28349 89
imp 28350 89
imp 702 28351
imp 28352 89
+ 1469 5
= 28354 704
imp 28355 89
all 28356
imp 28357 89
imp 28358 89
imp 702 28359
imp 28360 89
imp 716 28361
imp 28353 28362
all 28363
all 28364
all 28365
spec 730 750 3529
spec 28366 359 28367
spec 28346 5 28368
spec 28317 1 28369
spec 28287 28289 28370
mp 766 28371 3529
= 27718 28099
imp 28373 89
all 28374
imp 28375 89
* 1001 757
s 28377
* 28378 127
s 28379
= 28273 28380
imp 28381 89
all 28382
imp 28383 89
* 28380 5
= 28273 28385
imp 28386 89
all 28387
imp 28388 89
imp 28384 28389
= 28302 17
imp 28391 89
all 28392
imp 28393 89
= 28302 69
imp 28395 89
all 28396
imp 28397 89
imp 28394 28398
all 28399
spec 540 28033 3529
spec 28400 28036 28401
spec 28390 28288 28402
* 6 757
s 28404
* 28405 1
= 28406 28380
imp 28407 89
all 28408
imp 28409 89
imp 7741 28410
spec 28411 5 3529
mp 749 28412 3529
mp 28376 28403 28413
mp 28272 28372 28414
intro 28415
intro 28416
gen 28417
gen 28418
mp 28114 28268 28419
intro 28420
mp 28117 28123 28421
intro 28422
mp 28085 3529 28423
intro 28424
gen 28425
mp 28044 28067 28426
intro 28427
dne 28428
intro 28429
intro 28430
intro 28431
gen 28432
gen 28433
gen 28434
gen 28435
mp 790 28031 28436
intro 28437
mp 702 3529 3529
intro 28439
intro 28440
mp 710 3529 28441
intro 28442
dne 28443
mp 702 3529 28444
mp 708 3529 3529
intro 28446
intro 28447
mp 710 3529 28448
intro 28449
dne 28450
+ 750 17
= 28452 28068
imp 28453 89
all 28454
imp 28455 89
= 27640 17
imp 28457 89
all 28458
+ 757 112
+ 27114 127
= 28460 28461
imp 28462 89
all 28463
imp 28464 89
* 8 27078
+ 28466 112
= 28452 28467
spec 28463 8 3529
* 18 27109
+ 28470 127
= 17640 28471
* 5 27078
+ 28473 112
subst 2599 750 28474 3529 14119
* 17 27109
+ 28476 127
+ 28477 1
= 28478 28471
* 27109 5
= 1 28480
refl 27640
law 28482
subst 28481 27640 17 3529 28483
subst 311 17 27640 28484 5388
+ 28477 28480
= 28486 1
* 1 23236
* 5 23236
+ 486 112
+ 28489 28490
+ 5 28491
+ 4423 28492
+ 28488 28493
+ 1 28494
= 1 28471
= 28471 1
+ 28489 486
+ 5 28498
+ 4423 28499
+ 28488 28500
+ 1 28501
+ 28502 112
* 5 23243
* 17 23243
+ 28505 24321
+ 17 28506
+ 1088 28507
+ 28504 28508
+ 5 28509
+ 28510 127
= 28511 1
+ 28501 112
+ 1 28513
+ 28509 127
+ 5 28515
= 28516 8
= 28515 1
+ 28500 112
+ 28488 28519
+ 28508 127
+ 28504 28521
+ 28504 1
= 28522 28523
= 28521 1
+ 28499 112
+ 4423 28526
+ 28507 127
+ 1088 28528
= 28529 17934
= 28528 1
+ 28498 112
+ 5 28532
+ 28506 127
+ 17 28534
= 28535 25
+ 28506 1
+ 24321 1
+ 28505 28538
= 28537 28539
* 112 23362
+ 28541 5
+ 28542 1
+ 28541 8
= 28543 28544
all 28545
spec 23 28489 3529
spec 28546 486 28547
spec 28540 112 28548
refl 28533
law 28550
subst 28536 28532 28491 28549 28551
+ 28507 1
+ 17 28537
= 28553 28554
+ 112 8
= 159 28556
all 28557
spec 23 5 3529
spec 28558 28498 28559
spec 28555 112 28560
subst 28531 28533 28492 28552 28561
refl 28527
law 28563
subst 28530 28526 28492 28562 28564
+ 28508 1
+ 1088 28553
= 28566 28567
spec 22987 28499 22988
spec 28568 112 28569
subst 28525 28527 28493 28565 28570
refl 28520
law 28572
subst 28524 28519 28493 28571 28573
+ 28509 1
+ 28504 28566
= 28575 28576
* 17 23362
+ 28578 5
+ 28579 1
+ 28578 8
= 28580 28581
all 28582
spec 23 28488 3529
spec 28583 28500 28584
spec 28577 112 28585
subst 28518 28520 28494 28574 28586
refl 28514
law 28588
subst 28517 28513 28494 28587 28589
+ 28510 1
+ 5 28575
= 28591 28592
spec 23 1 3529
spec 22 28501 28594
spec 28593 112 28595
subst 28512 28514 28495 28590 28596
= 28471 14622
= 28470 1
+ 23236 359
+ 51 28600
* 13 28601
+ 5 17
+ 23243 750
+ 51 28604
* 28603 28605
= 28606 1
+ 28488 4423
+ 1 28608
+ 28609 28499
+ 28504 1088
+ 5 28611
+ 28612 28507
= 28613 1
+ 28608 28499
+ 1 28615
+ 28611 28507
+ 5 28617
= 28618 8
+ 28611 1
+ 28504 17934
= 28620 28621
spec 28583 4423 28584
spec 28622 28499 28623
refl 28616
law 28625
subst 28619 28615 28501 28624 28626
+ 28612 1
+ 5 28620
= 28628 28629
spec 22 28608 28594
spec 28630 28499 28631
subst 28614 28616 28502 28627 28632
* 1 28601
* 5 28601
+ 28634 28635
* 5 28605
* 17 28605
+ 28637 28638
= 28639 1
+ 28609 28635
+ 28612 28638
= 28642 28628
= 28638 1
* 5 28600
+ 10375 28645
* 17 28604
+ 11898 28647
= 28648 1
+ 5 28645
+ 17 28647
= 28651 25
+ 23243 1
* 17 28653
+ 28505 70
= 28654 28655
* 112 8
+ 148 313
= 28657 28658
all 28659
spec 74 5 3529
spec 28660 23236 28661
spec 28656 359 28662
refl 28650
law 28664
subst 28652 28645 28498 28663 28665
+ 1 28647
= 28648 28667
refl 28646
law 28669
subst 28668 10375 5 23621 28670
subst 28649 28650 28499 28666 28671
* 17 219
+ 11898 70
= 28673 28674
spec 28660 51 28661
spec 28675 28600 28676
subst 28644 28646 28499 28672 28677
refl 28641
law 28679
subst 28643 28635 28499 28678 28680
+ 1 28638
= 28639 28682
= 28637 1
* 1 28600
+ 52 28685
* 5 28604
+ 10375 28687
= 28688 1
+ 1 28685
+ 5 28687
= 28691 8
* 5 28653
+ 28504 59
= 28693 28694
spec 73 23236 10393
spec 28695 359 28696
refl 28690
law 28698
subst 28692 28685 28608 28697 28699
+ 1 28687
= 28688 28701
refl 28686
law 28703
subst 28702 52 1 3530 28704
subst 28689 28690 28609 28700 28705
spec 10392 28600 10394
subst 28684 28686 28609 28706 28707
refl 28636
law 28709
subst 28683 28634 28609 28708 28710
subst 28640 28641 28610 28681 28711
* 28603 1
+ 59 70
= 28713 28714
spec 80 1 3529
spec 79 5 28716
spec 28715 28601 28717
subst 28607 28636 28610 28712 28718
subst 28607 28610 28502 28633 28719
* 13 27078
* 28603 27109
= 28722 28713
= 27109 1
+ 28600 51
+ 28604 51
= 28726 1
+ 51 359
+ 23236 28728
+ 23243 219
+ 51 28653
= 28730 28731
+ 23362 8
+ 23362 1
+ 5 28734
= 28733 28735
all 28736
spec 34 23236 3529
spec 28737 51 28738
spec 28732 359 28739
+ 23236 23924
+ 23243 10011
= 28742 28653
spec 23129 51 23130
refl 28741
law 28745
subst 28743 23924 28728 28744 28746
+ 28604 1
+ 23243 9495
= 28748 28749
+ 23362 5
+ 28751 1
= 28752 28733
all 28753
spec 23 23236 3529
spec 28754 359 28755
spec 28750 51 28756
subst 28727 28741 28729 28747 28757
subst 28727 28729 28601 28740 28758
s 28600
= 1 28726
+ 28600 0
s 28762
+ 28604 0
s 28764
= 28765 193
add0 28600
law 28767
refl 28763
law 28769
subst 28766 28762 28600 28768 28770
addS 28600 0
law 28772
subst 28727 28763 28760 28771 28773
refl 28725
law 28775
subst 28761 28725 28760 28774 28776
= 27109 193
= 27108 1
* 23911 359
* 28728 750
= 28781 1
+ 359 23236
spec 23129 23236 23130
+ 14598 23236
+ 14667 23243
+ 1 23243
= 28786 28787
refl 28785
law 28789
subst 28788 14598 359 15352 28790
* 28728 1
+ 55 10343
= 28792 28793
spec 10465 127 10466
spec 28794 359 28795
subst 28782 28785 28783 28791 28796
subst 28782 28783 28600 28784 28797
= 27108 22961
= 360 1
= 1 23924
= 23924 1
= 23548 193
refl 14632
law 28804
subst 28803 14631 127 15380 28805
addS 127 0
law 28807
subst 28802 14632 357 28806 28808
refl 14626
law 28810
subst 28801 14626 357 28809 28811
subst 28800 14626 23911 23927 28812
refl 27077
law 28814
subst 28799 357 23911 28813 28815
subst 28779 28780 28600 28798 28816
refl 27078
law 28818
subst 28778 27077 28600 28817 28819
subst 28724 28760 28725 28777 28820
subst 28724 28725 28601 28759 28821
refl 28721
law 28823
subst 28723 27078 28601 28822 28824
= 28470 27114
spec 10056 1 10057
refl 28466
law 28828
subst 28826 8 13 28827 28829
subst 28599 28721 28602 28825 28830
subst 28599 28602 28502 28720 28831
refl 28467
law 28833
subst 28598 28466 28502 28832 28834
subst 28497 28503 28495 28597 28835
subst 28496 28467 28495 28836 28834
+ 28492 28609
+ 24321 127
+ 28505 28839
+ 17 28840
+ 28841 28612
= 28842 1
+ 4423 28491
+ 28488 28844
+ 1 28845
+ 5 28846
+ 1088 28840
+ 28504 28848
+ 5 28849
+ 17 28850
= 28851 1
+ 5 28845
+ 1 28853
+ 17 28849
+ 5 28855
= 28856 8
= 28855 1
+ 5 28844
+ 28488 28859
+ 17 28848
+ 28504 28861
= 28862 28523
+ 17 17934
= 28864 22982
+ 5 113
= 28556 28866
all 28867
spec 34 5 3529
spec 28868 4423 28869
spec 28865 28491 28870
refl 28860
law 28872
subst 28863 28859 28493 28871 28873
+ 17 28523
+ 28504 25
= 28875 28876
spec 28868 28488 28869
spec 28877 28844 28878
subst 28858 28860 28494 28874 28879
refl 28854
law 28881
subst 28857 28853 28494 28880 28882
spec 28868 1 28869
spec 32 28845 28884
subst 28852 28854 28495 28883 28885
+ 28491 28609
+ 5 28887
+ 28840 28612
+ 17 28889
= 28890 25
= 28889 1
+ 4423 28490
+ 28488 28893
+ 1 28894
+ 28489 28895
+ 1088 28839
+ 28504 28897
+ 5 28898
+ 28505 28899
= 28900 1
+ 28489 28894
+ 1 28902
+ 28505 28898
+ 5 28904
= 28905 8
= 28904 1
+ 28489 28893
+ 28488 28908
+ 28505 28897
+ 28504 28910
= 28911 28523
+ 28505 17934
+ 28505 1
+ 1088 28914
= 28913 28915
+ 28541 1
+ 5 28917
= 28544 28918
all 28919
spec 34 28489 3529
spec 28920 4423 28921
spec 28916 28490 28922
refl 28909
law 28924
subst 28912 28908 28844 28923 28925
+ 28505 28523
+ 28504 28914
= 28927 28928
spec 28920 28488 28921
spec 28929 28893 28930
subst 28907 28909 28845 28926 28931
refl 28903
law 28933
subst 28906 28902 28845 28932 28934
+ 28505 8
+ 5 28914
= 28936 28937
spec 28920 1 28921
spec 28938 28894 28939
subst 28901 28903 28846 28935 28940
+ 28490 28609
+ 28489 28942
+ 28839 28612
+ 28505 28944
= 28945 28914
= 28944 1
+ 4423 112
+ 28488 28948
+ 1 28949
+ 486 28950
+ 1088 127
+ 28504 28952
+ 5 28953
+ 24321 28954
= 28955 1
+ 486 28949
+ 1 28957
+ 24321 28953
+ 5 28959
= 28960 8
= 28959 1
+ 486 28948
+ 28488 28963
+ 24321 28952
+ 28504 28965
= 28966 28523
+ 24321 17934
+ 1088 28538
= 28968 28969
+ 19446 8
+ 19446 1
+ 5 28972
= 28971 28973
all 28974
spec 34 486 3529
spec 28975 4423 28976
spec 28970 112 28977
refl 28964
law 28979
subst 28967 28963 28893 28978 28980
+ 24321 28523
+ 28504 28538
= 28982 28983
spec 28975 28488 28976
spec 28984 28948 28985
subst 28962 28964 28894 28981 28986
refl 28958
law 28988
subst 28961 28957 28894 28987 28989
+ 24321 8
+ 5 28538
= 28991 28992
spec 28975 1 28976
spec 28993 28949 28994
subst 28956 28958 28895 28990 28995
+ 112 28609
+ 486 28997
+ 127 28612
+ 24321 28999
= 29000 28538
= 28999 1
+ 112 28608
+ 1 29003
+ 127 28611
+ 5 29005
= 29006 8
= 29005 1
+ 112 4423
+ 28488 29009
+ 127 1088
+ 28504 29011
= 29012 28523
spec 14623 4423 14624
refl 29010
law 29015
subst 29013 29009 28948 29014 29016
+ 127 28523
+ 28504 128
= 29018 29019
+ 359 8
+ 5 2244
= 29021 29022
all 29023
spec 34 112 3529
spec 29024 28488 29025
spec 29020 4423 29026
subst 29008 29010 28949 29017 29027
refl 29004
law 29029
subst 29007 29003 28949 29028 29030
spec 29024 1 29025
spec 23918 28608 29032
subst 29002 29004 28950 29031 29033
refl 28998
law 29035
subst 29001 28997 28950 29034 29036
+ 28839 1
+ 24321 128
= 29038 29039
+ 19446 5
+ 29041 1
= 29042 28971
all 29043
spec 23 486 3529
spec 29044 112 29045
spec 29040 28609 29046
subst 28947 28998 28951 29037 29047
subst 28947 28951 28895 28996 29048
refl 28943
law 29050
subst 28946 28942 28895 29049 29051
+ 28840 1
+ 28505 29038
= 29053 29054
spec 28546 28490 28547
spec 29055 28609 29056
subst 28892 28943 28896 29052 29057
subst 28892 28896 28846 28941 29058
refl 28888
law 29060
subst 28891 28887 28846 29059 29061
+ 28841 1
+ 17 29053
= 29063 29064
spec 28558 28491 28559
spec 29065 28609 29066
subst 28843 28888 28847 29062 29067
subst 28843 28847 28495 28886 29068
+ 28492 27640
+ 28841 28480
= 29071 29063
= 28480 1
* 28601 1
* 28605 5
= 29075 1
* 28600 1
+ 55 29077
* 28604 5
+ 452 29079
= 29080 1
+ 1 29077
+ 5 29079
= 29083 8
= 29079 1
* 23236 1
+ 29086 10343
* 23243 5
+ 29088 9724
= 29089 1
+ 28488 10343
+ 28504 9724
= 29092 28523
refl 29091
law 29094
subst 29093 10343 4423 22964 29095
= 29089 23142
= 29088 1
* 127 4423
* 359 1088
= 29100 1
* 4367 359
* 486 1
* 5 10343
= 29103 29104
spec 85 127 23801
spec 29105 359 29106
* 10335 359
* 7742 750
= 29109 22961
refl 29108
law 29111
subst 29110 10335 4367 10346 29112
= 1 29109
spec 23407 1 23408
spec 23814 359 29115
subst 29114 29108 29099 29116 29112
subst 29101 29108 29102 29113 29117
subst 29101 29102 28488 29107 29118
* 127 10343
* 359 9724
= 29121 10343
refl 29120
law 29123
subst 29122 10343 4423 22964 29124
spec 23422 1 23423
subst 29098 29120 29099 29125 29126
subst 29098 29099 28488 29119 29127
refl 29087
law 29129
subst 29097 29086 28488 29128 29130
subst 29090 29091 28608 29096 29131
* 28604 1
+ 23420 10360
= 29133 29134
* 28751 1
* 23362 1
+ 29137 59
= 29136 29138
all 29139
spec 80 23236 3529
spec 29140 359 29141
spec 29135 1 29142
subst 29085 29087 28608 29132 29143
refl 29082
law 29145
subst 29084 29077 28608 29144 29146
+ 1 29079
= 29080 29148
refl 29078
law 29150
subst 29149 55 1 10451 29151
subst 29081 29082 28609 29147 29152
* 28605 1
+ 55 29133
= 29154 29155
spec 10465 28600 10466
spec 29156 1 29157
subst 29076 29078 28609 29153 29158
= 28480 64
subst 29160 27078 28601 28822 28483
subst 29073 29074 28609 29159 29161
refl 29070
law 29163
subst 29072 27640 28609 29162 29164
+ 1 28480
= 28486 29166
= 28477 1
= 28477 14622
= 28476 1
= 28476 70
refl 28473
law 29172
subst 29171 27078 28601 28822 29173
subst 29170 28635 28499 28678 29174
refl 28474
law 29176
subst 29169 28473 28499 29175 29177
subst 29168 28526 28492 28562 29178
+ 28474 27640
refl 29180
law 29181
subst 29167 28474 28492 29179 29182
subst 28487 29070 28838 29165 29183
subst 28487 28838 28495 29069 29184
subst 28487 28495 28467 28837 29185
subst 28479 27640 17 28485 29186
subst 28472 28474 750 28475 29187
mp 28468 28469 29188
intro 29189
mp 28465 3529 29190
intro 29191
gen 29192
mp 28459 3529 29193
intro 29194
dne 29195
mp 28456 3529 29196
intro 29197
gen 29198
mp 707 28451 29199
intro 29200
dne 29201
mp 721 28445 29202
intro 29203
intro 29204
intro 29205
gen 29206
gen 29207
gen 29208
gen 29209
gen 29210
mp 731 28438 29211
intro 29212
* 878 386
+ 112 29214
= 29215 1
* 1 1921
* 1 17539
* 112 112
* 17 29219
* 1 29220
+ 17 17539
+ 5 29222
+ 29221 29223
+ 29218 29224
+ 29217 29225
+ 64 29226
* 5 386
+ 29228 112
* 29229 357
+ 29230 17
= 1 29231
= 29231 1
+ 29221 29222
+ 29218 29234
+ 29217 29235
+ 64 29236
+ 29237 5
* 5 23269
* 5 20083
* 127 127
* 112 29241
* 5 29242
+ 112 20083
+ 29243 29244
+ 29240 29245
+ 29239 29246
+ 2139 29247
+ 29248 17
= 29249 1
+ 29236 5
+ 64 29251
+ 29247 17
+ 2139 29253
= 29254 17538
= 29253 1
+ 29235 5
+ 29217 29257
+ 29246 17
+ 29239 29259
+ 29239 1
= 29260 29261
= 29259 1
+ 29234 5
+ 29218 29264
+ 29245 17
+ 29240 29266
+ 29240 1
= 29267 29268
= 29266 1
+ 29222 5
+ 29221 29271
+ 29244 17
+ 29243 29273
+ 29243 1
= 29274 29275
= 29273 1
+ 5 17539
+ 17 29278
+ 112 25
+ 17 113
= 29280 29281
spec 23919 5 23920
spec 29282 17539 29283
+ 17539 5
+ 17 29285
+ 20083 17
+ 112 29287
= 29288 113
+ 1 20083
= 22093 29290
spec 15 17539 3529
spec 29291 5 29292
refl 29286
law 29294
subst 29289 29285 29278 29293 29295
+ 29244 1
+ 112 22093
= 29297 29298
spec 23936 17539 23937
spec 29299 5 29300
subst 29277 29286 29279 29296 29301
subst 29277 29279 29223 29284 29302
refl 29272
law 29304
subst 29276 29271 29223 29303 29305
+ 29245 1
+ 29243 29297
= 29307 29308
* 359 359
* 127 29310
* 17 29311
+ 29312 5
+ 29313 1
+ 29312 8
= 29314 29315
all 29316
spec 23 29221 3529
spec 29317 29222 29318
spec 29309 5 29319
subst 29270 29272 29224 29306 29320
refl 29265
law 29322
subst 29269 29264 29224 29321 29323
+ 29246 1
+ 29240 29307
= 29325 29326
+ 23248 1
+ 23237 8
= 29328 29329
all 29330
spec 23 29218 3529
spec 29331 29234 29332
spec 29327 5 29333
subst 29263 29265 29225 29324 29334
refl 29258
law 29336
subst 29262 29257 29225 29335 29337
+ 29247 1
+ 29239 29325
= 29339 29340
* 17 1009
+ 29342 5
+ 29343 1
+ 29342 8
= 29344 29345
all 29346
spec 23 29217 3529
spec 29347 29235 29348
spec 29341 5 29349
subst 29256 29258 29226 29338 29350
refl 29252
law 29352
subst 29255 29251 29226 29351 29353
+ 29248 1
+ 2139 29339
= 29355 29356
+ 29285 1
+ 17539 8
= 29358 29359
all 29360
spec 23 64 3529
spec 29361 29236 29362
spec 29357 5 29363
subst 29250 29252 29227 29354 29364
= 29231 42
= 29230 1
+ 29218 17
+ 64 29368
* 29369 14618
+ 29240 112
+ 2139 29371
* 29372 23911
= 29373 1
+ 64 29217
+ 29375 29235
+ 2139 29239
+ 29377 1
+ 2139 29261
= 29378 29379
spec 29361 29217 29362
spec 29380 29235 29381
* 64 14618
* 29368 14618
+ 29383 29384
* 2139 23911
* 29371 23911
+ 29386 29387
= 29388 1
+ 29375 29384
+ 29377 29387
= 29391 29378
= 29387 1
+ 29218 29221
+ 29394 29222
+ 29240 29243
+ 29396 1
+ 29240 29275
= 29397 29398
spec 29331 29221 29332
spec 29399 29222 29400
* 29218 14618
* 17 14618
+ 29402 29403
* 29240 23911
* 112 23911
+ 29405 29406
= 29407 1
+ 29394 29403
+ 29396 29406
= 29410 29397
= 29406 1
+ 11898 17539
+ 11842 20083
= 29414 29290
refl 29413
law 29416
subst 29415 11898 17 12002 29417
spec 16182 112 16188
subst 29412 29413 29222 29418 29419
refl 29409
law 29421
subst 29411 29403 29222 29420 29422
+ 1 29406
= 29407 29424
= 29405 1
* 29218 51
* 29218 112
+ 29427 29428
* 29240 51
* 29240 127
+ 29430 29431
= 29432 1
+ 29218 29428
+ 29240 29431
= 29435 29268
= 29431 1
* 17539 112
* 1 29438
* 20083 127
* 5 29440
= 29441 59
* 20083 1
* 112 10335
= 29443 29444
spec 23298 112 23299
spec 29445 112 29446
refl 29439
law 29448
subst 29442 29438 29220 29447 29449
* 29240 1
* 5 29443
= 29451 29452
spec 85 17539 23801
spec 29453 112 29454
subst 29437 29439 29221 29450 29455
refl 29434
law 29457
subst 29436 29428 29221 29456 29458
+ 1 29431
= 29432 29460
spec 53 29218 3529
refl 29429
law 29463
subst 29461 29427 29218 29462 29464
subst 29433 29434 29394 29459 29465
* 29240 219
+ 29430 29451
= 29467 29468
* 23237 8
* 23237 5
* 23237 1
+ 29471 29472
= 29470 29473
all 29474
spec 74 29218 3529
spec 29475 51 29476
spec 29469 112 29477
subst 29426 29429 29394 29466 29478
refl 29404
law 29480
subst 29425 29402 29394 29479 29481
subst 29408 29409 29395 29423 29482
* 29371 1
+ 29451 313
= 29484 29485
* 23248 1
+ 29472 59
= 29487 29488
all 29489
spec 80 29218 3529
spec 29490 17 29491
spec 29486 14618 29492
subst 29393 29404 29395 29483 29493
subst 29393 29395 29235 29401 29494
refl 29390
law 29496
subst 29392 29384 29235 29495 29497
+ 1 29387
= 29388 29499
= 29386 1
* 64 51
* 64 112
+ 29502 29503
* 2139 51
* 2139 127
+ 29505 29506
= 29507 1
+ 64 29503
+ 2139 29506
= 29510 17538
* 2139 1
* 5 70
= 29512 29513
spec 85 5 23801
spec 29514 112 29515
refl 29509
law 29517
subst 29511 29503 29217 29516 29518
+ 1 29506
= 29507 29520
spec 53 64 3529
refl 29504
law 29523
subst 29521 29502 64 29522 29524
subst 29508 29509 29375 29519 29525
* 2139 219
+ 29505 29512
= 29527 29528
* 17539 8
* 17539 5
* 17539 1
+ 29531 29532
= 29530 29533
all 29534
spec 74 64 3529
spec 29535 51 29536
spec 29529 112 29537
subst 29501 29504 29375 29526 29538
refl 29385
law 29540
subst 29500 29383 29375 29539 29541
subst 29389 29390 29376 29498 29542
* 29372 1
+ 29512 29484
= 29544 29545
* 29285 1
+ 29532 59
= 29547 29548
all 29549
spec 80 64 3529
spec 29550 29368 29551
spec 29546 14618 29552
subst 29374 29385 29376 29543 29553
subst 29374 29376 29237 29382 29554
* 29369 231
* 29372 357
= 29557 29544
refl 29556
law 29559
subst 29558 231 14618 14653 29560
* 1 357
= 29230 29562
= 29229 1
+ 64 29218
+ 29565 17
+ 2139 29240
+ 29567 1
+ 2139 29268
= 29568 29569
spec 29361 29218 29362
spec 29570 17 29571
= 29229 17640
= 29228 1
* 1 29278
* 5 25
+ 2139 59
= 29576 29577
spec 73 5 10393
spec 29578 17539 29579
= 29228 59
= 386 1
= 386 42
spec 23805 17 23806
refl 687
law 29585
subst 29583 279 17539 29584 29586
subst 29582 29285 29278 29293 29587
refl 690
law 29589
subst 29581 687 29278 29588 29590
subst 29574 29575 29565 29580 29591
refl 691
law 29593
subst 29573 690 29565 29592 29594
subst 29564 29566 29369 29572 29595
refl 692
law 29597
subst 29563 691 29369 29596 29598
subst 29367 29556 29370 29561 29599
subst 29367 29370 29237 29555 29600
refl 693
law 29602
subst 29366 692 29237 29601 29603
subst 29233 29238 29227 29365 29604
subst 29232 693 29227 29605 29603
+ 29221 29278
+ 29218 29607
+ 29217 29608
+ 64 29609
+ 17 29610
+ 17 20083
+ 29243 29612
+ 29240 29613
+ 29239 29614
+ 2139 29615
+ 112 29616
= 29617 1
+ 17 29609
+ 64 29619
+ 112 29615
+ 2139 29621
= 29622 17538
= 29621 1
+ 17 29608
+ 29217 29625
+ 112 29614
+ 29239 29627
= 29628 29261
= 29627 1
+ 17 29607
+ 29218 29631
+ 112 29613
+ 29240 29633
= 29634 29268
= 29633 1
+ 29221 29279
+ 112 29612
+ 29243 29638
= 29639 29275
refl 29637
law 29641
subst 29640 29279 29223 29284 29642
+ 112 29275
+ 29243 113
= 29644 29645
spec 23919 29221 23920
spec 29646 29278 29647
subst 29636 29637 29224 29643 29648
refl 29632
law 29650
subst 29635 29631 29224 29649 29651
+ 112 29268
+ 29240 113
= 29653 29654
spec 23919 29218 23920
spec 29655 29607 29656
subst 29630 29632 29225 29652 29657
refl 29626
law 29659
subst 29629 29625 29225 29658 29660
+ 112 29261
+ 29239 113
= 29662 29663
spec 23919 29217 23920
spec 29664 29608 29665
subst 29624 29626 29226 29661 29666
refl 29620
law 29668
subst 29623 29619 29226 29667 29669
+ 112 17538
+ 2139 113
= 29671 29672
spec 23919 64 23920
spec 29673 29609 29674
subst 29618 29620 29227 29670 29675
= 29215 113
= 29214 1
+ 1 1209
+ 51 29679
* 29680 29278
+ 5 1969
+ 51 29682
* 29683 29612
= 29684 1
+ 29217 29394
+ 64 29686
+ 29278 29687
+ 29239 29396
+ 2139 29689
+ 29612 29690
= 29691 1
+ 29221 17539
+ 29218 29693
+ 29217 29694
+ 64 29695
+ 5 29696
+ 29243 20083
+ 29240 29698
+ 29239 29699
+ 2139 29700
+ 17 29701
= 29702 1
+ 5 29695
+ 64 29704
+ 17 29700
+ 2139 29706
= 29707 17538
= 29706 1
+ 5 29694
+ 29217 29710
+ 17 29699
+ 29239 29712
= 29713 29261
= 29712 1
+ 5 29693
+ 29218 29716
+ 17 29698
+ 29240 29718
= 29719 29268
+ 17 29275
+ 29243 25
= 29721 29722
spec 28868 29221 28869
spec 29723 17539 29724
refl 29717
law 29726
subst 29720 29716 29607 29725 29727
+ 17 29268
+ 29240 25
= 29729 29730
spec 28868 29218 28869
spec 29731 29693 29732
subst 29715 29717 29608 29728 29733
refl 29711
law 29735
subst 29714 29710 29608 29734 29736
+ 17 29261
+ 29239 25
= 29738 29739
spec 28868 29217 28869
spec 29740 29694 29741
subst 29709 29711 29609 29737 29742
refl 29705
law 29744
subst 29708 29704 29609 29743 29745
+ 17 17538
+ 2139 25
= 29747 29748
spec 28868 64 28869
spec 29749 29695 29750
subst 29703 29705 29610 29746 29751
+ 17539 29687
+ 5 29753
+ 20083 29690
+ 17 29755
= 29756 25
= 29755 1
+ 17539 29686
+ 64 29759
+ 20083 29689
+ 2139 29761
= 29762 17538
= 29761 1
+ 17539 29394
+ 29217 29765
+ 20083 29396
+ 29239 29767
= 29768 29261
= 29767 1
+ 17539 29221
+ 29218 29771
+ 20083 29243
+ 29240 29773
= 29774 29268
spec 29291 29221 29292
refl 29772
law 29777
subst 29775 29771 29693 29776 29778
+ 20083 29268
+ 29240 22093
= 29780 29781
+ 23236 8
+ 23236 1
+ 5 29784
= 29783 29785
all 29786
spec 34 17539 3529
spec 29787 29218 29788
spec 29782 29221 29789
subst 29770 29772 29694 29779 29790
refl 29766
law 29792
subst 29769 29765 29694 29791 29793
+ 20083 29261
+ 29239 22093
= 29795 29796
spec 29787 29217 29788
spec 29797 29394 29798
subst 29764 29766 29695 29794 29799
refl 29760
law 29801
subst 29763 29759 29695 29800 29802
+ 20083 17538
+ 2139 22093
= 29804 29805
spec 29787 64 29788
spec 29806 29686 29807
subst 29758 29760 29696 29803 29808
refl 29754
law 29810
subst 29757 29753 29696 29809 29811
+ 29612 1
+ 17 22093
= 29813 29814
spec 28558 17539 28559
spec 29815 29687 29816
subst 29692 29754 29697 29812 29817
subst 29692 29697 29610 29752 29818
* 51 29278
* 29679 29278
+ 29820 29821
* 51 29612
* 29682 29612
+ 29823 29824
= 29825 1
+ 29278 29821
+ 29612 29824
= 29828 29813
= 29824 1
+ 29217 29221
+ 29565 29831
+ 29239 29243
+ 29567 29833
= 29834 1
+ 29218 29831
+ 64 29836
+ 29240 29833
+ 2139 29838
= 29839 17538
+ 29240 29261
+ 29239 29268
= 29841 29842
+ 23237 1
+ 5 29844
= 29329 29845
all 29846
spec 34 29218 3529
spec 29847 29217 29848
spec 29843 29221 29849
refl 29837
law 29851
subst 29840 29836 29686 29850 29852
spec 29570 29831 29571
subst 29835 29837 29687 29853 29854
* 1209 29278
+ 29575 29856
* 5 29612
* 1969 29612
+ 29858 29859
= 29860 1
+ 29565 29856
+ 29567 29859
= 29863 29568
= 29859 1
* 1209 5
* 1209 17539
+ 29866 29867
* 1969 17
* 1969 20083
+ 29869 29870
= 29871 1
+ 29217 29867
+ 29239 29870
= 29874 29261
= 29870 1
* 112 17539
* 1 29877
* 127 20083
* 5 29879
= 29880 59
= 29879 1
* 279 112
* 385 127
= 29884 4367
refl 29883
law 29886
subst 29885 279 17539 29584 29887
= 1 29884
* 385 1
* 127 313
= 29890 29891
spec 23815 17 23816
spec 29892 112 29893
subst 29889 29883 29877 29894 29887
subst 29882 29883 29438 29888 29895
subst 29882 29438 29220 29447 29896
refl 29878
law 29898
subst 29881 29877 29220 29897 29899
spec 23800 17539 23802
subst 29876 29878 29221 29900 29901
refl 29873
law 29903
subst 29875 29867 29221 29902 29904
+ 1 29870
= 29871 29906
= 29869 1
* 1 148
* 5 146
= 29910 59
spec 23805 5 23806
refl 29909
law 29913
subst 29911 148 1921 29912 29914
spec 23800 5 23802
subst 29908 29909 29217 29915 29916
refl 29868
law 29918
subst 29907 29866 29217 29917 29919
subst 29872 29873 29831 29905 29920
* 1969 25
+ 29869 23798
= 29922 29923
* 10760 8
* 10760 5
* 10760 1
+ 29926 29927
= 29925 29928
all 29929
spec 74 1209 3529
spec 29930 5 29931
spec 29924 17539 29932
subst 29865 29868 29831 29921 29933
refl 29862
law 29935
subst 29864 29856 29831 29934 29936
+ 1 29859
= 29860 29938
refl 29857
law 29940
subst 29939 29575 29565 29580 29941
subst 29861 29862 29832 29937 29942
* 29682 1
+ 59 23798
= 29944 29945
spec 79 1209 28716
spec 29946 29278 29947
subst 29830 29857 29832 29943 29948
subst 29830 29832 29687 29855 29949
refl 29827
law 29951
subst 29829 29821 29687 29950 29952
+ 1 29824
= 29825 29954
= 29823 1
* 51 17539
+ 452 29957
* 51 20083
+ 4071 29959
= 29960 1
+ 5 29957
+ 17 29959
= 29963 25
spec 56 17539 3529
refl 29962
law 29966
subst 29964 29957 17539 29965 29967
+ 1 29959
= 29960 29969
refl 29958
law 29971
subst 29970 452 5 4278 29972
subst 29961 29962 29278 29968 29973
* 51 25
+ 4071 55
= 29975 29976
* 51 8
+ 452 55
= 29978 29979
all 29980
spec 74 51 3529
spec 29981 5 29982
spec 29977 17539 29983
subst 29956 29958 29278 29974 29984
refl 29822
law 29986
subst 29955 29820 29278 29985 29987
subst 29826 29827 29688 29953 29988
* 29683 1
+ 55 29944
= 29990 29991
spec 10465 29679 10466
spec 29992 29278 29993
subst 29685 29822 29688 29989 29994
subst 29685 29688 29610 29819 29995
* 29680 687
* 29683 386
= 29998 29990
refl 29997
law 30000
subst 29999 687 29278 29588 30001
* 1 386
= 29214 30003
= 878 1
+ 29679 51
+ 29682 51
= 30007 1
+ 51 1209
+ 1 30009
+ 5 219
= 30011 10002
spec 34 1 3529
spec 33 51 30013
spec 30012 1209 30014
+ 1209 51
+ 1 30016
+ 1969 51
+ 5 30018
= 30019 8
+ 1 1969
= 19347 30021
spec 15 1209 3529
spec 30022 51 30023
refl 30017
law 30025
subst 30020 30016 30009 30024 30026
+ 29682 1
+ 5 19347
= 30028 30029
spec 22 1209 28594
spec 30030 51 30031
subst 30008 30017 30010 30027 30032
subst 30008 30010 29680 30015 30033
s 29679
= 1 30007
+ 29679 0
s 30037
+ 29682 0
s 30039
= 30040 193
add0 29679
law 30042
refl 30038
law 30044
subst 30041 30037 29679 30043 30045
addS 29679 0
law 30047
subst 30008 30038 30035 30046 30048
refl 30006
law 30050
subst 30036 30006 30035 30049 30051
= 878 193
= 365 1
* 14618 1
* 23911 5
= 30056 1
+ 55 313
+ 452 395
= 30059 1
+ 1 313
+ 5 395
= 30062 8
refl 30061
law 30064
subst 30063 313 1209 23807 30065
+ 1 395
= 30059 30067
refl 30058
law 30069
subst 30068 55 1 10451 30070
subst 30060 30061 29679 30066 30071
* 23911 1
+ 55 10335
= 30073 30074
spec 10465 112 10466
spec 30075 1 30076
subst 30057 30058 29679 30072 30077
= 365 64
refl 236
law 30080
subst 30079 231 14618 14653 30081
subst 30054 30055 29679 30078 30082
refl 686
law 30084
subst 30053 236 29679 30083 30085
subst 30005 30035 30006 30052 30086
subst 30005 30006 29680 30034 30087
refl 688
law 30089
subst 30004 686 29680 30088 30090
subst 29678 29997 29681 30002 30091
subst 29678 29681 29610 29996 30092
refl 689
law 30094
subst 29677 688 29610 30093 30095
subst 29216 29611 29227 29676 30096
subst 29216 29227 693 29606 30097
gen 30098
gen 30099
gen 30100
gen 30101
mp 698 29213 30102
intro 30103
imp 253 28040
all 30105
imp 30106 89
all 30107
imp 30108 89
imp 204 30109
all 30110
spec 30110 1 3529
mp 92 30112 19822
intro 30113
imp 235 28040
all 30115
imp 30116 89
all 30117
imp 30118 89
imp 336 30119
imp 30110 30120
all 30121
imp 14379 676
all 30123
imp 30124 89
all 30125
imp 30126 89
imp 97 30127
ind 30110
* 6 112
s 30130
* 30131 1
* 472 0
s 30133
= 30132 30134
imp 30135 89
all 30136
imp 30137 89
imp 14379 30138
all 30139
spec 30125 0 3529
mp 30140 30141 14398
intro 30142
intro 30143
mp 30128 30129 30144
spec 27599 5 27600
mp 102 30146 27602
mp 336 30147 3529
mp 204 3529 30148
= 7 357
imp 30150 89
all 30151
imp 30152 89
* 27109 17
s 30154
= 28050 30155
imp 30156 89
all 30157
imp 30158 89
imp 30153 30159
all 30160
imp 30161 89
all 30162
imp 30163 89
* 630 5
= 30165 28237
imp 30166 89
all 30167
imp 30168 89
imp 30169 89
all 30170
* 752 5
= 30172 28248
imp 30173 89
all 30174
imp 30175 89
imp 30176 89
all 30177
imp 30178 89
imp 278 30179
imp 14687 30180
imp 27107 30181
imp 2230 30182
imp 9522 27153
imp 223 30184
all 30185
* 897 5
s 28273
= 30187 30188
imp 30189 89
all 30190
imp 30191 89
imp 30192 89
all 30193
imp 30194 89
imp 336 30195
imp 16761 30196
imp 30186 30197
imp 1451 30198
all 30199
= 59 902
imp 30201 89
all 30202
imp 30203 89
imp 614 30204
imp 223 30205
all 30206
* 930 5
* 26422 1
s 30209
= 30208 30210
imp 30211 89
all 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 336 30217
imp 625 30218
imp 30207 30219
imp 2670 30220
all 30221
all 30222
spec 646 112 3529
spec 30223 17 30224
spec 30200 17 30225
spec 30183 5 30226
mp 610 30227 3529
mp 621 30228 3529
mp 17346 30229 17372
mp 952 30230 3529
= 7 360
imp 30232 89
all 30233
imp 30234 89
* 28378 17
s 30236
= 28406 30237
imp 30238 89
all 30239
imp 30240 89
imp 30235 30241
all 30242
imp 30243 89
all 30244
imp 30245 89
= 7 1001
imp 30247 89
all 30248
imp 30249 89
* 27352 1
* 27383 17
s 30252
= 30251 30253
imp 30254 89
all 30255
imp 30256 89
imp 30250 30257
all 30258
imp 30259 89
all 30260
imp 30261 89
* 127 30237
+ 30263 17
* 28378 30264
s 30265
= 28406 30266
imp 30267 89
all 30268
imp 30269 89
imp 30235 30270
all 30271
* 17 28237
+ 30273 1
spec 30260 30274 3529
* 930 1
= 30276 5
imp 30277 89
all 30278
imp 30279 89
s 28480
* 28099 30281
* 112 30281
+ 30283 5
* 27109 30284
s 30285
= 1 30266
* 28378 1
s 30288
* 127 30289
+ 30290 1
* 28378 30291
s 30292
* 28380 30289
= 30293 30294
* 27383 1
s 30296
* 5 30297
+ 30298 1
* 27383 30299
s 30300
* 27383 5
s 30302
* 30303 30297
= 30301 30304
all 30305
spec 657 27109 3529
spec 30306 112 30307
spec 30295 5 30308
refl 30286
law 30310
subst 30287 30286 30282 30309 30311
imp 5086 89
* 28380 30237
= 28406 30314
imp 30315 89
all 30316
imp 30317 89
* 27383 359
s 30319
= 30276 30320
imp 30321 89
all 30322
imp 30323 89
* 30320 5
= 30276 30325
imp 30326 89
all 30327
imp 30328 89
imp 30324 30329
= 28330 17
imp 30331 89
all 30332
imp 30333 89
= 28330 69
imp 30335 89
all 30336
imp 30337 89
imp 30334 30338
all 30339
* 193 750
s 30341
spec 540 30342 3529
spec 30340 28099 30343
spec 30330 30281 30344
= 30251 30320
imp 30346 89
all 30347
imp 30348 89
imp 7741 30349
spec 30350 1 3529
spec 210 1 3529
spec 209 127 30352
spec 216 127 4140
mp 30235 30354 3529
mp 2296 30353 30355
mp 30313 30356 3529
mp 394 30351 30357
mp 28410 30345 30358
mp 30318 3529 30359
intro 30360
* 27383 112
s 30362
* 30320 30363
= 30251 30364
imp 30365 89
all 30366
imp 30367 89
subst 1748 1 127 3529 4808
* 1001 902
s 30370
* 30371 1
= 30372 5
imp 30373 89
all 30374
imp 30375 89
* 30281 28099
= 1 30314
* 28380 1
* 1 28380
= 30379 30380
spec 66 28099 3529
spec 30381 30281 30382
refl 30282
law 30384
subst 30378 30282 30377 30383 30385
* 26392 1
= 30387 30237
imp 30388 89
all 30389
imp 30390 89
= 30372 30363
imp 30392 89
all 30393
imp 30394 89
* 30363 5
= 30372 30396
imp 30397 89
all 30398
imp 30399 89
imp 30395 30400
* 2940 935
s 30402
* 30403 1
= 30404 17
imp 30405 89
all 30406
imp 30407 89
= 30404 69
imp 30409 89
all 30410
imp 30411 89
imp 30408 30412
all 30413
spec 540 26363 3529
spec 30414 30281 30415
spec 30401 28099 30416
* 26363 17
= 30418 30281
spec 30389 17 3529
mp 30419 30420 3529
intro 30421
mp 30391 30417 30422
subst 30376 30377 30282 30386 30423
subst 30368 127 1 30369 30424
mp 30318 3529 30425
intro 30426
mp 30313 30361 30427
intro 30428
dne 30429
subst 30280 30282 30286 30312 30430
intro 30431
gen 30432
mp 30272 30275 30433
intro 30434
mp 30262 3529 30435
intro 30436
gen 30437
mp 30168 3529 30438
intro 30439
dne 30440
mp 30246 3529 30441
intro 30442
gen 30443
mp 30171 30231 30444
intro 30445
dne 30446
mp 30164 3529 30447
intro 30448
gen 30449
mp 30108 30149 30450
intro 30451
dne 30452
intro 30453
intro 30454
gen 30455
mp 30122 30145 30456
mp 30111 30114 30457
intro 30458
intro 30459
gen 30460
gen 30461
mp 685 30104 30462
intro 30463
s 148
* 17 30465
+ 30466 5
* 112 30467
s 30468
= 30469 1
* 17 17
* 5 30471
* 1 30472
+ 3361 2139
+ 30473 30474
+ 51 30475
s 279
* 30477 30465
= 1 30478
= 30478 1
+ 51 2139
+ 51 3361
* 30481 30482
+ 51 17539
+ 51 1921
* 30484 30485
= 30486 1
+ 30473 2139
+ 30482 30488
* 5 29220
+ 30490 17539
+ 30485 30491
= 30492 1
+ 3361 30488
+ 51 30494
+ 1921 30491
+ 51 30496
= 30497 219
+ 30490 1
+ 1921 30499
+ 30490 4099
= 30500 30501
+ 23269 8
+ 5 23338
= 30503 30504
all 30505
spec 34 3361 3529
spec 30506 30473 30507
spec 30502 2139 30508
refl 30495
law 30510
subst 30498 30494 30475 30509 30511
+ 30485 1
+ 51 4099
= 30513 30514
spec 10004 3361 10005
spec 30515 30488 30516
subst 30493 30495 30476 30512 30517
* 51 30482
* 2139 30482
+ 30519 30520
* 51 30485
* 17539 30485
+ 30522 30523
= 30524 1
+ 30482 30520
+ 30485 30523
= 30527 30513
= 30523 1
+ 2139 30473
spec 17542 30473 17543
* 2139 3361
+ 29505 30532
* 17539 51
* 17539 1921
+ 30534 30535
= 30536 1
+ 2139 30532
+ 17539 30535
= 30539 17540
= 30535 1
* 1 30471
* 5 30542
* 5 29219
* 17 30544
= 30545 1
* 64 30471
spec 29514 30471 29515
* 59 30471
* 69 29219
* 1 29219
= 30550 30551
spec 66 5 3529
spec 19923 1 30553
refl 30549
law 30555
subst 30552 59 64 30554 30556
= 1 30550
* 148 1
* 112 59
= 30559 30560
all 30561
spec 86 5 3529
spec 30562 1 30563
spec 84 30471 30564
subst 30558 30549 30543 30565 30556
subst 30546 30549 30547 30557 30566
subst 30546 30547 30473 30548 30567
* 17 3361
* 5 30569
* 112 1921
* 17 30571
= 30572 70
= 30571 1
* 3361 17
* 1921 1
* 5 313
= 30576 30577
spec 85 17 23801
spec 30578 17 30579
* 70 17
* 148 112
= 30582 1209
refl 30581
law 30584
subst 30583 70 3361 19925 30585
= 1 30582
spec 23298 1 23299
spec 30561 17 30588
subst 30587 30581 30569 30589 30585
subst 30574 30581 30575 30586 30590
subst 30574 30575 30542 30580 30591
refl 30570
law 30593
subst 30573 30569 30542 30592 30594
* 17 313
= 29532 30596
spec 30562 17 30563
spec 30597 3361 30598
subst 30541 30570 30543 30595 30599
subst 30541 30543 30473 30568 30600
refl 30538
law 30602
subst 30540 30532 30473 30601 30603
+ 1 30535
= 30536 30605
spec 53 2139 3529
refl 30533
law 30608
subst 30606 29505 2139 30607 30609
subst 30537 30538 30530 30604 30610
* 17539 219
+ 30534 29532
= 30612 30613
* 20083 8
* 20083 5
+ 30616 29443
= 30615 30617
all 30618
spec 74 2139 3529
spec 30619 51 30620
spec 30614 3361 30621
subst 30529 30533 30530 30611 30622
subst 30529 30530 30488 30531 30623
refl 30526
law 30625
subst 30528 30520 30488 30624 30626
+ 1 30523
= 30524 30628
= 30522 1
* 51 51
* 51 3361
+ 30631 30632
* 51 1921
+ 30631 30634
= 30635 1
+ 51 30632
+ 51 30634
= 30638 219
spec 56 3361 3529
refl 30637
law 30641
subst 30639 30632 3361 30640 30642
+ 1 30634
= 30635 30644
spec 56 51 3529
refl 30633
law 30647
subst 30645 30631 51 30646 30648
subst 30636 30637 30482 30643 30649
* 51 219
+ 30631 55
= 30651 30652
spec 29981 51 29982
spec 30653 3361 30654
subst 30630 30633 30482 30650 30655
refl 30521
law 30657
subst 30629 30519 30482 30656 30658
subst 30525 30526 30489 30627 30659
* 30484 1
+ 55 29532
= 30661 30662
spec 10465 2139 10466
spec 30663 30482 30664
subst 30487 30521 30489 30660 30665
subst 30487 30489 30476 30518 30666
* 30481 648
* 30484 30465
= 30669 30661
= 30465 1
+ 3361 51
+ 1 1921
= 4099 30673
spec 15 3361 3529
spec 30674 51 30675
s 3361
+ 1921 51
= 1 30678
= 30678 1
+ 3361 0
s 30681
+ 1921 0
s 30683
= 30684 193
add0 3361
law 30686
refl 30682
law 30688
subst 30685 30681 3361 30687 30689
addS 3361 0
law 30691
subst 30680 30682 30677 30690 30692
refl 30672
law 30694
subst 30679 30672 30677 30693 30695
= 30465 193
refl 648
law 30698
subst 30697 70 3361 19925 30699
subst 30671 30677 30672 30696 30700
subst 30671 30672 30482 30676 30701
refl 30668
law 30703
subst 30670 648 30482 30702 30704
* 1 30465
= 30478 30706
= 30477 1
+ 2139 51
spec 17542 51 17543
s 2139
+ 17539 51
= 1 30712
= 30712 1
+ 2139 0
s 30715
+ 17539 0
s 30717
= 30718 193
add0 2139
law 30720
refl 30716
law 30722
subst 30719 30715 2139 30721 30723
addS 2139 0
law 30725
subst 30714 30716 30711 30724 30726
refl 30709
law 30728
subst 30713 30709 30711 30727 30729
= 30477 193
refl 653
law 30732
subst 30731 69 2139 17533 30733
subst 30708 30711 30709 30730 30734
subst 30708 30709 30481 30710 30735
refl 654
law 30737
subst 30707 653 30481 30736 30738
subst 30480 30668 30483 30705 30739
subst 30480 30483 30476 30667 30740
subst 30479 654 30476 30741 30738
+ 30475 51
+ 1921 17539
+ 30490 30744
+ 30745 51
= 30746 1
+ 51 30474
+ 30473 30748
+ 30490 219
+ 51 30499
= 30750 30751
* 17 29242
+ 30753 8
+ 30753 1
+ 5 30755
= 30754 30756
all 30757
spec 34 30473 3529
spec 30758 51 30759
spec 30752 30474 30760
+ 30474 51
+ 30473 30762
+ 30744 51
+ 30490 30764
= 30765 30499
= 30764 1
+ 3361 30481
+ 1921 219
= 30769 30514
spec 30506 51 30507
spec 30770 2139 30771
+ 3361 30709
+ 1921 30712
= 30774 4099
refl 30773
law 30776
subst 30775 30709 30481 30710 30777
+ 30744 1
+ 1921 17540
= 30779 30780
+ 23269 5
+ 30782 1
= 30783 30503
all 30784
spec 23 3361 3529
spec 30785 2139 30786
spec 30781 51 30787
subst 30767 30773 30768 30778 30788
subst 30767 30768 30748 30772 30789
refl 30763
law 30791
subst 30766 30762 30748 30790 30792
+ 30745 1
+ 30490 30779
= 30794 30795
+ 30753 5
+ 30797 1
= 30798 30754
all 30799
spec 23 30473 3529
spec 30800 30474 30801
spec 30796 51 30802
subst 30747 30763 30749 30793 30803
subst 30747 30749 30476 30761 30804
s 30475
= 1 30746
+ 30475 0
s 30808
+ 30745 0
s 30810
= 30811 193
add0 30475
law 30813
refl 30809
law 30815
subst 30812 30808 30475 30814 30816
addS 30475 0
law 30818
subst 30747 30809 30806 30817 30819
refl 30743
law 30821
subst 30807 30743 30806 30820 30822
= 30469 193
= 30468 1
* 1 2139
+ 30826 5
+ 1 30827
* 17 30828
* 5 17539
+ 30830 17
+ 5 30831
* 112 30832
= 30833 1
* 17 30827
+ 70 30835
* 112 30831
+ 148 30837
= 30838 1
+ 3361 30835
+ 1921 30837
= 30841 4099
= 30837 1
* 17 30826
+ 30844 69
* 112 30830
+ 30846 279
= 30847 1
+ 30473 69
+ 30490 279
= 30850 30499
refl 30849
law 30852
subst 30851 69 2139 17533 30853
= 30847 17651
= 30846 1
* 17 2139
* 1 30857
* 5 29877
= 30859 59
= 29877 1
* 2139 17
spec 30597 17 30598
* 69 17
= 29883 1209
refl 30864
law 30866
subst 30865 69 2139 17533 30867
= 1 29883
* 279 1
* 112 70
= 30870 30871
spec 23298 5 23299
spec 30872 17 30873
subst 30869 30864 30857 30874 30867
subst 30861 30864 30862 30868 30875
subst 30861 30862 30472 30863 30876
refl 30858
law 30878
subst 30860 30857 30472 30877 30879
* 3361 2139
spec 30578 2139 30579
* 70 2139
* 148 17539
= 30884 29218
refl 30883
law 30886
subst 30885 70 3361 19925 30887
= 1 30884
spec 30561 2139 30588
subst 30889 30883 30844 30890 30887
subst 30856 30883 30881 30888 30891
subst 30856 30881 30858 30882 30892
subst 30856 30858 30473 30880 30893
refl 30845
law 30895
subst 30855 30844 30473 30894 30896
subst 30848 30849 30488 30854 30897
+ 30830 1
* 112 30899
+ 30846 313
= 30900 30901
spec 16186 30826 16187
spec 30902 5 30903
subst 30843 30845 30488 30898 30904
refl 30840
law 30906
subst 30842 30835 30488 30905 30907
+ 1 30837
= 30838 30909
refl 30836
law 30911
subst 30910 70 3361 19925 30912
subst 30839 30840 30494 30908 30913
spec 16186 1 16187
spec 28659 30827 30915
subst 30834 30836 30494 30914 30916
subst 30834 30494 30475 30509 30917
= 30468 313
= 30467 1
+ 30827 1
+ 30831 5
= 30922 1
+ 30826 13
+ 30830 8
+ 5 30899
= 30925 30926
* 17 20083
+ 30928 8
+ 30928 1
+ 5 30930
= 30929 30931
all 30932
spec 34 30826 3529
spec 30933 1 30934
spec 30927 5 30935
+ 30826 8
+ 30830 18
= 30938 30899
refl 30937
law 30940
subst 30939 8 13 28827 30941
+ 30831 1
+ 30830 25
= 30943 30944
+ 30928 5
+ 30946 1
= 30947 30929
all 30948
spec 23 30826 3529
spec 30949 5 30950
spec 30945 1 30951
subst 30923 30937 30924 30942 30952
subst 30923 30924 30828 30936 30953
= 30467 13
= 30466 1
* 5 30482
* 17 30485
= 30958 1
+ 5 30826
spec 10056 30826 10057
* 5 3361
+ 10375 30962
* 17 1921
+ 11898 30964
= 30965 1
+ 5 30962
+ 17 30964
= 30968 25
= 30964 1
* 64 17
spec 29514 17 29515
* 59 17
* 69 112
= 30974 1209
refl 30973
law 30976
subst 30975 59 64 30554 30977
= 1 30974
spec 84 17 30564
subst 30979 30973 30962 30980 30977
subst 30970 30973 30971 30978 30981
subst 30970 30971 30826 30972 30982
refl 30967
law 30984
subst 30969 30962 30826 30983 30985
+ 1 30964
= 30965 30987
refl 30963
law 30989
subst 30988 10375 5 23621 30990
subst 30966 30967 30960 30986 30991
spec 28675 3361 28676
subst 30959 30963 30960 30992 30993
subst 30959 30960 30827 30961 30994
= 30466 70
refl 649
law 30997
subst 30996 648 30482 30702 30998
subst 30956 30957 30827 30995 30999
refl 650
law 31001
subst 30955 649 30827 31000 31002
subst 30920 30921 30828 30954 31003
refl 651
law 31005
subst 30919 650 30828 31004 31006
subst 30825 30829 30475 30918 31007
refl 652
law 31009
subst 30824 651 30475 31008 31010
subst 30470 30806 30743 30823 31011
subst 30470 30743 30476 30805 31012
subst 30470 30476 654 30742 31013
gen 31014
gen 31015
gen 31016
mp 658 30464 31017
intro 31018
* 25751 5
* 26363 1
s 31021
= 31020 31022
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
all 31027
imp 31028 89
= 58 359
imp 31030 89
all 31031
spec 27106 193 3529
spec 229 1 3529
mp 229 31033 31034
imp 848 186
imp 15917 31036
spec 14388 17 14389
spec 31037 112 31038
+ 193 5
= 31040 17
spec 251 5 3529
+ 6 17
= 31043 1
+ 51 13
+ 168 5
= 1 31046
= 31046 1
+ 10039 5
= 31049 1
+ 51 18
= 31051 219
refl 10002
law 31053
subst 31052 8 13 28827 31054
+ 10039 1
+ 51 25
= 31056 31057
spec 10004 5 10005
spec 31058 1 31059
subst 31050 10002 31045 31055 31060
= 31046 13
refl 7
law 31063
subst 31062 6 10000 10075 31064
subst 31048 10001 31045 31061 31065
subst 31047 7 31045 31066 31064
+ 219 5
spec 10004 1 10005
spec 10003 5 31069
= 31043 42
refl 31040
law 31072
subst 31071 193 219 19873 31073
subst 31044 31068 31045 31070 31074
subst 31044 31045 7 31067 31075
subst 31044 7 17 3529 31076
mp 31041 31042 31077
intro 31078
mp 253 31039 31079
mp 16698 31080 3529
mp 278 31035 31081
* 27243 5
s 30387
= 31083 31084
imp 31085 89
all 31086
imp 31087 89
imp 31088 89
all 31089
imp 31090 89
* 25751 1
* 25750 25750
* 25750 31093
s 31094
= 31092 31095
imp 31096 89
all 31097
= 219 25750
imp 31099 89
all 31100
imp 31101 89
spec 598 626 3529
= 219 365
imp 31104 89
all 31105
imp 31106 89
imp 223 31107
imp 28186 31108
spec 528 168 3529
spec 31109 359 31110
mp 19191 31111 28216
mp 1451 31112 3529
mp 31102 31103 31113
* 360 902
s 31115
* 31116 5
s 30372
= 31117 31118
imp 31119 89
all 31120
imp 31121 89
imp 31122 89
all 31123
imp 31124 89
* 357 17
* 357 27242
* 31126 31127
+ 31128 5
* 27243 31129
= 31130 31084
imp 31131 89
all 31132
imp 31133 89
* 231 25750
* 8497 31135
+ 31136 1
spec 31123 31137 3529
* 25751 31137
* 26363 31136
s 31140
= 31139 31141
spec 31132 31136 3529
= 31130 1
* 25751 31136
+ 31145 31092
* 27243 31128
+ 31147 31083
= 31148 1
+ 31145 31095
* 27242 27242
* 27242 31151
s 31152
+ 31147 31153
= 31154 1
* 751 31136
s 31156
+ 31145 31157
* 26301 31128
s 31159
+ 31147 31160
= 31161 1
+ 25751 751
* 31163 31136
s 31164
+ 27243 26301
* 31166 31128
s 31167
* 1 31128
s 31169
= 31168 31170
= 1 26392
= 26392 1
+ 231 168
* 31174 750
s 31175
+ 357 231
* 31177 757
s 31178
= 31179 1
+ 25750 751
s 31181
= 1 31166
+ 27243 1
+ 27242 1
s 31185
= 31184 31186
spec 11 25750 3529
spec 31187 751 31188
refl 31163
law 31190
subst 31183 31163 31182 31189 31191
= 31179 193
* 31177 1
+ 368 236
= 31194 31195
+ 360 5
* 31197 1
+ 27821 59
= 31198 31199
all 31200
spec 80 231 3529
spec 31201 168 31202
spec 31196 750 31203
refl 31176
law 31205
subst 31193 31175 31181 31204 31206
subst 31180 31182 31163 31192 31207
s 23695
= 26392 31209
+ 231 17
s 31211
= 1 31177
addS 231 17
law 31214
refl 31174
law 31216
subst 31213 31174 31212 31215 31217
= 360 193
+ 357 112
= 1 31220
refl 31211
law 31222
subst 31221 31211 127 3529 31223
refl 357
law 31225
subst 31219 127 31211 31224 31226
subst 28800 31212 31174 31218 31227
refl 26363
law 31229
subst 31210 357 31174 31228 31230
subst 31173 31176 31163 31208 31231
subst 31172 26363 31163 31232 31230
refl 31165
law 31234
subst 31171 31163 26363 31233 31235
+ 31145 31156
s 31237
+ 31147 31159
s 31239
= 31240 193
= 1 31167
* 31166 1
* 27243 1
* 26301 1
+ 31244 31245
= 31243 31246
+ 31116 5
* 31248 1
* 31116 1
+ 31250 59
= 31249 31251
all 31252
spec 80 25751 3529
spec 31253 751 31254
spec 31247 31136 31255
refl 31164
law 31257
subst 31242 31164 31237 31256 31258
refl 31238
law 31260
subst 31241 31237 31164 31259 31261
addS 31145 31156
law 31263
subst 31162 31238 31165 31262 31264
subst 31162 31165 31141 31236 31265
+ 31147 193
= 31154 31267
= 1 31159
= 31159 1
* 168 8497
* 750 31135
* 31271 31272
* 757 31127
* 1 31274
= 31275 31152
* 231 31126
= 1 31277
= 31277 1
* 168 5
* 231 31280
* 231 17
* 357 31282
= 31283 368
refl 31281
law 31285
subst 31284 31280 750 3529 31286
+ 30830 1921
+ 2139 31288
+ 5 31289
= 1 31283
= 31283 1
+ 5 2139
* 14618 31293
* 23911 29222
= 31295 1
+ 31293 31288
+ 29222 1
+ 17 17540
= 31298 31299
spec 28558 2139 28559
spec 31300 31288 31301
* 51 31293
* 112 31293
+ 31303 31304
* 51 29222
* 127 29222
+ 31306 31307
= 31308 1
+ 31293 31304
+ 29222 31307
= 31311 31298
= 31307 1
+ 1921 30830
= 23338 23270
spec 15 1921 3529
spec 31315 30830 31316
* 112 2139
+ 148 31318
* 127 17539
+ 146 31320
= 31321 1
+ 1921 31318
+ 23269 31320
= 31324 23338
= 31320 1
* 5 279
* 17 385
= 31328 70
refl 31327
law 31330
subst 31329 279 17539 29584 31331
* 1921 17
* 23269 1
* 17 10335
= 31334 31335
spec 30562 112 30563
spec 31336 17 31337
* 148 17
* 146 112
= 31340 1209
refl 31339
law 31342
subst 31341 148 1921 29912 31343
= 1 31340
* 146 1
* 127 70
= 31346 31347
spec 23815 5 23816
spec 31348 17 31349
subst 31345 31339 31318 31350 31343
subst 31326 31339 31333 31344 31351
subst 31326 31333 31327 31338 31352
subst 31326 31327 30830 31332 31353
refl 31323
law 31355
subst 31325 31318 30830 31354 31356
+ 1 31320
= 31321 31358
refl 31319
law 31360
subst 31359 148 1921 29912 31361
subst 31322 31323 31314 31357 31362
* 127 25
+ 146 10335
= 31364 31365
all 10358
spec 74 112 3529
spec 31367 5 31368
spec 31366 2139 31369
subst 31313 31319 31314 31363 31370
subst 31313 31314 31288 31317 31371
refl 31310
law 31373
subst 31312 31304 31288 31372 31374
+ 1 31307
= 31308 31376
= 31306 1
* 51 2139
+ 452 31379
+ 4071 29957
= 31381 1
+ 5 31379
+ 17 29957
= 31384 25
spec 56 2139 3529
refl 31383
law 31387
subst 31385 31379 2139 31386 31388
+ 1 29957
= 31381 31390
refl 31380
law 31392
subst 31391 452 5 4278 31393
subst 31382 31383 31293 31389 31394
spec 29977 2139 29983
subst 31378 31380 31293 31395 31396
refl 31305
law 31398
subst 31377 31303 31293 31397 31399
subst 31309 31310 31297 31375 31400
spec 30075 31293 30076
subst 31296 31305 31297 31401 31402
subst 31296 31297 31290 31302 31403
* 14618 31280
* 23911 31282
= 31406 30073
= 31282 1
* 10039 5
* 14618 17
= 31410 1
+ 452 69
+ 4071 279
= 31413 1
+ 5 69
+ 17 279
= 31416 25
refl 31415
law 31418
subst 31417 69 2139 17533 31419
= 31413 17651
refl 31412
law 31422
subst 31421 452 5 4278 31423
subst 31414 31415 31293 31420 31424
= 30055 30058
spec 10465 17 10466
spec 31426 5 31427
subst 31411 31412 31293 31425 31428
= 31282 3361
refl 31280
law 31431
subst 31430 168 10039 23901 31432
subst 31408 31409 31293 31429 31433
refl 31405
law 31435
subst 31407 31280 31293 31434 31436
* 1 31282
= 31283 31438
subst 31439 231 14618 14653 31286
subst 31292 31405 31294 31437 31440
subst 31292 31294 31290 31404 31441
subst 31291 31281 31290 31442 31286
+ 5 1921
* 10039 31444
+ 17 23269
* 14618 31446
= 31447 1
+ 2139 30830
+ 31444 31449
+ 17539 30928
+ 31446 31451
= 31452 1
+ 1921 31449
+ 5 31454
+ 23269 31451
+ 17 31456
= 31457 25
= 31456 1
+ 2139 31314
+ 23269 30928
+ 17539 31461
= 31462 17540
refl 31460
law 31464
subst 31463 31314 31288 31317 31465
+ 23269 17540
+ 17539 23338
= 31467 31468
+ 1009 8
+ 5 23339
= 31470 31471
all 31472
spec 34 1921 3529
spec 31473 2139 31474
spec 31469 30830 31475
subst 31459 31460 31289 31466 31476
refl 31455
law 31478
subst 31458 31454 31289 31477 31479
+ 31446 1
+ 17 23338
= 31481 31482
spec 28558 1921 28559
spec 31483 31449 31484
subst 31453 31455 31290 31480 31485
* 51 31444
* 17 31444
+ 31487 31488
* 51 31446
* 112 31446
+ 31490 31491
= 31492 1
+ 31444 31488
+ 31446 31491
= 31495 31481
= 31491 1
+ 69 30964
* 112 23269
+ 279 31499
= 31500 1
+ 2139 30964
+ 17539 31499
= 31503 17540
= 31499 1
* 2139 112
spec 30597 112 30598
* 279 127
= 31508 4367
refl 30974
law 31510
subst 31509 69 2139 17533 31511
= 1 31508
spec 30872 112 30873
subst 31513 30974 30964 31514 31511
subst 31505 30974 31506 31512 31515
subst 31505 31506 30830 31507 31516
refl 31502
law 31518
subst 31504 30964 30830 31517 31519
+ 1 31499
= 31500 31521
refl 31498
law 31523
subst 31522 69 2139 17533 31524
subst 31501 31502 31449 31520 31525
* 112 25
+ 279 313
= 31527 31528
spec 16186 5 16187
spec 31529 1921 31530
subst 31497 31498 31449 31526 31531
refl 31494
law 31533
subst 31496 31488 31449 31532 31534
+ 1 31491
= 31492 31536
= 31490 1
+ 452 30634
* 51 23269
+ 4071 31540
= 31541 1
+ 5 30634
+ 17 31540
= 31544 25
spec 56 1921 3529
refl 31543
law 31547
subst 31545 30634 1921 31546 31548
+ 1 31540
= 31541 31550
refl 31539
law 31552
subst 31551 452 5 4278 31553
subst 31542 31543 31444 31549 31554
spec 29977 1921 29983
subst 31538 31539 31444 31555 31556
refl 31489
law 31558
subst 31537 31487 31444 31557 31559
subst 31493 31494 31450 31535 31560
spec 31426 31444 31427
subst 31448 31489 31450 31561 31562
subst 31448 31450 31290 31486 31563
* 10039 8497
* 14618 31126
= 31566 30055
= 31126 1
* 14618 5
* 23911 17
= 31570 1
+ 452 148
+ 4071 146
= 31573 1
+ 5 148
+ 17 146
= 31576 25
refl 31575
law 31578
subst 31577 148 1921 29912 31579
+ 1 146
= 31573 31581
refl 31572
law 31583
subst 31582 452 5 4278 31584
subst 31574 31575 31444 31580 31585
spec 30075 5 30076
subst 31571 31572 31444 31586 31587
= 31126 3361
refl 8497
law 31590
subst 31589 231 14618 14653 31591
subst 31568 31569 31444 31588 31592
refl 31565
law 31594
subst 31567 8497 31444 31593 31595
* 1 31126
= 31277 31597
refl 31271
law 31599
subst 31598 168 10039 23901 31600
subst 31279 31565 31445 31596 31601
subst 31279 31445 31290 31564 31602
subst 31279 31290 31281 31443 31603
subst 31279 31281 25750 31287 31604
subst 31278 31271 25750 31605 31600
* 27242 1
= 31607 31152
= 1 31274
= 31274 1
* 750 231
* 31611 25750
* 757 357
* 31613 27242
* 1 27242
= 31614 31615
= 11596 23695
spec 66 750 3529
spec 31617 231 31618
refl 31612
law 31620
subst 31616 31611 25750 31619 31621
= 1 31614
* 31613 1
* 757 368
= 31624 31625
* 12093 1
* 902 59
= 31627 31628
all 31629
spec 86 750 3529
spec 31630 231 31631
spec 31626 25750 31632
subst 31623 31612 31272 31633 31621
subst 31610 31612 31093 31622 31634
refl 31272
law 31636
subst 31609 31272 31093 31635 31637
refl 31094
law 31639
subst 31608 31093 31272 31638 31640
subst 31276 25750 31271 31606 31641
* 31126 1
* 26301 31643
* 31277 11596
= 31644 31645
* 26347 59
* 365 11621
= 31647 31648
all 31649
* 24431 59
* 1182 70
= 31651 31652
all 31653
all 31654
spec 605 168 3529
spec 31655 750 31656
spec 31650 8497 31657
spec 31646 31135 31658
subst 31270 31273 31094 31642 31659
refl 31156
law 31661
subst 31269 31156 31094 31660 31662
refl 31150
law 31664
subst 31268 31094 31156 31663 31665
subst 31155 31158 31141 31266 31666
+ 31147 1
= 31148 31668
refl 31146
law 31670
subst 31669 31092 31095 3529 31671
subst 31149 31150 31141 31667 31672
+ 31128 1
* 27243 31674
+ 31147 31244
= 31675 31676
* 31116 8
+ 31117 31250
= 31678 31679
all 31680
spec 74 25751 3529
spec 31681 31136 31682
spec 31677 1 31683
subst 31144 31146 31141 31673 31684
mp 31142 31143 31685
intro 31686
mp 31134 31138 31687
intro 31688
mp 31125 3529 31689
intro 31690
gen 31691
mp 31098 31114 31692
intro 31693
dne 31694
mp 31091 3529 31695
intro 31696
gen 31697
mp 31032 31082 31698
intro 31699
dne 31700
mp 31029 3529 31701
intro 31702
gen 31703
mp 335 3529 31704
intro 31705
dne 31706
intro 31707
intro 31708
intro 31709
intro 31710
gen 31711
gen 31712
gen 31713
gen 31714
mp 647 31019 31715
intro 31716
* 385 69
= 31718 1
* 112 83
* 112 69
* 127 31721
= 31722 1
* 112 29513
* 146 148
= 1 31725
spec 31348 70 31349
refl 601
law 31728
subst 31726 601 31724 31727 31729
= 31722 10335
= 31721 1
* 17 148
= 1 31733
= 31733 1
= 31733 70
refl 29513
law 31737
subst 31736 70 3361 19925 31738
subst 31735 30962 30826 30983 31739
subst 31734 29513 30826 31740 31738
* 17 64
= 31318 1
* 1 69
= 31327 59
refl 31744
law 31746
subst 31745 69 2139 17533 31747
* 3361 5
spec 30578 5 30579
* 70 5
= 31339 3361
refl 31751
law 31753
subst 31752 70 3361 19925 31754
= 1 31339
spec 30561 5 30588
subst 31756 31751 31742 31757 31754
subst 31743 31751 31749 31755 31758
subst 31743 31749 31744 31750 31759
subst 31743 31744 30826 31748 31760
= 31721 313
refl 83
law 31763
subst 31762 59 64 30554 31764
subst 31732 31742 30826 31761 31765
subst 31732 30826 29513 31741 31766
refl 31720
law 31768
subst 31731 83 29513 31767 31769
subst 31723 31724 601 31730 31770
spec 29892 59 29893
subst 31719 31720 601 31771 31772
gen 31773
gen 31774
gen 31775
gen 31776
mp 606 31717 31777
intro 31778
spec 224 1 3529
mp 223 31780 3529
* 168 1
* 17 30471
s 31783
= 31782 31784
imp 31785 89
all 31786
imp 31787 89
s 59
* 6 31789
= 31790 593
spec 31786 31789 3529
s 64
* 193 31793
* 1 1
* 1 31795
s 31796
= 31794 31797
* 6 5
s 31799
* 19058 31800
= 31801 1
+ 31795 31796
+ 31795 31803
+ 31795 31804
+ 1 31805
+ 1 31806
+ 1 31807
+ 51 31808
+ 51 31809
* 193 193
* 193 31811
s 31812
* 6 6
* 6 31814
s 31815
= 1 31816
= 31816 1
+ 31809 51
+ 591 592
+ 591 31820
+ 591 31821
+ 5 31822
+ 5 31823
+ 5 31824
+ 51 31825
+ 31826 51
= 31827 1
+ 31808 51
+ 51 31829
+ 31825 51
+ 51 31831
= 31832 219
= 31831 1
+ 51 31807
+ 1 31835
spec 30012 31807 30014
+ 31807 51
+ 1 31838
+ 31824 51
+ 5 31840
= 31841 8
= 31840 1
+ 51 31806
+ 1 31844
spec 30012 31806 30014
+ 31806 51
+ 1 31847
+ 31823 51
+ 5 31849
= 31850 8
= 31849 1
+ 51 31805
+ 1 31853
spec 30012 31805 30014
+ 31805 51
+ 1 31856
+ 31822 51
+ 5 31858
= 31859 8
= 31858 1
+ 51 31804
+ 31795 31862
+ 591 219
+ 591 1
+ 51 31865
= 31864 31866
+ 30471 8
+ 30471 1
+ 5 31869
= 31868 31870
all 31871
spec 34 31795 3529
spec 31872 51 31873
spec 31867 31804 31874
+ 31804 51
+ 31795 31876
+ 31821 51
+ 591 31878
= 31879 31865
= 31878 1
+ 51 31803
+ 31795 31882
spec 31867 31803 31874
+ 31803 51
+ 31795 31885
+ 31820 51
+ 591 31887
= 31888 31865
= 31887 1
+ 51 31796
+ 31795 31891
spec 31867 31796 31874
+ 31796 51
+ 31795 31894
+ 592 51
+ 591 31896
= 31897 31865
+ 592 1
+ 1 592
= 31899 31900
spec 15 31796 3529
spec 31901 51 31902
refl 31895
law 31904
subst 31898 31894 31891 31903 31905
+ 31820 1
+ 591 31899
= 31907 31908
+ 30471 5
+ 31910 1
= 31911 31868
all 31912
spec 23 31795 3529
spec 31913 31796 31914
spec 31909 51 31915
subst 31890 31895 31892 31906 31916
subst 31890 31892 31882 31893 31917
refl 31886
law 31919
subst 31889 31885 31882 31918 31920
+ 31821 1
+ 591 31907
= 31922 31923
spec 31913 31803 31914
spec 31924 51 31925
subst 31881 31886 31883 31921 31926
subst 31881 31883 31862 31884 31927
refl 31877
law 31929
subst 31880 31876 31862 31928 31930
+ 31822 1
+ 591 31922
= 31932 31933
spec 31913 31804 31914
spec 31934 51 31935
subst 31861 31877 31863 31931 31936
subst 31861 31863 31853 31875 31937
refl 31857
law 31939
subst 31860 31856 31853 31938 31940
+ 31823 1
+ 5 31932
= 31942 31943
spec 22 31805 28594
spec 31944 51 31945
subst 31852 31857 31854 31941 31946
subst 31852 31854 31844 31855 31947
refl 31848
law 31949
subst 31851 31847 31844 31948 31950
+ 31824 1
+ 5 31942
= 31952 31953
spec 22 31806 28594
spec 31954 51 31955
subst 31843 31848 31845 31951 31956
subst 31843 31845 31835 31846 31957
refl 31839
law 31959
subst 31842 31838 31835 31958 31960
+ 31825 1
+ 5 31952
= 31962 31963
spec 22 31807 28594
spec 31964 51 31965
subst 31834 31839 31836 31961 31966
subst 31834 31836 31809 31837 31967
refl 31830
law 31969
subst 31833 31829 31809 31968 31970
+ 31826 1
+ 51 31962
= 31972 31973
spec 10004 31808 10005
spec 31974 51 31975
subst 31828 31830 31810 31971 31976
s 31809
= 1 31827
+ 31809 0
s 31980
+ 31826 0
s 31982
= 31983 193
add0 31809
law 31985
refl 31981
law 31987
subst 31984 31980 31809 31986 31988
addS 31809 0
law 31990
subst 31828 31981 31978 31989 31991
refl 31819
law 31993
subst 31979 31819 31978 31992 31994
= 31816 193
= 31815 1
+ 1 31795
+ 1 31998
+ 51 31999
* 219 32000
+ 5 591
+ 5 32002
+ 51 32003
* 10000 32004
= 32005 1
+ 1 31804
+ 32000 32007
+ 5 31821
+ 32004 32009
= 32010 1
+ 31999 32007
+ 51 32012
+ 32003 32009
+ 51 32014
= 32015 219
= 32014 1
+ 31998 32007
+ 1 32018
+ 32002 32009
+ 5 32020
= 32021 8
= 32020 1
+ 31795 32007
+ 1 32024
+ 591 32009
+ 5 32026
= 32027 8
+ 591 8
+ 5 31865
= 32029 32030
spec 31872 1 31873
spec 32031 31804 32032
refl 32025
law 32034
subst 32028 32024 31806 32033 32035
+ 32002 1
= 32037 32030
spec 22 31795 28594
spec 32038 32007 32039
subst 32023 32025 31807 32036 32040
refl 32019
law 32042
subst 32022 32018 31807 32041 32043
+ 32003 1
+ 5 32037
= 32045 32046
spec 22 31998 28594
spec 32047 32007 32048
subst 32017 32019 31808 32044 32049
refl 32013
law 32051
subst 32016 32012 31808 32050 32052
+ 32004 1
+ 51 32045
= 32054 32055
spec 10004 31999 10005
spec 32056 32007 32057
subst 32011 32013 31809 32053 32058
* 51 32000
* 1 32000
+ 32060 32061
* 51 32004
* 5 32004
+ 32063 32064
= 32065 1
+ 32000 32061
+ 32004 32064
= 32068 32054
= 32064 1
* 1 31999
+ 52 32071
* 5 32003
+ 10375 32073
= 32074 1
+ 1 32071
+ 5 32073
= 32077 8
= 32073 1
* 1 31998
+ 31795 32080
* 5 32002
+ 591 32082
= 32083 31865
* 5 8
+ 591 59
= 32085 32086
spec 73 1 10393
spec 32087 31795 32088
refl 32081
law 32090
subst 32084 32080 31803 32089 32091
spec 32087 31998 32088
subst 32079 32081 31804 32092 32093
refl 32076
law 32095
subst 32078 32071 31804 32094 32096
+ 1 32073
= 32074 32098
refl 32072
law 32100
subst 32099 52 1 3530 32101
subst 32075 32076 32007 32097 32102
spec 10392 31999 10394
subst 32070 32072 32007 32103 32104
refl 32067
law 32106
subst 32069 32061 32007 32105 32107
+ 1 32064
= 32065 32109
= 32063 1
* 51 31999
+ 30631 32112
* 51 32003
+ 30631 32114
= 32115 1
+ 51 32112
+ 51 32114
= 32118 219
= 32114 1
* 51 31998
+ 55 32121
* 51 32002
+ 452 32123
= 32124 1
+ 1 32121
+ 5 32123
= 32127 8
= 32123 1
* 51 31795
+ 55 32130
* 51 591
+ 452 32132
= 32133 1
+ 1 32130
+ 5 32132
= 32136 8
spec 56 31795 3529
refl 32135
law 32139
subst 32137 32130 31795 32138 32140
+ 1 32132
= 32133 32142
refl 32131
law 32144
subst 32143 55 1 10451 32145
subst 32134 32135 31998 32141 32146
spec 29981 1 29982
spec 29980 31795 32148
subst 32129 32131 31998 32147 32149
refl 32126
law 32151
subst 32128 32121 31998 32150 32152
+ 1 32123
= 32124 32154
refl 32122
law 32156
subst 32155 55 1 10451 32157
subst 32125 32126 31999 32153 32158
spec 29980 31998 32148
subst 32120 32122 31999 32159 32160
refl 32117
law 32162
subst 32119 32112 31999 32161 32163
+ 1 32114
= 32115 32165
refl 32113
law 32167
subst 32166 30631 51 30646 32168
subst 32116 32117 32000 32164 32169
spec 30653 31999 30654
subst 32111 32113 32000 32170 32171
refl 32062
law 32173
subst 32110 32060 32000 32172 32174
subst 32066 32067 32008 32108 32175
spec 10465 1 10466
spec 10464 32000 32177
subst 32006 32062 32008 32176 32178
subst 32006 32008 31809 32059 32179
* 219 31811
* 10000 31814
= 32182 10462
= 31814 1
* 219 219
* 10000 10000
= 32186 1
+ 219 31998
spec 10003 31998 31069
* 1 219
+ 30651 32190
* 51 10000
* 5 10000
+ 32192 32193
= 32194 1
+ 219 32190
+ 10000 32193
= 32197 10001
= 32193 1
+ 52 31795
+ 10375 591
+ 1 591
= 32201 32202
refl 32200
law 32204
subst 32203 52 1 3530 32205
spec 10392 1 10394
subst 32199 32200 31998 32206 32207
refl 32196
law 32209
subst 32198 32190 31998 32208 32210
+ 1 32193
= 32194 32212
= 32192 1
+ 30631 452
= 32215 1
+ 51 55
+ 51 452
= 32218 219
refl 32217
law 32220
subst 32219 55 1 10451 32221
= 32215 10455
refl 30652
law 32224
subst 32223 30631 51 30646 32225
subst 32216 32217 219 32222 32226
spec 30653 1 30654
subst 32214 30652 219 32227 32228
refl 32191
law 32230
subst 32213 30651 219 32229 32231
subst 32195 32196 32188 32211 32232
spec 10464 219 32177
subst 32187 32191 32188 32233 32234
subst 32187 32188 32000 32189 32235
* 219 193
* 10000 6
= 32238 10462
refl 32237
law 32240
subst 32239 193 219 19873 32241
* 1 6
= 31814 32243
refl 31811
law 32245
subst 32244 193 219 19873 32246
subst 32184 32237 32185 32242 32247
subst 32184 32185 32000 32236 32248
refl 32181
law 32250
subst 32183 31811 32000 32249 32251
* 1 31814
= 31815 32253
refl 31812
law 32255
subst 32254 193 219 19873 32256
subst 31997 32181 32001 32252 32257
subst 31997 32001 31809 32180 32258
refl 31813
law 32260
subst 31996 31812 31809 32259 32261
subst 31818 31978 31819 31995 32262
subst 31818 31819 31810 31977 32263
subst 31817 31813 31810 32264 32261
+ 51 219
+ 51 31998
* 32266 32267
+ 51 10000
+ 51 32002
* 32269 32270
= 32271 1
+ 1 32007
+ 51 32273
+ 32267 32274
+ 5 32009
+ 51 32276
+ 32270 32277
= 32278 1
+ 31998 32274
+ 51 32280
+ 32002 32277
+ 51 32282
= 32283 219
= 32282 1
+ 31795 32274
+ 1 32286
+ 591 32277
+ 5 32288
= 32289 8
= 32288 1
+ 31795 32273
+ 51 32292
+ 591 32276
+ 51 32294
= 32295 219
= 32294 1
spec 32031 32007 32032
subst 32297 32025 31807 32036 32298
refl 32293
law 32300
subst 32296 32292 31807 32299 32301
spec 31867 32273 31874
subst 32291 32293 31835 32302 32303
refl 32287
law 32305
subst 32290 32286 31835 32304 32306
spec 32038 32274 32039
subst 32285 32287 31836 32307 32308
subst 32285 31836 31809 31837 32309
refl 32281
law 32311
subst 32284 32280 31809 32310 32312
+ 32270 1
+ 51 32037
= 32314 32315
spec 10004 31998 10005
spec 32316 32274 32317
subst 32279 32281 31810 32313 32318
* 51 32267
* 219 32267
+ 32320 32321
* 51 32270
* 10000 32270
+ 32323 32324
= 32325 1
+ 32267 32321
+ 32270 32324
= 32328 32314
= 32324 1
+ 1 31803
+ 32267 32331
+ 5 31820
+ 32270 32333
= 32334 1
+ 31998 32331
+ 51 32336
+ 32002 32333
+ 51 32338
= 32339 219
= 32338 1
+ 31795 32331
+ 1 32342
+ 591 32333
+ 5 32344
= 32345 8
spec 32031 31803 32032
refl 32343
law 32348
subst 32346 32342 32007 32347 32349
spec 32038 32331 32039
subst 32341 32343 32273 32350 32351
refl 32337
law 32353
subst 32340 32336 32273 32352 32354
spec 32316 32331 32317
subst 32335 32337 32274 32355 32356
* 1 32267
+ 32320 32358
* 5 32270
+ 32323 32360
= 32361 1
+ 32267 32358
+ 32270 32360
= 32364 32314
= 32360 1
+ 52 32080
+ 10375 32082
= 32368 1
+ 1 32080
+ 5 32082
= 32371 8
refl 32370
law 32373
subst 32372 32080 31803 32089 32374
+ 1 32082
= 32368 32376
refl 32367
law 32378
subst 32377 52 1 3530 32379
subst 32369 32370 32331 32375 32380
spec 10392 31998 10394
subst 32366 32367 32331 32381 32382
refl 32363
law 32384
subst 32365 32358 32331 32383 32385
+ 1 32360
= 32361 32387
= 32323 1
+ 30631 32121
+ 30631 32123
= 32391 1
+ 51 32121
+ 51 32123
= 32394 219
refl 32393
law 32396
subst 32395 32121 31998 32150 32397
= 32391 32154
refl 32390
law 32400
subst 32399 30631 51 30646 32401
subst 32392 32393 32267 32398 32402
spec 30653 31998 30654
subst 32389 32390 32267 32403 32404
refl 32359
law 32406
subst 32388 32320 32267 32405 32407
subst 32362 32363 32332 32386 32408
spec 10464 32267 32177
subst 32330 32359 32332 32409 32410
subst 32330 32332 32274 32357 32411
refl 32327
law 32413
subst 32329 32321 32274 32412 32414
+ 1 32324
= 32325 32416
refl 32322
law 32418
subst 32417 32320 32267 32405 32419
subst 32326 32327 32275 32415 32420
* 32269 1
+ 55 10462
= 32422 32423
spec 10465 219 10466
spec 32424 32267 32425
subst 32272 32322 32275 32421 32426
subst 32272 32275 31810 32319 32427
* 193 1
s 32429
* 32266 32430
* 32269 31800
= 32432 32422
= 31800 1
+ 31998 51
+ 32002 51
= 32436 1
+ 51 31795
+ 1 32438
spec 30012 31795 30014
+ 31795 51
+ 1 32441
+ 591 51
+ 5 32443
= 32444 8
= 31865 32202
spec 15 31795 3529
spec 32446 51 32447
refl 32442
law 32449
subst 32445 32441 32438 32448 32450
spec 32038 51 32039
subst 32437 32442 32439 32451 32452
subst 32437 32439 32267 32440 32453
s 31998
= 1 32436
+ 31998 0
s 32457
+ 32002 0
s 32459
= 32460 193
add0 31998
law 32462
refl 32458
law 32464
subst 32461 32457 31998 32463 32465
addS 31998 0
law 32467
subst 32437 32458 32455 32466 32468
refl 32435
law 32470
subst 32456 32435 32455 32469 32471
= 31800 193
= 31799 1
* 219 1
* 10000 5
= 32476 1
+ 55 31795
+ 452 591
= 32479 32202
refl 32478
law 32481
subst 32480 55 1 10451 32482
spec 10464 1 32177
subst 32477 32478 31998 32483 32484
= 31799 64
refl 32429
law 32487
subst 32486 193 219 19873 32488
subst 32474 32475 31998 32485 32489
refl 32430
law 32491
subst 32473 32429 31998 32490 32492
subst 32434 32455 32435 32472 32493
subst 32434 32435 32267 32454 32494
refl 32431
law 32496
subst 32433 32430 32267 32495 32497
* 1 31800
= 31801 32499
s 193
= 19058 1
+ 219 51
+ 10000 51
= 32504 1
+ 51 18824
+ 51 10055
= 32507 219
refl 32506
law 32509
subst 32508 18824 219 19850 32510
spec 10003 51 31069
subst 32505 32506 32266 32511 32512
s 219
= 1 32504
+ 219 0
s 32516
+ 10000 0
s 32518
= 32519 193
add0 219
law 32521
refl 32517
law 32523
subst 32520 32516 219 32522 32524
addS 219 0
law 32526
subst 32505 32517 32514 32525 32527
refl 32503
law 32529
subst 32515 32503 32514 32528 32530
= 19058 193
refl 32501
law 32533
subst 32532 193 219 19873 32534
subst 32502 32514 32503 32531 32535
subst 32502 32503 32266 32513 32536
* 32501 32430
refl 32538
law 32539
subst 32500 32501 32266 32537 32540
subst 31802 32431 32268 32498 32541
subst 31802 32268 31810 32428 32542
subst 31802 31810 31813 32265 32543
subst 31798 193 5 18907 32544
mp 31791 31792 32545
intro 32546
mp 31788 3529 32547
intro 32548
gen 32549
mp 196 31781 32550
intro 32551
dne 32552
intro 32553
gen 32554
mp 599 31779 32555
intro 32556
imp 579 89
all 32558
= 27620 17
imp 32560 89
all 32561
imp 32562 89
imp 32563 89
imp 829 32564
imp 32565 89
imp 32566 89
all 32567
imp 32568 89
* 193 5
spec 248 32570 3529
spec 32569 17 32571
imp 837 89
all 32573
imp 32574 89
spec 32573 1 3529
imp 27627 837
* 627 1
+ 32578 5
= 32579 750
imp 32580 89
all 32581
imp 32582 89
imp 32583 89
imp 25486 32584
imp 32585 89
imp 32586 25495
all 32587
= 572 757
imp 32589 89
all 32590
imp 32591 89
imp 32592 89
imp 476 32593
imp 32594 89
= 757 478
imp 32596 89
all 32597
imp 32598 89
imp 32599 89
imp 476 32600
imp 32601 89
imp 32595 32602
all 32603
all 32604
spec 583 112 3529
spec 32605 17 32606
spec 32588 5 32607
spec 32577 1 32608
mp 579 32609 3529
mp 485 32576 32610
intro 32611
mp 32575 3529 32612
intro 32613
gen 32614
mp 32559 32572 32615
intro 32616
dne 32617
gen 32618
gen 32619
gen 32620
mp 590 32557 32621
intro 32622
mp 578 3529 27766
intro 32624
dne 32625
mp 476 3529 32626
mp 576 3529 3529
intro 32628
intro 32629
mp 578 3529 32630
intro 32631
dne 32632
spec 706 1 3529
= 1 27779
subst 32635 572 127 3529 27787
subst 8324 572 478 27788 32636
mp 479 32634 32637
intro 32638
mp 708 3529 32639
intro 32640
gen 32641
mp 575 32633 32642
intro 32643
dne 32644
mp 482 32627 32645
intro 32646
intro 32647
gen 32648
gen 32649
gen 32650
gen 32651
mp 584 32623 32652
intro 32653
imp 2095 556
imp 223 32655
all 32656
imp 32657 560
imp 32658 89
imp 32659 89
imp 223 32660
imp 32661 89
imp 32662 89
all 32663
imp 32664 89
imp 568 32665
all 32666
imp 2138 556
imp 223 32668
all 32669
imp 32670 200
imp 32671 89
imp 32672 89
imp 223 32673
imp 32674 89
imp 32675 89
all 32676
imp 32677 89
ind 568
= 59 168
imp 32680 89
all 32681
imp 32682 89
imp 2138 32683
imp 223 32684
all 32685
imp 102 89
imp 32686 32687
imp 32688 89
imp 32689 89
imp 229 32690
imp 32691 89
spec 32676 193 3529
mp 229 3529 31034
spec 10978 0 17906
mp 223 32695 3529
mp 2138 32696 3529
mp 2134 19034 32697
intro 32698
dne 32699
intro 32700
intro 32701
gen 32702
mp 32686 3529 32703
mp 102 32704 27602
intro 32705
mp 32689 32694 32706
intro 32707
mp 32692 32693 32708
intro 32709
mp 32678 32679 32710
imp 19197 556
imp 223 32712
all 32713
imp 32714 18934
imp 32715 89
imp 32716 89
imp 223 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
* 5 168
= 219 32723
imp 32724 89
all 32725
imp 32726 89
* 17 231
= 59 32728
imp 32729 89
all 32730
imp 32731 89
imp 2095 32732
imp 223 32733
all 32734
= 113 32723
imp 32736 89
all 32737
imp 32738 89
imp 32739 89
imp 32735 32740
imp 32741 89
imp 32742 89
imp 32727 32743
imp 32744 89
spec 32720 32243 3529
spec 527 6 22686
mp 223 32747 3529
mp 2091 32748 19231
mp 32727 3529 32749
= 1 168
imp 32751 89
= 70 112
imp 32753 89
all 32754
imp 32755 89
= 70 148
imp 32757 89
all 32758
imp 32759 89
imp 32756 32760
spec 540 1 3529
spec 539 5 32762
spec 32761 168 32763
imp 614 662
imp 223 32765
spec 32766 1 3529
mp 223 32767 3529
spec 216 17 4140
spec 209 168 30352
mp 2095 32770 3529
mp 32752 32771 3529
mp 235 32769 32772
mp 552 32768 32773
mp 556 32764 32774
mp 32732 3529 32775
intro 32776
= 64 32723
spec 32730 5 3529
= 3361 32728
subst 1748 1 168 3529 4808
* 1 231
= 236 32782
spec 66 168 3529
spec 32783 5 32784
subst 32780 168 1 32781 32785
mp 32778 32779 32786
intro 32787
mp 32732 3529 32788
intro 32789
mp 32752 32777 32790
intro 32791
dne 32792
intro 32793
intro 32794
gen 32795
mp 32735 3529 32796
= 8 32723
imp 32798 89
all 32799
imp 32800 89
spec 16590 1 16591
spec 17100 32243 32802
mp 121 32803 3529
spec 547 1 3529
spec 546 6 32805
mp 2091 32806 19231
mp 32801 32804 32807
mp 32739 32797 32808
intro 32809
mp 32742 32750 32810
intro 32811
mp 32745 32746 32812
intro 32813
intro 32814
mp 121 3529 3529
intro 32816
intro 32817
mp 561 3529 32818
intro 32819
dne 32820
mp 121 32815 32821
intro 32822
mp 559 3529 3529
intro 32824
intro 32825
mp 561 3529 32826
intro 32827
dne 32828
mp 559 32823 32829
intro 32830
mp 562 3529 3529
intro 32832
intro 32833
mp 564 3529 32834
intro 32835
dne 32836
mp 562 32831 32837
intro 32838
mp 564 3529 26945
intro 32840
dne 32841
mp 223 32839 32842
intro 32843
mp 565 32844 3529
mp 32722 3529 32845
intro 32846
gen 32847
mp 567 3529 32848
intro 32849
dne 32850
intro 32851
gen 32852
mp 32667 32711 32853
gen 32854
mp 570 32654 32855
intro 32856
+ 11898 1
= 32858 69
imp 32859 89
all 32860
imp 32861 89
= 25 11898
imp 32863 89
all 32864
imp 32865 89
= 113 11842
imp 32867 89
all 32868
imp 32869 89
= 11843 5
imp 32871 89
all 32872
imp 32873 89
imp 32874 121
imp 32870 32875
spec 17101 10375 17102
spec 32876 59 32877
= 5 10375
imp 402 121
spec 110 5 3529
spec 32880 10375 32881
= 1 11898
refl 10375
law 32884
subst 32883 10375 5 23621 32885
mp 32879 32882 32886
mp 32866 32878 32887
= 11843 148
imp 32889 89
all 32890
imp 32891 89
imp 223 32892
imp 17346 32893
all 17352
= 2244 112
imp 32896 89
all 32897
imp 32898 89
= 9366 148
imp 32900 89
all 32901
imp 32902 89
imp 108 32903
imp 32899 32904
all 32905
all 32906
spec 157 5 3529
spec 32907 5 32908
spec 32895 51 32909
spec 32894 1 32910
mp 10876 32911 10991
mp 223 32912 3529
mp 32862 32888 32913
intro 32914
gen 32915
gen 32916
mp 548 32857 32917
intro 32918
= 10335 279
imp 32920 89
all 32921
imp 32922 89
* 112 64
= 32924 69
spec 32921 64 3529
* 127 2139
= 32927 1
* 313 5
* 395 17
= 32930 3361
refl 32929
law 32932
subst 32931 313 17 3529 32933
= 1 32930
spec 23297 5 23817
subst 32935 32929 32924 32936 32933
subst 32928 32929 69 32934 32937
mp 32925 32926 32938
intro 32939
mp 32923 3529 32940
intro 32941
gen 32942
mp 532 3529 32943
intro 32944
dne 32945
intro 32946
gen 32947
gen 32948
gen 32949
mp 541 32919 32950
intro 32951
+ 30631 1
= 32953 69
imp 32954 89
all 32955
imp 32956 89
= 219 30631
imp 32958 89
all 32959
imp 32960 89
= 32953 5
imp 32962 89
all 32963
imp 32964 89
imp 32965 223
imp 32961 32966
spec 10979 30631 10980
spec 32967 59 32968
= 51 30631
= 51 1
imp 32971 223
spec 110 51 3529
spec 32972 30631 32973
= 1 30631
refl 30631
law 32976
subst 32975 30631 51 30646 32977
mp 32970 32974 32978
mp 32961 32969 32979
= 32953 148
imp 32981 89
all 32982
imp 32983 89
imp 223 32984
imp 274 32985
= 4072 395
imp 32987 89
all 32988
imp 32989 89
imp 108 32990
imp 610 32991
all 32992
spec 28211 5 28212
spec 32993 51 32994
spec 32986 1 32995
mp 301 32996 3529
mp 223 32997 3529
mp 32957 32980 32998
intro 32999
intro 33000
gen 33001
gen 33002
mp 529 32952 33003
intro 33004
= 51 459
imp 33006 89
all 33007
imp 33008 89
imp 33009 89
imp 457 33010
imp 33011 89
= 51 478
imp 33013 89
all 33014
imp 33015 89
imp 33016 89
imp 476 33017
imp 33018 89
s 1969
+ 33020 1
= 33021 491
imp 33022 89
all 33023
imp 33024 89
+ 496 1969
= 51 33026
imp 33027 89
all 33028
imp 33029 89
imp 33030 89
imp 33025 33031
imp 33032 89
imp 33019 33033
imp 470 33034
all 33035
all 33036
imp 33012 89
imp 33037 33038
imp 33039 89
imp 33040 89
imp 33012 33041
imp 33042 89
imp 33043 89
all 33044
imp 33045 89
spec 518 51 3529
s 30631
= 451 33048
imp 33049 89
all 33050
imp 33051 89
* 1 33048
+ 33053 51
= 51 33054
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
imp 33052 33059
imp 33060 89
* 168 51
s 33062
= 7 33063
imp 33064 89
all 33065
imp 33066 89
* 1 33063
+ 33068 5
= 51 33069
imp 33070 89
all 33071
imp 33072 89
imp 33073 89
imp 33067 33074
imp 33075 89
s 1921
+ 33077 1
* 489 51
s 33079
= 33078 33080
imp 33081 89
all 33082
imp 33083 89
* 1 33080
+ 33085 1921
= 51 33086
imp 33087 89
all 33088
imp 33089 89
imp 33090 89
imp 33084 33091
imp 33092 89
imp 33076 33093
imp 470 33094
all 33095
all 33096
imp 33061 89
imp 33097 33098
imp 33099 89
imp 33100 89
imp 33061 33101
imp 33102 89
spec 33044 51 3529
+ 450 0
= 33105 33048
spec 33050 0 3529
= 33105 1
= 1 33048
= 33048 1
= 33048 193
refl 33048
law 33112
subst 33111 30631 51 30646 33113
subst 33110 450 10370 10413 33114
subst 33109 33048 10370 33115 33113
+ 10370 0
add0 10370
law 33118
= 33105 4276
refl 33105
law 33121
subst 33120 450 10370 10413 33122
subst 33108 33117 10370 33119 33123
subst 33108 10370 33048 33116 33124
mp 33106 33107 33125
intro 33126
mp 33052 3529 33127
* 0 33048
+ 33129 51
= 51 33130
spec 33056 0 3529
= 1 33130
= 33130 1
= 33130 18824
= 33129 1
* 0 10370
spec 49 10370 3529
= 33129 48
refl 33129
law 33140
subst 33139 33048 10370 33115 33141
subst 33136 33137 0 33138 33142
refl 33130
law 33144
subst 33135 33129 0 33143 33145
subst 33134 18822 51 18823 33146
subst 33133 33130 51 33147 33145
mp 33131 33132 33148
intro 33149
mp 33058 33128 33150
intro 33151
mp 33061 3529 33152
mp 33097 3529 27035
mp 33061 33154 33152
intro 33155
mp 33100 33153 33156
intro 33157
mp 33103 33104 33158
intro 33159
mp 33046 33047 33160
intro 33161
gen 33162
mp 521 33005 33163
intro 33164
imp 325 89
all 33166
imp 269 5086
= 337 359
imp 33169 89
all 33170
imp 33171 89
imp 33172 89
imp 336 33173
imp 33174 89
imp 301 33175
imp 33176 89
imp 33168 33177
imp 33178 89
imp 33179 89
all 33180
imp 33181 89
spec 352 17 3529
spec 33182 5 33183
spec 282 1 3529
imp 1328 5086
= 15930 359
imp 33187 89
all 33188
imp 33189 89
imp 33190 89
imp 278 33191
imp 33192 89
imp 610 33193
imp 33194 89
imp 33186 33195
imp 33196 89
imp 33197 281
imp 1518 33198
imp 1446 3024
= 22792 750
imp 33201 89
all 33202
imp 33203 89
imp 33204 89
imp 394 33205
imp 33206 89
imp 2230 33207
imp 33208 89
imp 33200 33209
imp 33210 89
imp 33211 397
imp 9377 33212
all 33213
imp 9660 11921
imp 3612 33215
all 33216
all 33217
spec 425 112 3529
spec 33218 17 33219
spec 33214 5 33220
spec 33199 1 33221
mp 291 33222 3529
mp 325 33223 3529
mp 255 33185 33224
intro 33225
mp 17309 3529 33226
intro 33227
gen 33228
mp 33167 33184 33229
intro 33230
dne 33231
intro 33232
gen 33233
gen 33234
gen 33235
mp 449 33165 33236
intro 33237
+ 31126 1
= 33239 148
imp 33240 89
all 33241
imp 33242 89
= 432 31126
imp 33244 89
all 33245
imp 33246 89
= 1291 26649
imp 33248 89
all 33249
imp 33250 89
+ 26649 1
= 33252 5
imp 33253 89
all 33254
imp 33255 89
= 1291 5
imp 33257 89
all 33258
imp 33259 89
imp 33256 33260
imp 33251 33261
= 23718 17
imp 33263 89
all 33264
imp 33265 89
= 23718 5
imp 33267 89
all 33268
imp 33269 89
imp 108 33270
imp 33266 33271
all 33272
spec 125 30465 3529
spec 33273 8497 33274
spec 33262 70 33275
+ 146 51
+ 33277 1
= 33278 31126
imp 33279 89
all 33280
imp 33281 89
= 432 33277
imp 33283 89
all 33284
imp 33285 89
+ 1289 51
= 1291 33287
imp 33288 89
all 33289
imp 33290 89
+ 33287 1
= 33292 5
imp 33293 89
all 33294
imp 33295 89
imp 33296 33260
imp 33291 33297
+ 148 51
spec 33273 33299 33274
spec 33298 8497 33300
= 30465 33299
= 431 1
imp 33303 33260
spec 110 30465 3529
spec 33304 33299 33305
= 1 33277
= 33277 1
spec 31315 51 31316
= 33277 18824
refl 33299
law 33311
subst 33310 148 1921 29912 33312
subst 33308 30678 30485 33309 33313
subst 33307 33299 30485 33314 33312
+ 23269 51
= 1 33316
= 33316 1
+ 23269 0
s 33319
= 33320 193
add0 1921
law 33322
refl 30684
law 33324
subst 33321 30683 1921 33323 33325
addS 1921 0
law 33327
subst 33318 30684 33077 33326 33328
refl 30678
law 33330
subst 33317 30678 33077 33329 33331
= 431 193
refl 30465
law 33334
subst 33333 148 1921 29912 33335
subst 33303 33077 30678 33332 33336
subst 33303 30678 30485 33309 33337
subst 33303 30485 33299 33315 33338
mp 33302 33306 33339
mp 33286 33301 33340
+ 146 17
+ 33342 1
= 33343 31126
imp 33344 89
all 33345
imp 33346 89
= 33278 33342
imp 33348 89
all 33349
imp 33350 89
+ 1289 112
= 33292 33352
imp 33353 89
all 33354
imp 33355 89
+ 33352 1
= 33357 5
imp 33358 89
all 33359
imp 33360 89
imp 33361 33296
imp 33356 33362
+ 22433 51
+ 33364 1
= 33365 17
imp 33366 89
all 33367
imp 33368 89
= 33365 5
imp 33370 89
all 33371
imp 33372 89
imp 108 33373
imp 33369 33374
all 33375
+ 148 5
spec 125 33299 3529
spec 33376 33377 33378
spec 33363 8497 33379
= 147 146
imp 33381 89
all 33382
imp 33383 89
= 17328 1289
imp 33385 89
all 33386
imp 33387 89
= 33292 23226
imp 33389 89
all 33390
imp 33391 89
imp 223 33392
imp 33388 33393
+ 22433 1
= 33395 22433
imp 33396 89
all 33397
imp 33398 89
+ 22433 17
+ 33400 1
+ 22433 5
= 33401 33402
imp 33403 89
all 33404
imp 33405 89
imp 108 33406
imp 33399 33407
all 33408
= 2690 112
imp 33410 89
all 33411
imp 33412 89
+ 2689 17
+ 33414 1
= 33415 135
imp 33416 89
all 33417
imp 33418 89
imp 108 33419
imp 33413 33420
all 33421
all 33422
spec 144 148 3529
spec 33423 148 33424
spec 33409 51 33425
spec 33394 5 33426
spec 92 148 3529
mp 33384 33427 33428
mp 301 33429 3529
mp 33351 33380 33430
= 33377 8497
= 33342 1
imp 33433 33361
spec 110 33377 3529
spec 33434 8497 33435
= 1 31126
subst 33437 8497 31444 31593 31591
+ 1921 5
spec 31315 5 31316
= 33342 42
refl 33377
law 33442
subst 33441 148 1921 29912 33443
subst 33433 33439 31444 33440 33444
subst 33433 31444 8497 33438 33445
mp 33432 33436 33446
mp 33347 33431 33447
mp 33282 33341 33448
mp 33247 33276 33449
= 33252 395
imp 33451 89
all 33452
imp 33453 89
imp 121 33454
imp 10592 33455
* 1001 17
+ 33457 1
= 33458 7742
imp 33459 89
all 33460
imp 33461 89
imp 108 33462
imp 3095 33463
all 33464
* 2940 17
+ 33466 1
= 33467 148
imp 33468 89
all 33469
imp 33470 89
imp 108 33471
imp 10601 33472
all 33473
all 33474
spec 157 231 3529
spec 33475 17 33476
spec 33465 5 33477
spec 33456 1 33478
mp 430 33479 3529
mp 108 33480 3529
mp 33243 33450 33481
intro 33482
intro 33483
intro 33484
gen 33485
gen 33486
gen 33487
gen 33488
mp 443 33238 33489
intro 33490
imp 33197 284
imp 1518 33492
imp 610 33493
imp 33211 400
imp 9377 33495
imp 2230 33496
all 33497
imp 9660 11924
imp 3612 33499
imp 274 33500
all 33501
all 33502
spec 419 112 3529
spec 33503 17 33504
spec 33498 5 33505
spec 33494 1 33506
mp 274 33507 11546
mp 291 33508 3529
mp 325 33509 3529
mp 257 33510 17674
intro 33511
dne 33512
mp 255 3529 33513
intro 33514
spec 3 1 3529
= 279 1
spec 49 5 3529
= 279 3361
refl 69
law 33520
subst 33519 17 0 3529 33521
subst 33517 3258 0 33518 33522
subst 17545 69 0 33523 17547
subst 17527 2 1 33516 33524
subst 17527 1 112 25320 33525
mp 255 3529 33526
intro 33527
mp 11507 33515 33528
intro 33529
dne 33530
intro 33531
intro 33532
gen 33533
gen 33534
gen 33535
gen 33536
mp 426 33491 33537
intro 33538
mp 274 25008 3529
= 687 127
imp 33541 89
imp 15917 33542
imp 33543 89
imp 5641 89
imp 1766 33545
imp 11867 25222
imp 25025 33547
spec 25049 1 25091
spec 33548 17 33549
mp 25016 33550 3529
mp 25183 33551 3529
mp 5641 3529 3529
intro 33553
intro 33554
mp 33546 33552 33555
intro 33556
dne 33557
subst 9704 5 17 33558 3529
intro 33559
mp 25183 33560 25239
mp 390 3529 33561
intro 33562
gen 33563
mp 25177 3529 33564
intro 33565
dne 33566
intro 33567
mp 25178 33568 25253
intro 33569
mp 15917 33570 25261
intro 33571
mp 610 25273 3529
mp 25181 33572 33573
intro 33574
mp 281 33575 25120
intro 33576
mp 278 33577 25128
intro 33578
mp 284 33579 3529
mp 33544 3529 33580
intro 33581
gen 33582
mp 286 33540 33583
intro 33584
dne 33585
intro 33586
intro 33587
intro 33588
gen 33589
gen 33590
gen 33591
gen 33592
mp 420 33539 33593
intro 33594
= 359 193
imp 33596 89
all 33597
spec 224 127 3529
imp 2325 223
imp 28186 33600
spec 10979 168 10980
spec 33601 127 33602
imp 97 229
spec 175 0 3529
spec 33604 17 33605
mp 11539 33606 11541
mp 19191 33603 33607
intro 25237
intro 33609
mp 389 3529 33610
intro 33611
dne 33612
mp 384 33608 33613
mp 2230 33599 33614
= 127 17
imp 401 89
imp 33616 33617
imp 33618 89
* 193 127
+ 33620 112
= 33621 750
imp 33622 89
imp 8570 33623
imp 33624 89
* 193 17
+ 33626 5
= 33627 750
imp 33628 89
imp 173 33629
imp 33630 89
imp 9522 8324
imp 16581 33632
spec 214 127 3529
spec 33633 17 33634
= 380 168
imp 33636 89
all 33637
imp 33638 89
+ 30130 17
= 33640 757
+ 58 127
= 33642 757
imp 33643 614
imp 33641 33644
imp 33639 33645
= 358 231
imp 33647 89
all 33648
imp 33649 89
+ 31280 112
= 33651 902
+ 31782 359
= 33653 902
imp 33654 204
imp 33652 33655
imp 33650 33656
all 33657
= 1589 357
imp 33659 89
all 33660
imp 33661 89
+ 8497 127
= 33663 935
= 800 935
imp 33665 204
imp 33664 33666
imp 33662 33667
all 33668
all 33669
= 366 1469
= 369 1469
imp 33672 204
imp 33671 33673
imp 364 33674
all 33675
all 33676
all 33677
all 33678
spec 378 750 3529
spec 33679 1 33680
spec 27890 5 33681
spec 33670 112 33682
spec 33658 17 33683
spec 33646 127 33684
mp 173 33685 3529
mp 33628 33686 3529
mp 33622 33687 3529
mp 32899 33635 33688
= 1589 168
imp 33690 89
all 33691
imp 33692 89
+ 28032 127
= 33694 757
+ 58 17
= 33696 757
imp 33697 9522
imp 33695 33698
imp 33693 33699
= 1477 231
imp 33701 89
all 33702
imp 33703 89
+ 31280 359
= 33705 902
+ 31782 112
= 33707 902
imp 33708 204
imp 33706 33709
imp 33704 33710
all 33711
= 4292 357
imp 33713 89
all 33714
imp 33715 89
+ 8497 750
= 33717 935
imp 33718 33666
imp 33716 33719
all 33720
all 33721
spec 27890 112 33681
spec 33722 5 33723
spec 33712 127 33724
spec 33700 17 33725
mp 8570 33726 3529
mp 33622 33727 3529
mp 33628 33728 3529
mp 16532 33689 33729
mp 33616 3529 33730
+ 33620 5
= 33621 33732
= 14622 42
imp 33734 33616
spec 27815 5 27816
spec 33735 33620 33736
= 33694 1
= 33640 33696
subst 3024 127 17 33730 16648
refl 33627
law 33741
subst 33739 17 127 33740 33742
= 1 33640
subst 33744 33627 750 3529 33742
subst 13967 33627 33732 33743 33745
subst 33738 750 33732 33746 3529
mp 33733 33737 33747
mp 401 33731 33748
intro 33749
intro 33750
mp 33628 3529 3529
intro 33752
intro 33753
mp 33630 3529 33754
intro 33755
dne 33756
mp 33628 33751 33757
intro 33758
mp 173 3529 3529
intro 33760
intro 33761
mp 33630 3529 33762
intro 33763
dne 33764
mp 173 33759 33765
intro 33766
+ 1209 17
= 33768 757
imp 33769 89
imp 10783 33770
imp 33771 89
subst 33772 359 193 3529 3529
mp 33631 33767 33773
intro 33774
mp 33622 3529 3529
intro 33776
intro 33777
mp 33624 3529 33778
intro 33779
dne 33780
mp 33622 33775 33781
intro 33782
mp 8570 3529 3529
intro 33784
intro 33785
mp 33624 3529 33786
intro 33787
dne 33788
mp 8570 33783 33789
intro 33790
+ 4423 127
= 33792 757
imp 33793 89
imp 10649 33794
imp 33795 89
subst 33796 359 193 3529 3529
mp 33625 33791 33797
mp 33619 3529 33798
intro 33799
gen 33800
mp 33598 33615 33801
intro 33802
dne 33803
intro 33804
intro 33805
gen 33806
gen 33807
gen 33808
gen 33809
gen 33810
gen 33811
mp 413 33595 33812
intro 33813
s 27819
+ 33815 1
= 33816 27819
imp 33817 89
all 33818
imp 33819 89
spec 181 366 3529
+ 27834 1
= 33822 27819
imp 33823 89
all 33824
imp 33825 89
= 33816 27834
imp 33827 89
all 33828
imp 33829 89
+ 24776 359
s 33831
+ 33832 1
+ 33457 127
= 33833 33834
imp 33835 89
all 33836
imp 33837 89
+ 33834 1
= 33839 5
imp 33840 89
all 33841
imp 33842 89
= 33833 5
imp 33844 89
all 33845
imp 33846 89
imp 33843 33847
imp 33838 33848
* 2940 127
+ 33850 750
s 33851
+ 33852 1
= 33853 17
imp 33854 89
all 33855
imp 33856 89
= 33853 5
imp 33858 89
all 33859
imp 33860 89
imp 108 33861
imp 33857 33862
all 33863
s 366
spec 125 33865 3529
spec 33864 369 33866
spec 33849 366 33867
+ 24431 360
+ 33869 1
= 33870 27834
imp 33871 89
all 33872
imp 33873 89
= 33816 33869
imp 33875 89
all 33876
imp 33877 89
+ 24776 1001
= 33833 33879
imp 33880 89
all 33881
imp 33882 89
+ 33879 1
= 33884 5
imp 33885 89
all 33886
imp 33887 89
imp 33888 33847
imp 33883 33889
+ 365 357
spec 33864 33891 33866
spec 33890 369 33892
+ 24431 357
+ 33894 1
= 33895 33869
imp 33896 89
all 33897
imp 33898 89
= 33816 33894
imp 33900 89
all 33901
imp 33902 89
+ 24776 360
= 33833 33904
imp 33905 89
all 33906
imp 33907 89
+ 33904 1
= 33909 5
imp 33910 89
all 33911
imp 33912 89
imp 33913 33847
imp 33908 33914
+ 365 231
spec 33864 33916 33866
spec 33915 33891 33917
= 33865 33916
= 33815 1
imp 33920 33847
spec 110 33865 3529
spec 33921 33916 33922
= 1 33894
addS 365 112
law 33925
refl 33916
law 33927
subst 33924 33916 33865 33926 33928
mp 33919 33923 33929
mp 33903 33918 33930
+ 24431 1
= 33932 24431
imp 33933 89
all 33934
imp 33935 89
+ 24776 1
= 33937 24776
imp 33938 89
all 33939
imp 33940 89
+ 24776 5
= 33909 33942
imp 33943 89
all 33944
imp 33945 89
imp 10649 33946
imp 33941 33947
+ 33850 1
= 33949 33850
imp 33950 89
all 33951
imp 33952 89
+ 33850 17
+ 33954 1
+ 33850 5
= 33955 33956
imp 33957 89
all 33958
imp 33959 89
imp 108 33960
imp 33953 33961
all 33962
+ 26141 1
= 33964 112
imp 33965 89
all 33966
imp 33967 89
+ 26141 17
+ 33969 1
= 33970 135
imp 33971 89
all 33972
imp 33973 89
imp 108 33974
imp 33968 33975
all 33976
all 33977
spec 144 365 3529
spec 33978 365 33979
spec 33963 231 33980
spec 33948 357 33981
spec 92 365 3529
mp 33936 33982 33983
mp 364 33984 3529
mp 33899 33931 33985
mp 33878 33893 33986
+ 1182 1
= 33988 27834
imp 33989 89
all 33990
imp 33991 89
= 33870 1182
imp 33993 89
all 33994
imp 33995 89
= 33884 33457
imp 33997 89
all 33998
imp 33999 89
= 33458 5
imp 34001 89
all 34002
imp 34003 89
imp 34004 33888
imp 34000 34005
+ 33850 2940
+ 34007 1
= 34008 17
imp 34009 89
all 34010
imp 34011 89
= 34008 5
imp 34013 89
all 34014
imp 34015 89
imp 108 34016
imp 34012 34017
all 34018
spec 125 33891 3529
spec 34019 368 34020
spec 34006 369 34021
* 360 168
+ 34023 1
= 34024 1182
imp 34025 89
all 34026
imp 34027 89
= 33870 34023
imp 34029 89
all 34030
imp 34031 89
* 1001 231
= 33884 34033
imp 34034 89
all 34035
imp 34036 89
+ 34033 1
= 34038 5
imp 34039 89
all 34040
imp 34041 89
imp 34042 33888
imp 34037 34043
* 357 6
spec 34019 34045 34020
spec 34044 368 34046
= 33891 34045
= 33869 1
imp 34049 33888
spec 110 33891 3529
spec 34050 34045 34051
= 1 34023
mulS 357 5
law 34054
refl 34045
law 34056
subst 34053 34045 33891 34055 34057
mp 34048 34052 34058
mp 34032 34047 34059
= 34038 1590
imp 34061 89
all 34062
imp 34063 89
imp 10783 34064
imp 24775 34065
= 4292 2940
imp 34067 89
all 34068
imp 34069 89
= 33467 2941
imp 34071 89
all 34072
imp 34073 89
imp 108 34074
imp 34070 34075
all 34076
* 1414 17
+ 34078 1
= 34079 148
imp 34080 89
all 34081
imp 34082 89
imp 108 34083
imp 10609 34084
all 34085
all 34086
spec 157 357 3529
spec 34087 357 34088
spec 34077 6 34089
spec 34066 1 34090
mp 16276 34091 24809
mp 186 34092 3529
mp 34028 34060 34093
mp 33996 34022 34094
= 369 369
spec 33990 17 3529
mp 34096 34097 27948
intro 34098
mp 33992 34095 34099
mp 33874 33987 34100
mp 33830 33868 34101
= 369 366
= 27834 1
imp 34104 33843
spec 110 369 3529
spec 34105 366 34106
= 1 27819
refl 366
law 34109
subst 34108 366 359 3529 34110
subst 34104 359 366 34111 3529
mp 34103 34107 34112
mp 33826 34102 34113
mp 33820 33821 34114
intro 34115
mp 186 34116 17470
intro 34117
dne 34118
intro 34119
intro 34120
intro 34121
gen 34122
gen 34123
gen 34124
gen 34125
gen 34126
gen 34127
mp 379 33814 34128
intro 34129
imp 1748 89
spec 209 5 30352
imp 560 552
spec 206 5 3529
spec 34133 1 34134
mp 200 34135 3529
mp 204 34132 34136
spec 32880 1 32881
subst 1748 1 5 3529 4808
mp 104 34138 34139
mp 108 3529 34140
intro 34141
mp 34131 34137 34142
intro 34143
gen 34144
gen 34145
mp 356 34130 34146
intro 34147
imp 14415 89
all 34149
imp 34150 89
imp 223 34151
spec 266 5 3529
spec 34152 1 34153
mp 223 34154 7686
imp 33167 89
imp 33197 89
all 34157
imp 34158 89
spec 34157 1 3529
imp 284 33197
imp 400 33211
all 34162
imp 11924 9660
all 34164
all 34165
spec 329 112 3529
spec 34166 17 34167
spec 34163 5 34168
spec 34161 1 34169
mp 258 34170 3529
mp 325 34160 34171
intro 34172
mp 34159 3529 34173
intro 34174
gen 34175
mp 260 3529 34176
intro 34177
dne 34178
mp 34156 3529 34179
intro 34180
gen 34181
mp 263 34155 34182
intro 34183
dne 34184
mp 351 3529 34185
intro 34186
= 5 5
imp 191 34188
+ 59 17
= 34190 17
imp 34191 89
all 34192
imp 34193 89
imp 34194 89
imp 186 34195
imp 34196 89
imp 223 34197
imp 34198 89
imp 34189 34199
imp 34200 89
spec 349 5 3529
intro 11624
mp 34189 3529 34203
mp 223 18255 3529
mp 2531 34205 7692
intro 34206
dne 34207
intro 34208
mp 34198 34204 34209
intro 34210
mp 34201 34202 34211
intro 34212
mp 351 3529 34213
intro 34214
mp 192 34187 34215
intro 34216
dne 34217
gen 34218
gen 34219
mp 353 34148 34220
intro 34221
spec 11667 17 11668
imp 186 223
imp 2091 34224
spec 10979 193 10980
spec 34225 17 34226
spec 33604 1 33605
mp 97 34228 7681
mp 229 34227 34229
mp 253 34230 17685
mp 274 34223 34231
mp 11534 34232 11598
intro 34233
dne 34234
intro 34235
mp 312 3529 34236
mp 253 3529 17685
spec 316 5 3529
mp 255 34239 17677
intro 34240
mp 318 34238 34241
intro 34242
intro 34243
mp 322 34237 34244
intro 34245
intro 34246
gen 34247
gen 34248
gen 34249
gen 34250
mp 330 34222 34251
intro 34252
imp 1081 89
all 34254
imp 34255 89
imp 11861 89
all 34257
imp 34258 89
spec 34257 5 3529
imp 284 1518
spec 11920 5 11929
spec 34261 1 34262
mp 258 34263 3529
mp 291 34260 34264
intro 34265
mp 34259 3529 34266
intro 34267
gen 34268
mp 260 3529 34269
intro 34270
dne 34271
mp 34256 3529 34272
intro 34273
gen 34274
mp 263 34155 34275
intro 34276
dne 34277
mp 308 3529 34278
intro 34279
+ 15845 1
= 34281 17
imp 34282 89
imp 336 34283
imp 34284 89
imp 34285 89
all 34286
imp 34287 89
imp 223 34288
imp 34289 89
imp 1902 34290
imp 34291 89
spec 306 0 3529
mp 34289 19006 34209
intro 34294
mp 34292 34293 34295
intro 34296
mp 308 3529 34297
intro 34298
mp 192 34280 34299
intro 34300
dne 34301
gen 34302
gen 34303
mp 310 34253 34304
intro 34305
mp 270 3529 34236
spec 285 1 3529
mp 258 34308 3529
intro 34309
intro 34310
mp 288 34307 34311
intro 34312
intro 34313
gen 34314
gen 34315
gen 34316
gen 34317
mp 296 34306 34318
intro 34319
imp 1077 89
all 34321
imp 34322 89
imp 15977 89
all 34324
imp 34325 89
+ 31782 5
= 34327 127
imp 34328 89
all 34329
imp 34330 89
imp 34331 89
imp 14365 34332
imp 34333 89
imp 34334 89
all 34335
spec 248 1 3529
spec 247 17 34337
+ 8497 1
= 34339 359
imp 34340 89
imp 30153 34341
imp 34342 89
imp 34343 89
all 34344
imp 34345 89
imp 34346 89
all 34347
imp 34348 89
+ 365 1
= 34350 750
imp 34351 89
imp 30235 34352
imp 34353 89
imp 34354 89
all 34355
imp 34356 89
imp 34357 89
all 34358
imp 34359 89
spec 34358 1 3529
imp 799 34329
imp 34362 89
spec 34344 5 3529
mp 34328 27992 3529
intro 34365
mp 34363 34364 34366
intro 34367
mp 34346 34361 34368
intro 34369
mp 34360 3529 34370
intro 34371
gen 34372
mp 34330 3529 34373
intro 34374
dne 34375
intro 34376
mp 34331 3529 3529
intro 34378
intro 34379
mp 34333 3529 34380
intro 34381
dne 34382
mp 34331 34377 34383
intro 34384
mp 14365 3529 3529
intro 34386
intro 34387
mp 34333 3529 34388
intro 34389
dne 34390
mp 14365 34385 34391
intro 34392
mp 34334 34393 3529
mp 34349 3529 34394
intro 34395
gen 34396
mp 34336 34338 34397
intro 34398
dne 34399
subst 34326 193 5 18907 34400
mp 34323 3529 34401
intro 34402
gen 34403
mp 196 31781 34404
intro 34405
dne 34406
intro 34407
gen 34408
gen 34409
mp 267 34320 34410
intro 34411
= 237 168
imp 34413 89
all 34414
imp 34415 89
imp 34416 89
imp 235 34417
imp 34418 89
imp 34419 89
all 34420
imp 34421 89
imp 247 34422
all 34423
= 34327 0
imp 34425 89
all 34426
imp 34427 89
imp 34428 89
imp 14365 34429
imp 34430 89
imp 34431 89
all 34432
imp 34433 89
ind 247
+ 58 0
= 34436 0
imp 34437 89
all 34438
imp 34439 89
imp 34440 89
imp 229 34441
imp 34442 89
spec 34432 0 3529
* 193 0
+ 34445 0
= 34446 0
spec 34438 0 3529
* 6 0
+ 34449 0
= 34450 1
mul0 193
law 34452
add0 34445
law 34454
subst 34451 34445 0 34453 34455
mp 34447 34448 34456
intro 34457
mp 34440 32694 34458
intro 34459
mp 34443 34444 34460
intro 34461
mp 34434 34435 34462
+ 368 5
= 34464 231
imp 34465 89
all 34466
imp 34467 89
imp 34468 89
imp 30153 34469
imp 34470 89
imp 34471 89
all 34472
imp 34473 89
mp 241 3529 3529
intro 34475
intro 34476
mp 243 3529 34477
intro 34478
dne 34479
+ 27821 5
= 34481 357
imp 34482 89
all 34483
imp 34484 89
imp 34485 89
imp 30235 34486
imp 34487 89
imp 34488 89
all 34489
imp 34490 89
= 6 231
imp 34492 89
= 25694 357
imp 34494 89
all 34495
imp 34496 89
+ 368 168
= 34498 231
imp 34499 89
all 34500
imp 34501 89
imp 34502 89
imp 34497 34503
imp 34504 89
spec 34489 6 3529
imp 10054 89
= 2097 5
imp 34508 89
all 34509
imp 34510 89
imp 34507 34511
imp 10783 34512
spec 210 6 3529
spec 34513 231 34514
mp 26979 34515 3529
mp 34493 34516 3529
mp 34497 3529 34517
+ 236 6
= 34519 168
spec 34500 1 3529
+ 365 168
= 34522 1
s 237
s 27809
= 34525 193
refl 34524
law 34527
subst 34526 237 17 3529 34528
addS 236 5
law 34530
subst 34523 34524 168 34529 34531
mp 34520 34521 34532
intro 34533
mp 34502 34518 34534
intro 34535
mp 34505 34506 34536
intro 34537
mp 34491 3529 34538
intro 34539
+ 368 0
= 34541 231
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
imp 28186 34546
imp 34547 89
spec 34489 0 3529
spec 229 112 3529
mp 28186 3529 34550
* 231 193
+ 34552 0
= 34553 168
spec 34543 193 3529
+ 34045 0
= 34556 1
+ 236 231
= 33891 1
+ 64 1
+ 64 168
= 34560 34561
= 1 357
refl 6
law 34564
subst 32751 6 231 3529 34565
subst 34563 231 6 34566 17555
+ 58 6
refl 34568
law 34569
subst 34562 6 231 34567 34570
subst 34559 34519 168 34532 34571
mulS 231 1
law 34573
add0 34552
law 34575
subst 34557 34552 34558 34574 34576
subst 34557 34558 168 34572 34577
mp 34554 34555 34578
intro 34579
mp 34545 34551 34580
intro 34581
mp 34548 34549 34582
intro 34583
mp 34491 3529 34584
intro 34585
mp 34493 34540 34586
intro 34587
dne 34588
mp 34491 3529 34589
intro 34590
gen 34591
mp 240 34480 34592
intro 34593
dne 34594
intro 34595
mp 243 3529 27976
intro 34597
dne 34598
mp 235 34596 34599
mp 34474 3529 34600
intro 34601
gen 34602
mp 246 3529 34603
intro 34604
dne 34605
intro 34606
gen 34607
mp 34424 34463 34608
gen 34609
mp 249 34412 34610
intro 34611
gen 34229
mp 230 34612 34613
intro 34614
mp 192 18849 34207
intro 34616
gen 34617
mp 225 34615 34618
intro 34619
+ 10059 1
= 34621 10055
imp 34622 89
all 34623
imp 34624 89
= 23934 18
imp 34626 89
all 34627
imp 34628 89
imp 34629 17098
all 34630
spec 166 5 3529
spec 34631 1 34632
spec 164 51 34633
= 169 10055
imp 34635 89
all 34636
imp 34637 89
= 34621 168
imp 34639 89
all 34640
imp 34641 89
+ 14621 1
= 34643 231
imp 34644 89
all 34645
imp 34646 89
= 34643 5
imp 34648 89
all 34649
imp 34650 89
imp 10783 34651
imp 34647 34652
+ 14626 1
= 34654 17
imp 34655 89
all 34656
imp 34657 89
= 34654 5
imp 34659 89
all 34660
imp 34661 89
imp 108 34662
imp 34658 34663
all 34664
spec 125 10055 3529
spec 34665 6 34666
spec 34653 18824 34667
= 10055 6
imp 10061 34651
spec 110 10055 3529
spec 34670 6 34671
subst 32751 6 10000 10075 34565
subst 10061 10000 6 34673 10058
mp 34669 34672 34674
mp 34642 34668 34675
= 7 10055
imp 34677 89
all 34678
imp 34679 89
imp 186 10783
imp 33639 34681
spec 10792 193 10793
spec 34682 18824 34683
mp 173 34684 3529
= 193 18824
spec 19844 18824 19845
subst 19851 18824 219 19850 19864
subst 19843 219 18824 34688 19873
mp 34686 34687 34689
mp 34680 34685 34690
mp 34638 34676 34691
mp 34625 34634 34692
intro 34693
gen 34694
gen 34695
mp 218 34620 34696
intro 34697
spec 10792 1 10793
spec 14387 5 34699
spec 25971 1 25972
mp 108 34701 3529
mp 187 34702 3529
mp 186 34700 34703
mp 204 34704 3529
mp 27016 27017 34705
intro 34706
dne 34707
intro 34708
intro 34709
gen 34710
gen 34711
mp 215 34698 34712
intro 34713
spec 428 1 3529
+ 357 5
= 34716 1
= 1 133
refl 135
law 34719
subst 34718 135 17 3529 34720
subst 311 17 135 34721 5388
= 34716 128
+ 51 17640
+ 112 193
+ 127 6
= 1 34726
= 34726 1
+ 127 10000
= 34729 1
+ 51 17603
= 34731 219
spec 14623 1 14624
refl 23914
law 34734
subst 34732 113 17640 34733 34735
+ 127 219
+ 51 128
= 34737 34738
spec 29024 51 29025
spec 34739 1 34740
subst 34730 23914 34724 34736 34741
= 34726 128
refl 34725
law 34744
subst 34743 193 219 19873 34745
subst 34728 23913 34724 34742 34746
subst 34727 34725 34724 34747 34745
+ 14618 1
+ 23911 5
= 34750 1
+ 23911 1
= 34752 34738
spec 10004 112 10005
spec 34753 1 34754
subst 34751 23914 34724 34736 34755
= 34716 13
refl 380
law 34758
subst 34757 231 14618 14653 34759
subst 34717 34749 34724 34756 34760
subst 34717 34724 34725 34748 34761
subst 34723 193 5 18907 34762
subst 34717 135 17 34722 34763
mp 2318 34715 34764
intro 34765
mp 430 3529 34766
intro 34767
gen 34768
mp 196 18850 34769
intro 34770
dne 34771
mp 2321 3529 34772
intro 34773
= 112 113
subst 34775 0 1 7692 23656
subst 1766 25 5 3529 34776
mp 37 3529 34777
intro 34778
dne 34779
mp 2321 3529 34780
intro 34781
mp 192 34774 34782
intro 34783
dne 34784
mp 2321 3529 34785
intro 34786
gen 34787
mp 107 3529 34788
intro 34789
dne 34790
intro 34791
intro 34792
gen 34793
gen 34794
mp 211 34714 34795
intro 34796
= 8 168
imp 34798 89
all 34799
imp 34800 89
imp 1997 34801
all 34802
imp 206 34803
all 34804
imp 97 89
imp 34806 2138
all 34807
ind 206
mp 97 3529 7681
intro 34810
dne 34811
intro 34812
gen 34813
mp 34808 34809 34814
= 25 231
imp 34816 89
all 34817
imp 34818 89
spec 175 1 3529
spec 174 17 34820
imp 18934 614
spec 34822 1 3529
imp 848 8570
spec 175 17 3529
spec 34824 1 34825
mp 121 34826 3529
subst 2325 193 5 18907 34827
mp 2321 3529 34828
intro 34829
mp 560 34823 34830
mp 552 34821 34831
subst 19197 193 5 18907 34832
mp 34819 3529 34833
intro 34834
gen 34835
mp 196 18850 34836
intro 34837
dne 34838
mp 34801 3529 34839
intro 34840
spec 97 6 3529
subst 2095 0 1 7692 34842
mp 34801 3529 34843
intro 34844
mp 192 34841 34845
intro 34846
dne 34847
intro 34848
gen 34849
intro 34850
gen 34851
mp 34805 34815 34852
mp 207 34797 34853
intro 34854
= 193 0
imp 34856 89
= 6 193
imp 34858 89
all 34859
imp 34860 89
imp 34857 34861
imp 198 34862
all 34863
imp 1900 89
= 0 193
imp 34866 89
all 34867
imp 34868 89
imp 34865 34869
ind 198
mp 1900 3529 4788
intro 34872
dne 34873
intro 34874
mp 34870 34871 34875
= 193 193
spec 34859 1 3529
refl 193
law 34879
mp 34877 34878 34880
intro 34881
intro 34882
intro 34883
gen 34884
mp 34864 34876 34885
mp 199 34855 34886
intro 34887
mp 186 34700 3529
spec 110 1 3529
spec 109 5 34890
subst 331 5 1 3529 11624
mp 1748 34891 34892
mp 204 34889 34893
mp 27016 27017 34894
intro 34895
intro 34896
gen 34897
gen 34898
mp 190 34888 34899
intro 34900
nz 1
law 34902
+ 5 193
= 34904 4273
+ 1 6
= 34906 4276
imp 34907 2086
= 22959 13
= 168 5
imp 34909 34910
all 34911
spec 46 193 3529
spec 34912 0 34913
spec 34908 5 34914
+ 17 6
= 34916 1
= 1 10063
refl 4273
law 34919
subst 34918 4273 5 4275 34920
subst 31048 5 4273 34921 3529
+ 17 10000
= 34923 1
+ 17 219
= 34925 31057
spec 28868 51 28869
spec 34926 1 34927
subst 34924 10002 31045 31055 34928
= 34916 25
refl 34904
law 34931
subst 34930 193 219 19873 34932
subst 34917 30011 31045 34929 34933
subst 34917 31045 7 31067 34934
subst 34917 7 4273 34922 34935
mp 34905 34915 34936
mp 34856 34903 34937
mp 89 3529 34938
intro 34939
gen 34940
mp 179 3529 34941
intro 34942
dne 34943
intro 34944
gen 34945
mp 182 34901 34946
intro 34947
spec 33637 1 3529
= 17743 193
= 1 135
refl 25
law 34952
subst 34951 25 5 3529 34953
subst 331 5 25 34954 11624
= 17743 1
+ 51 42
s 25
= 1 17744
= 17744 1
+ 42 51
+ 5 112
+ 34962 51
= 34963 1
+ 1 10039
spec 30012 17 30014
+ 1 10059
+ 5 14621
= 34968 8
refl 34967
law 34970
subst 34969 10059 10039 23888 34971
+ 34962 1
= 34973 28866
spec 22 17 28594
spec 34974 51 34975
subst 34964 34967 34965 34972 34976
subst 34964 34965 34957 34966 34977
s 42
= 1 34963
+ 42 0
s 34981
+ 34962 0
s 34983
= 34984 193
add0 42
law 34986
refl 34982
law 34988
subst 34985 34981 42 34987 34989
addS 42 0
law 34991
subst 34964 34982 34979 34990 34992
refl 34961
law 34994
subst 34980 34961 34979 34993 34995
= 17744 193
spec 17641 1 17642
refl 34958
law 34999
subst 34997 25 42 34998 35000
subst 34960 34979 34961 34996 35001
subst 34960 34961 34957 34978 35002
subst 34959 34958 34957 35003 35000
+ 14618 5
= 35005 1
+ 51 135
= 35007 219
refl 31057
law 35009
subst 35008 25 42 34998 35010
= 34749 23914
spec 10004 17 10005
spec 35012 1 35013
subst 35006 31057 34957 35011 35014
= 17743 13
refl 169
law 35017
subst 35016 168 10039 23901 35018
subst 34956 31056 34957 35015 35019
subst 34956 34957 34958 35004 35020
subst 34950 25 5 34955 35021
mp 170 34949 35022
intro 35023
mp 33639 3529 35024
intro 35025
gen 35026
mp 107 3529 35027
intro 35028
dne 35029
intro 35030
gen 35031
gen 35032
mp 176 34948 35033
intro 35034
spec 130 1 3529
+ 113 5
= 35037 18
= 23934 113
= 17603 112
imp 35039 35040
= 26509 8
= 26508 5
imp 35042 35043
all 35044
spec 40 113 3529
spec 35045 17 35046
spec 35041 5 35047
+ 17603 17
= 35049 1
+ 1 34962
+ 133 5
= 1 35052
= 35052 1
+ 23858 5
= 35055 1
+ 5 17640
spec 32 112 28884
+ 17 17603
= 35059 25
refl 28866
law 35061
subst 35060 113 17640 34733 35062
+ 23858 1
+ 17 128
= 35064 35065
spec 28558 112 28559
spec 35066 1 35067
subst 35056 28866 35057 35063 35068
subst 35056 35057 35051 35058 35069
= 35052 13
spec 14623 5 14624
refl 159
law 35073
subst 35071 135 34962 35072 35074
subst 35054 34973 35051 35070 35075
subst 35053 159 35051 35076 35074
+ 17640 5
+ 5 127
+ 35079 17
= 35080 1
+ 1 135
+ 5 133
= 35083 8
refl 35082
law 35085
subst 35084 135 34962 35072 35086
+ 35079 1
= 35088 23917
spec 22 112 28594
spec 35089 5 35090
subst 35081 35082 35051 35087 35091
= 35049 42
refl 35037
law 35094
subst 35093 113 17640 34733 35095
subst 35050 35078 35051 35092 35096
subst 35050 35051 159 35077 35097
subst 35050 159 18 3529 35098
mp 35038 35048 35099
mp 114 35036 35100
intro 35101
mp 132 3529 35102
intro 35103
gen 35104
mp 162 3529 35105
intro 35106
dne 35107
intro 35108
gen 35109
gen 35110
gen 35111
mp 167 35035 35112
intro 35113
= 17328 146
imp 35115 89
all 35116
imp 35117 89
= 33395 1289
imp 35119 89
all 35120
imp 35121 89
+ 1921 10335
+ 1289 35123
= 35124 146
spec 35120 35123 3529
+ 23269 64
+ 22433 35127
= 35128 1209
= 1 28452
refl 717
law 35131
subst 35130 717 127 3529 35132
subst 3024 127 717 35133 16648
* 28452 5
+ 23269 35135
+ 22433 35136
* 28452 1
= 35137 35138
= 1 17603
refl 113
law 35141
subst 35140 113 17 3529 35142
subst 311 17 113 35143 5388
= 35137 1
+ 1921 1009
+ 4423 35146
+ 64 35147
* 717 113
* 28452 17603
= 1 35150
= 35150 1
+ 5 359
* 35153 17640
+ 17 750
* 35155 35079
= 35156 1
+ 64 1921
+ 4423 1009
+ 35158 35159
+ 2139 23269
+ 1088 25429
+ 35161 35162
= 35163 1
+ 1921 35159
+ 64 35165
+ 23269 35162
+ 2139 35167
= 35168 17538
+ 23269 17934
+ 1088 23338
= 35170 35171
spec 31473 4423 31474
spec 35172 1009 35173
refl 35166
law 35175
subst 35169 35165 35147 35174 35176
+ 35161 1
+ 2139 23338
= 35178 35179
spec 29361 1921 29362
spec 35180 35159 35181
subst 35164 35166 35148 35177 35182
* 5 17640
* 359 17640
+ 35184 35185
* 17 35079
* 750 35079
+ 35187 35188
= 35189 1
+ 35158 35185
+ 35161 35188
= 35192 35178
= 35188 1
+ 10343 1289
+ 9724 22433
= 35196 1
+ 4423 1289
+ 1088 22433
= 35199 17934
spec 22962 112 22963
refl 35198
law 35202
subst 35200 1289 1009 35201 35203
+ 1 22433
= 35196 35205
refl 35195
law 35207
subst 35206 10343 4423 22964 35208
subst 35197 35198 35159 35204 35209
spec 10362 112 23333
subst 35194 35195 35159 35210 35211
refl 35191
law 35213
subst 35193 35185 35159 35212 35214
+ 1 35188
= 35189 35216
= 35187 1
+ 59 1921
+ 69 23269
= 35220 23270
refl 35219
law 35222
subst 35221 59 64 30554 35223
spec 28660 1 28661
spec 72 112 35225
subst 35218 35219 35158 35224 35226
refl 35186
law 35228
subst 35217 35184 35158 35227 35229
subst 35190 35191 35160 35215 35230
* 35155 1
+ 70 10360
= 35232 35233
* 135 1
+ 313 59
= 35235 35236
all 35237
spec 80 5 3529
spec 35238 359 35239
spec 35234 17640 35240
subst 35157 35186 35160 35231 35241
subst 35157 35160 35148 35183 35242
* 35153 113
* 35155 17603
= 35245 35232
refl 35244
law 35247
subst 35246 113 17640 34733 35248
* 1 17603
= 35150 35250
spec 23129 5 23130
refl 35149
law 35253
subst 35251 717 35153 35252 35254
subst 35152 35244 35154 35249 35255
subst 35152 35154 35148 35243 35256
subst 35151 35149 35148 35257 35254
+ 4423 1921
+ 64 35259
+ 1009 35260
+ 1088 23269
+ 2139 35262
+ 25429 35263
= 35264 1
+ 1009 35259
+ 64 35266
+ 25429 35262
+ 2139 35268
= 35269 17538
= 35268 1
+ 1009 1921
+ 4423 35272
+ 25429 23269
+ 1088 35274
= 35275 17934
+ 25429 1
+ 1 25429
= 35277 35278
spec 15 1009 3529
spec 35279 1921 35280
refl 35273
law 35282
subst 35276 35272 35146 35281 35283
+ 25429 17934
+ 1088 35277
= 35285 35286
+ 25456 8
+ 25456 1
+ 5 35289
= 35288 35290
all 35291
spec 34 1009 3529
spec 35292 4423 35293
spec 35287 1921 35294
subst 35271 35273 35147 35284 35295
refl 35267
law 35297
subst 35270 35266 35147 35296 35298
+ 25429 17538
+ 2139 35277
= 35300 35301
spec 35292 64 35293
spec 35302 35259 35303
subst 35265 35267 35148 35299 35304
* 717 1
+ 1921 35306
+ 1009 35307
+ 25429 35136
= 35309 35277
= 35136 1
+ 64 4423
+ 1921 35312
+ 2139 1088
+ 23269 35314
= 35315 1
+ 1921 4423
+ 64 35317
+ 23269 1088
+ 2139 35319
= 35320 17538
spec 31315 4423 31316
refl 35318
law 35323
subst 35321 35317 35259 35322 35324
+ 23269 17538
= 35326 35179
spec 31473 64 31474
spec 35327 4423 35328
subst 35316 35318 35260 35325 35329
= 35136 23338
= 35135 1
* 35153 1
* 35155 5
= 35334 1
+ 59 10343
+ 69 9724
= 35337 1
+ 64 10343
+ 2139 9724
= 35340 17538
refl 35339
law 35342
subst 35341 10343 4423 22964 35343
= 35337 23142
refl 35336
law 35346
subst 35345 59 64 30554 35347
subst 35338 35339 35312 35344 35348
spec 35234 1 35240
subst 35335 35336 35312 35349 35350
= 35135 64
refl 35306
law 35353
subst 35352 717 35153 35252 35354
subst 35332 35333 35312 35351 35355
refl 35307
law 35357
subst 35331 35306 35312 35356 35358
subst 35311 35313 35260 35330 35359
refl 35308
law 35361
subst 35310 35307 35260 35360 35362
+ 1 35136
= 35137 35364
+ 1289 35307
refl 35366
law 35367
subst 35365 1289 1009 35201 35368
subst 35145 35308 35261 35363 35369
subst 35145 35261 35148 35305 35370
subst 35145 35148 35149 35258 35371
subst 35139 113 17 35144 35372
subst 35129 717 127 35134 35373
mp 35125 35126 35374
intro 35375
mp 35122 3529 35376
intro 35377
gen 35378
mp 116 3529 35379
intro 35380
dne 35381
mp 35118 3529 35382
intro 35383
gen 35384
mp 131 3529 35385
intro 35386
dne 35387
intro 35388
intro 35389
gen 35390
gen 35391
gen 35392
gen 35393
mp 158 35114 35394
intro 35395
+ 17712 1
= 35397 133
imp 35398 89
all 35399
imp 35400 89
+ 1292 1
= 35402 17712
imp 35403 89
all 35404
imp 35405 89
+ 17712 8
= 35407 133
spec 35404 8 3529
+ 1292 18
= 35410 17640
+ 28452 1
= 35410 35412
= 35410 1
+ 5 23908
+ 1 35415
+ 717 113
+ 28452 17603
= 1 35418
= 35418 1
+ 35153 17640
+ 35155 35079
= 35422 1
+ 1 23908
+ 5 35424
spec 32 23908 28884
+ 359 17640
+ 5 35427
+ 750 35079
+ 17 35429
= 35430 25
= 35429 1
+ 1 17712
+ 5 1292
= 35434 8
spec 23129 112 23130
refl 35433
law 35437
subst 35435 17712 23908 35436 35438
+ 757 8
+ 5 9500
= 35440 35441
all 35442
spec 34 359 3529
spec 35443 1 35444
spec 23880 112 35445
subst 35432 35433 35424 35439 35446
refl 35428
law 35448
subst 35431 35427 35424 35447 35449
+ 35155 1
+ 17 9495
= 35451 35452
spec 28558 359 28559
spec 35453 17640 35454
subst 35423 35428 35425 35450 35455
subst 35423 35425 35416 35426 35456
+ 35153 113
+ 35155 17603
= 35459 35451
refl 35458
law 35461
subst 35460 113 17640 34733 35462
+ 1 17603
= 35418 35464
refl 35417
law 35466
subst 35465 717 35153 35252 35467
subst 35420 35458 35421 35463 35468
subst 35420 35421 35416 35457 35469
subst 35419 35417 35416 35470 35467
+ 23908 13
+ 127 750
+ 35473 28603
= 35474 1
+ 1 35153
+ 112 35476
+ 5 35155
+ 127 35478
= 35479 1
+ 112 35153
+ 1 35481
+ 127 35155
+ 5 35483
= 35484 8
+ 127 25
= 35486 35065
spec 29024 5 29025
spec 35487 359 35488
refl 35482
law 35490
subst 35485 35481 35415 35489 35491
spec 23918 35153 29032
subst 35480 35482 35416 35492 35493
+ 359 13
+ 112 35495
+ 750 28603
+ 127 35497
= 35498 128
= 35497 1
+ 1 717
+ 5 28452
= 35502 8
refl 35501
law 35504
subst 35503 717 35153 35252 35505
spec 23880 5 35445
subst 35500 35501 35476 35506 35507
refl 35496
law 35509
subst 35499 35495 35476 35508 35510
+ 35473 1
+ 127 9495
= 35512 35513
+ 717 1
= 35515 29021
all 35516
spec 23 112 3529
spec 35517 359 35518
spec 35514 13 35519
subst 35475 35496 35477 35511 35520
subst 35475 35477 35416 35494 35521
+ 23908 8
+ 35473 18
= 35524 35512
refl 35523
law 35526
subst 35525 8 13 28827 35527
+ 1 18
= 35410 35529
refl 35407
law 35531
subst 35530 17712 23908 35436 35532
subst 35414 35523 35472 35528 35533
subst 35414 35472 35416 35522 35534
subst 35414 35416 35417 35471 35535
subst 35413 113 17 35144 35536
subst 35411 717 127 35134 35537
mp 35408 35409 35538
intro 35539
mp 35406 3529 35540
intro 35541
gen 35542
mp 116 3529 35543
intro 35544
dne 35545
mp 35401 3529 35546
intro 35547
gen 35548
mp 131 3529 35549
intro 35550
dne 35551
intro 35552
intro 35553
gen 35554
gen 35555
gen 35556
gen 35557
mp 145 35396 35558
intro 35559
= 23916 17
spec 32897 8 3529
+ 359 18
= 35563 1
= 35563 13
= 1 26508
subst 35566 17603 112 3529 26630
subst 5086 112 17603 35567 10438
+ 1 35079
+ 26508 5
= 1 35570
= 35570 1
+ 26794 5
= 35573 1
+ 5 14622
spec 32 127 28884
+ 17 717
= 35577 25
spec 23869 1 23870
refl 23917
law 35580
subst 35578 128 14622 35579 35581
+ 26794 1
+ 17 2244
= 35583 35584
spec 28558 127 28559
spec 35585 1 35586
subst 35574 23917 35575 35582 35587
subst 35574 35575 35569 35576 35588
= 35570 13
spec 23869 5 23870
refl 23934
law 35592
subst 35590 17603 35079 35591 35593
subst 35572 35088 35569 35589 35594
subst 35571 23934 35569 35595 35593
+ 127 13
+ 359 28603
= 35598 1
+ 5 26508
= 35600 8
refl 35464
law 35602
subst 35601 17603 35079 35591 35603
spec 23881 1 23882
spec 29023 5 35605
subst 35599 35464 35569 35604 35606
= 35563 2244
refl 23916
law 35609
subst 35608 8 13 28827 35610
subst 35564 35597 35569 35607 35611
subst 35564 35569 23934 35596 35612
subst 35565 17603 112 35568 35613
subst 35564 113 17 35144 35614
mp 35561 35562 35615
intro 35616
mp 32899 3529 35617
intro 35618
gen 35619
mp 116 3529 35620
intro 35621
dne 35622
mp 17098 3529 35623
intro 35624
gen 35625
mp 116 3529 35626
intro 35627
dne 35628
intro 35629
intro 35630
gen 35631
gen 35632
gen 35633
mp 126 35560 35634
intro 35635
= 4273 1
spec 106 0 3529
= 10063 1
subst 35639 5 1 3529 4275
mp 35637 35638 35640
intro 35641
intro 35642
gen 35643
gen 35644
mp 111 35636 35645
intro 35646
= 18824 193
spec 100 51 3529
= 1 6
subst 35650 193 219 19873 34880
subst 19852 219 193 35651 19850
mp 35648 35649 35652
intro 35653
gen 35654
mp 103 35647 35655
intro 35656
spec 95 1 3529
mp 3 35658 33516
intro 35659
gen 35660
mp 98 35657 35661
intro 35662
= 4276 1
spec 90 0 3529
mp 35664 35665 19856
intro 35666
gen 35667
mp 93 35663 35668
intro 35669
* 69 193
* 5 193
* 17 35672
= 35671 35673
imp 84 35674
all 35675
* 59 0
* 5 18830
= 35677 35678
ind 84
* 69 0
= 35681 1
= 11443 70
= 1 15845
mul0 1
law 35685
refl 18830
law 35687
subst 35684 18830 0 35686 35688
refl 15845
law 35690
subst 35683 0 18830 35689 35691
= 1 11443
subst 35693 15845 0 15860 35691
subst 2531 15845 35678 35692 35694
mul0 59
law 35696
subst 35682 0 35678 35695 35697
mp 35679 35680 35698
* 279 6
= 35700 1
+ 82 69
* 279 5
+ 35703 279
= 35704 1
+ 83 69
+ 31721 279
= 35707 1
+ 59 5
* 17 35709
+ 69 17
* 112 35711
= 35712 313
= 1 2363
mulS 5 1
law 35715
refl 35672
law 35717
subst 35714 35672 35709 35716 35718
refl 35710
law 35720
subst 35713 35709 35672 35719 35721
= 1 35712
* 112 254
+ 31721 313
= 35724 35725
spec 16186 59 16187
spec 35726 5 35727
subst 35723 35710 35706 35728 35721
subst 35708 35710 35673 35722 35729
= 35704 17651
refl 35702
law 35732
subst 35731 82 83 3529 35733
subst 35705 35706 35673 35730 35734
mulS 69 1
law 35736
subst 35701 35702 35673 35735 35737
intro 35738
gen 35739
mp 35676 35699 35740
gen 35741
gen 35742
mp 87 35670 35743
intro 35744
* 17610 5
= 35746 1
* 1 18
* 5 17610
= 35749 1
+ 3361 64
+ 1921 2139
= 35752 1
+ 70 64
+ 148 2139
= 35755 1070
spec 66 1 3529
spec 65 5 35757
refl 35754
law 35759
subst 35756 64 59 35758 35760
= 35752 17528
spec 65 17 35757
refl 35751
law 35764
subst 35762 3361 70 35763 35765
subst 35753 35754 77 35761 35766
* 5 113
+ 1921 59
= 35768 35769
spec 73 17 10393
spec 35770 5 35771
subst 35750 35751 77 35767 35772
* 17610 1
* 1 17610
= 35774 35775
spec 66 18 3529
spec 35776 1 35777
subst 35747 35748 77 35773 35778
gen 35779
gen 35780
gen 35781
mp 81 35745 35782
intro 35783
* 17 34904
* 17 193
+ 69 35786
= 35785 35787
imp 72 35788
all 35789
* 5 4276
+ 59 15845
= 35791 35792
ind 72
* 17 4273
= 35795 1
= 69 1
+ 59 0
+ 69 0
= 35799 254
refl 35798
law 35801
subst 35800 0 15845 35694 35802
= 1 35799
add0 59
law 35805
subst 35804 35798 59 35806 35802
subst 35797 35798 35792 35803 35807
= 35795 70
refl 35791
law 35810
subst 35809 4276 1 19856 35811
subst 35796 59 35792 35808 35812
mp 35793 35794 35813
* 112 34916
= 35815 1
* 17 9
s 18
* 112 35818
= 35819 1
+ 68 17
* 112 18
+ 35822 112
= 35823 1
+ 71 17
+ 279 148
+ 35826 112
= 35827 1
+ 70 17
+ 69 35829
+ 148 112
+ 279 35831
= 35832 280
* 112 6
= 1 35834
mulS 17 1
law 35836
refl 35786
law 35838
subst 35835 35786 35829 35837 35839
refl 35830
law 35841
subst 35833 35829 35786 35840 35842
+ 35826 1
+ 279 1070
= 35844 35845
+ 25012 1
+ 385 8
= 35847 35848
all 35849
spec 23 69 3529
spec 35850 70 35851
spec 35846 17 35852
subst 35828 35830 35787 35843 35853
= 35823 17640
refl 35821
law 35856
subst 35855 68 71 3529 35857
subst 35824 35825 35787 35854 35858
mulS 17 8
law 35860
subst 35820 35821 35787 35859 35861
= 35815 313
addS 5 1
law 35864
refl 35785
law 35866
subst 35863 34904 9 35865 35867
subst 35816 35817 35787 35862 35868
intro 35869
gen 35870
mp 35790 35814 35871
gen 35872
gen 35873
mp 75 35784 35874
intro 35875
= 35672 32570
imp 65 35877
all 35878
= 18830 48
ind 65
= 15845 1
spec 49 1 3529
refl 48
law 35884
subst 3259 48 0 35883 35885
subst 35882 0 48 35886 35686
mp 35880 35881 35887
= 2363 1
= 35711 1
+ 64 5
* 6 17
= 1 35892
spec 62 1 3529
spec 61 5 35894
refl 32570
law 35896
subst 35893 32570 35891 35895 35897
= 35711 42
refl 35709
law 35900
subst 35899 59 64 3529 35901
subst 35890 35891 32570 35898 35902
subst 35889 35709 32570 35903 35716
intro 35904
gen 35905
mp 35879 35888 35906
gen 35907
mp 67 35876 35908
intro 35909
* 6 193
+ 35672 193
= 35911 35912
imp 61 35913
all 35914
+ 18830 0
= 34445 35916
ind 61
= 34449 1
= 1 15846
add0 18830
law 35921
refl 35916
law 35923
subst 35920 35916 18830 35922 35924
subst 2531 18830 35916 35925 35689
subst 35919 0 35916 35926 34453
mp 35917 35918 35927
* 168 6
= 35929 1
+ 31280 168
= 35931 1
+ 60 6
+ 69 5
+ 35934 168
= 35935 1
+ 60 5
s 35937
+ 35934 17
s 35939
= 35940 1
+ 35709 1
s 35942
+ 35711 5
s 35944
= 35945 1
+ 35709 193
+ 35711 6
= 35948 34906
refl 35947
law 35950
subst 35949 35709 35672 35719 35951
= 1 35948
addS 35709 1
law 35954
subst 35953 35947 35943 35955 35951
subst 35946 35947 35912 35952 35956
= 35940 193
+ 35934 1
+ 254 5
= 35959 35960
+ 687 1
+ 280 5
= 35962 35963
all 35964
spec 29 59 3529
spec 35965 1 35966
spec 35961 5 35967
refl 35938
law 35969
subst 35958 35937 35942 35968 35970
subst 35941 35943 35912 35957 35971
addS 60 5
law 35973
subst 35936 35938 35912 35972 35974
= 35931 22959
subst 35976 58 60 3529 34570
subst 35932 35933 35912 35975 35977
mulS 6 1
law 35979
subst 35930 34568 35912 35978 35980
intro 35981
gen 35982
mp 35915 35928 35983
gen 35984
mp 63 35910 35985
intro 35986
* 51 193
= 35988 193
imp 56 35989
all 35990
* 51 0
= 35992 0
ind 56
mul0 51
law 35995
mp 35993 35994 35996
* 51 6
= 35998 1
+ 55 51
+ 452 51
= 36001 1
+ 55 0
s 36003
s 4236
= 36005 1
subst 19866 55 1 3529 19868
= 36005 193
add0 55
law 36009
refl 36004
law 36011
subst 36008 36003 55 36010 36012
subst 36006 19839 193 36007 36013
addS 55 0
law 36015
subst 36002 36004 193 36014 36016
mulS 51 1
law 36018
subst 35999 36000 193 36017 36019
intro 36020
gen 36021
mp 35991 35997 36022
mp 57 35987 36023
intro 36024
= 10375 1
+ 18830 1
+ 15845 5
= 36028 1
= 36028 13
refl 36027
law 36031
subst 36030 18830 0 35686 36032
subst 36029 2 1 33516 36033
mulS 1 0
law 36035
subst 36026 36027 1 36034 36036
gen 36037
mp 54 36025 36038
intro 36039
* 0 193
= 36041 0
imp 49 36042
all 36043
* 0 0
= 36045 0
ind 49
mul0 0
law 36048
mp 36046 36047 36049
* 0 6
= 36051 1
+ 48 0
+ 3258 0
= 36054 1
add0 48
law 36056
subst 36055 48 0 3529 36057
mulS 0 1
law 36059
subst 36052 36053 0 36058 36060
intro 36061
gen 36062
mp 36044 36050 36063
mp 50 36040 36064
intro 36065
= 113 25
imp 36067 14425
= 128 8
imp 36069 4895
all 36070
spec 40 17 3529
spec 36071 5 36072
spec 36068 1 36073
= 135 1
= 34962 1
spec 14 5 19849
subst 36076 13 8 36077 3529
subst 36075 42 8 36078 34998
mp 36 36074 36079
intro 36080
gen 36081
gen 36082
gen 36083
mp 47 36066 36084
intro 36085
+ 17 193
= 36087 34904
imp 36088 37
imp 38 36089
all 36090
= 4273 4276
imp 36092 104
ind 38
subst 35639 4276 1 19856 3529
subst 402 4273 1 36095 34921
intro 36096
mp 36093 36094 36097
= 34958 9
inj 25 8
law 36100
+ 112 6
= 36102 1
subst 36103 34904 9 35865 3529
= 1 36102
addS 17 1
law 36106
refl 36087
law 36108
subst 36105 36087 34958 36107 36109
subst 34960 36087 9 36104 36110
mp 36099 36101 36111
mp 36 3529 36112
intro 36113
intro 36114
gen 36115
mp 36091 36098 36116
gen 36117
gen 36118
mp 41 36086 36119
intro 36120
+ 112 18
= 36122 1
+ 17610 5
= 36124 1
+ 28603 1
+ 17 112
+ 36127 1
= 36128 29281
spec 28558 17 28559
spec 36129 1 36130
= 36124 13
spec 17641 5 17642
refl 19
law 36134
subst 36132 18 28603 36133 36135
subst 36125 36126 31 36131 36136
= 1 36124
+ 17610 1
= 36139 29280
spec 23936 5 23937
spec 36140 1 36141
subst 36138 19 20 36142 36135
subst 36123 19 31 36137 36143
gen 36144
gen 36145
gen 36146
mp 35 36121 36147
intro 36148
+ 17 13
+ 135 17
= 1 36151
spec 23936 1 23937
spec 28557 5 36153
refl 26
law 36155
subst 36152 26 36150 36154 36156
= 36122 113
refl 20
law 36159
subst 36158 8 13 28827 36160
subst 36123 36150 26 36157 36161
subst 36125 20 26 36162 36142
gen 36163
gen 36164
gen 36165
mp 30 36149 36166
intro 36167
+ 18 193
+ 17 34904
= 36169 36170
imp 21 36171
all 36172
+ 8 0
+ 5 4276
= 36174 36175
ind 21
+ 18 0
= 36178 1
= 18 25
= 1 4273
refl 4276
law 36182
subst 36181 4276 1 19856 36183
refl 8
law 36185
subst 36180 1 4276 36184 36186
add0 8
law 36188
subst 36179 8 36175 36187 36189
mp 36176 36177 36190
+ 17610 6
= 36192 1
s 19
s 36124
= 36195 1
s 20
s 36122
= 36198 1
+ 17 9
+ 112 35818
= 36201 113
= 1 34916
subst 36203 34904 9 35865 34932
refl 36200
law 36205
subst 36202 9 34904 36204 36206
= 1 36201
addS 17 8
law 36209
subst 36208 36200 36197 36210 36206
subst 36199 36200 36170 36207 36211
= 36195 193
refl 36194
law 36214
subst 36213 19 20 3529 36215
subst 36196 36197 36170 36212 36216
addS 18 1
law 36218
subst 36193 36194 36170 36217 36219
intro 36220
gen 36221
mp 36173 36191 36222
gen 36223
gen 36224
mp 24 36168 36225
intro 36226
= 34904 31040
imp 14 36228
all 36229
= 4276 2
ind 14
+ 0 5
= 1 36233
refl 2
law 36235
subst 36234 2 1 33516 36236
subst 35637 1 2 36237 19856
mp 36231 36232 36238
= 35818 1
s 13
= 1 31043
spec 11 1 3529
spec 10 5 36243
subst 36242 31040 36241 36244 31073
= 35818 193
refl 9
law 36247
subst 36246 8 13 3529 36248
subst 36240 36241 31040 36245 36249
subst 34917 9 31040 36250 35865
intro 36251
gen 36252
mp 36230 36239 36253
gen 36254
mp 16 36227 36255
intro 36256
+ 6 193
s 34904
= 36258 36259
imp 10 36260
all 36261
+ 193 0
= 36263 19853
ind 10
+ 6 0
= 36266 1
subst 34858 1 4276 36184 34880
add0 193
law 36269
subst 36267 193 19853 36268 36270
mp 36264 36265 36271
+ 168 6
= 36273 1
s 7
s 31046
= 36276 1
s 9
s 35818
= 36279 193
refl 36278
law 36281
subst 36280 9 34904 36204 36282
= 36276 193
refl 36275
law 36285
subst 36284 7 9 3529 36286
subst 36277 36278 36259 36283 36287
addS 6 1
law 36289
subst 36274 36275 36259 36288 36290
intro 36291
gen 36292
mp 36262 36272 36293
gen 36294
mp 12 36257 36295
intro 36296
+ 0 193
= 36298 193
imp 3 36299
all 36300
= 15855 0
ind 3
mp 36302 36303 15857
+ 0 6
= 36305 1
s 2
s 36233
= 36308 193
refl 36307
law 36310
subst 36309 2 1 3529 36311
addS 0 1
law 36313
subst 36306 36307 193 36312 36314
intro 36315
gen 36316
mp 36301 36304 36317
mp 4 36297 36318"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 4
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part14.rest 2 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 4 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = (0 * n10))) → (((((n7 = 0) → (n11 = (0 * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = 0))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = (0 * n10))) → (((((n7 = 0) → (n11 = (0 * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = 0))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n1 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n0))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = (Nat.succ 0)))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = (0 * n10))) ∧ (((n7 = 0) → (n11 = (0 * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = 0))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = (Nat.succ 0)))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = n0))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = (0 * n10))) ∧ (((n7 = 0) → (n11 = (0 * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = 0))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))))))))))))))))))))))) → (n1 = n3)))))))) :=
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
