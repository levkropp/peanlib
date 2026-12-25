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
v n8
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
v n5
s 72
+ 73 3
v n6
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
v n11
= 24 104
imp 105 9
all 106
imp 107 9
imp 108 68
all 109
all 110
v n9
s 112
* 113 5
s 114
= 74 115
imp 116 9
all 117
imp 118 9
* 3 115
+ 120 72
= 13 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 119 126
imp 127 9
imp 128 9
imp 111 129
imp 130 9
imp 131 9
imp 22 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
= 13 0
= 5 0
imp 141 142
+ 1 3
= 144 32
imp 145 9
all 146
imp 147 9
= 31 39
imp 149 9
all 150
imp 151 9
* 32 13
+ 153 3
= 154 25
imp 155 9
imp 152 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 148 161
imp 162 9
imp 143 163
imp 164 9
= 2 0
= 3 5
imp 166 167
= 144 2
imp 169 9
all 170
imp 171 9
= 31 2
imp 173 9
all 174
imp 175 9
* 2 3
+ 177 5
= 178 13
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 172 185
imp 186 9
imp 168 187
imp 188 9
= 3 32
imp 189 190
imp 165 191
imp 140 192
all 193
all 194
all 195
v n12
= 24 197
imp 198 9
all 199
imp 200 9
imp 201 68
all 202
all 203
+ 113 3
v n10
s 206
* 207 5
s 208
= 205 209
imp 210 9
all 211
imp 212 9
* 3 209
+ 214 112
= 13 215
imp 216 9
all 217
imp 218 9
imp 219 9
imp 213 220
imp 221 9
imp 222 9
imp 204 223
imp 224 9
imp 225 9
imp 22 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 231 9
all 232
imp 233 9
= 75 0
= 72 0
imp 235 236
v n7
= 144 238
imp 239 9
all 240
imp 241 9
= 31 25
imp 243 9
all 244
imp 245 9
* 238 75
+ 247 3
v n13
= 248 249
imp 250 9
imp 246 251
imp 252 9
imp 253 9
all 254
imp 255 9
imp 242 256
imp 257 9
imp 237 258
imp 259 9
= 39 0
imp 235 261
* 238 72
+ 263 3
= 264 104
imp 265 9
imp 246 266
imp 267 9
imp 268 9
all 269
imp 270 9
imp 242 271
imp 272 9
imp 262 273
imp 274 9
= 32 0
imp 235 276
* 238 39
+ 278 3
= 279 206
imp 280 9
imp 246 281
imp 282 9
imp 283 9
all 284
imp 285 9
imp 242 286
imp 287 9
imp 277 288
imp 289 9
= 13 72
imp 166 291
s 32
+ 293 3
= 294 2
imp 295 9
all 296
imp 297 9
+ 177 32
= 299 75
imp 300 9
all 301
imp 302 9
imp 303 9
imp 298 304
imp 305 9
imp 172 306
imp 307 9
imp 292 308
imp 309 9
= 5 39
imp 166 311
= 24 2
imp 313 9
all 314
imp 315 9
+ 177 13
= 317 72
imp 318 9
all 319
imp 320 9
imp 321 9
imp 316 322
imp 323 9
imp 172 324
imp 325 9
imp 312 326
imp 327 9
imp 166 190
= 178 39
imp 330 9
all 331
imp 332 9
imp 333 9
imp 176 334
imp 335 9
imp 172 336
imp 337 9
imp 329 338
imp 339 9
* 0 5
= 3 341
imp 236 342
* 0 13
= 3 344
imp 261 345
imp 236 9
imp 261 9
= 3 0
imp 142 349
imp 141 350
imp 348 351
imp 347 352
= 5 1
imp 354 349
imp 141 355
imp 348 356
imp 347 357
= 13 1
imp 359 350
imp 348 360
imp 347 361
= 3 1
imp 354 363
imp 359 364
imp 348 365
imp 347 366
imp 367 9
imp 362 368
imp 369 9
imp 370 9
imp 358 371
imp 372 9
imp 373 9
imp 353 374
imp 375 9
imp 376 9
imp 346 377
imp 378 9
imp 379 9
imp 343 380
imp 381 9
imp 340 382
imp 328 383
imp 310 384
imp 290 385
imp 275 386
imp 260 387
imp 234 388
all 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
+ 5 3
= 398 1
imp 399 9
all 400
imp 401 9
* 3 13
= 5 403
imp 402 404
imp 397 405
imp 196 406
imp 103 407
all 408
all 409
all 410
all 411
all 412"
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
= 5 51
imp 268 297
imp 2537 191
imp 268 2539
= 17 51
imp 2541 297
imp 2537 1131
imp 2541 2543
imp 2544 89
imp 2542 2545
imp 2546 89
imp 2547 89
imp 2540 2548
imp 2549 89
imp 2550 89
imp 2538 2551
imp 2552 89
imp 2553 331
imp 2537 2554
imp 1953 2555
all 2556
all 2557
all 2558
= 169 1416
imp 2560 89
all 2561
imp 2562 89
imp 2563 1410
all 2564
all 2565
* 1414 5
s 2567
= 1477 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 750
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2566 2582
imp 2583 89
imp 2584 89
imp 466 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 169 935
imp 2594 89
all 2595
imp 2596 89
imp 2597 1410
all 2598
all 2599
s 757
* 2601 5
s 2602
= 1589 2603
imp 2604 89
all 2605
imp 2606 89
* 1 2603
+ 2608 359
= 17 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2607 2614
imp 2615 89
imp 2616 89
imp 2600 2617
imp 2618 89
imp 2619 89
imp 466 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
= 359 127
imp 291 2464
imp 2629 2630
imp 2628 2631
imp 2593 2632
all 2633
all 2634
all 2635
all 2636
all 2637
all 2638
= 902 0
= 17 127
imp 1689 2641
= 380 450
imp 2643 89
all 2644
imp 2645 89
+ 1700 112
= 2647 359
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 1695 2654
imp 2655 89
imp 2642 2656
imp 2657 89
imp 1689 1049
= 169 450
imp 2660 89
all 2661
imp 2662 89
+ 1700 17
= 2664 127
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 1695 2671
imp 2672 89
imp 2659 2673
imp 2674 89
* 757 5
= 1 2676
imp 1446 2677
* 750 17
= 1 2679
imp 1328 2680
imp 1446 89
imp 1328 89
= 1 902
imp 269 2684
imp 268 2685
imp 2683 2686
imp 2682 2687
= 1 757
imp 2537 2689
imp 268 2690
imp 2683 2691
imp 2682 2692
= 1 750
imp 269 2694
imp 2541 2695
imp 2683 2696
imp 2682 2697
= 1 359
imp 2537 2699
imp 2541 2700
imp 2683 2701
imp 2682 2702
imp 2703 89
imp 2698 2704
imp 2705 89
imp 2706 89
imp 2693 2707
imp 2708 89
imp 2709 89
imp 2688 2710
imp 2711 89
imp 2712 89
imp 2681 2713
imp 2714 89
imp 2715 89
imp 2678 2716
imp 2717 89
imp 2701 89
imp 2696 2719
imp 2720 89
imp 2721 89
imp 2691 2722
imp 2723 89
imp 2724 89
imp 2686 2725
imp 2726 89
imp 2718 2727
imp 2675 2728
imp 2658 2729
imp 2640 2730
all 2731
all 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
imp 2553 191
imp 269 2741
imp 1953 2742
all 2743
all 2744
all 2745
= 1589 112
imp 2747 89
all 2748
imp 2749 89
imp 2750 2475
imp 1616 2751
all 2752
all 2753
all 2754
all 2755
all 2756
imp 2023 186
imp 2218 2758
imp 430 2759
imp 2243 2760
all 2761
all 2762
all 2763
all 2764
all 2765
= 1477 359
imp 2767 89
all 2768
imp 2769 89
imp 291 2474
imp 2770 2771
imp 2628 2772
imp 2593 2773
all 2774
all 2775
all 2776
all 2777
all 2778
all 2779
= 1589 750
imp 2781 89
all 2782
imp 2783 89
imp 2784 2771
imp 2628 2785
imp 2593 2786
all 2787
all 2788
all 2789
all 2790
all 2791
all 2792
= 127 359
imp 2794 89
imp 2795 2771
imp 2628 2796
imp 2593 2797
all 2798
all 2799
all 2800
all 2801
all 2802
all 2803
v n16
= 169 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 1410
all 2810
all 2811
s 1648
+ 2813 1
v n14
s 2815
* 2816 5
s 2817
= 2814 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 1648
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 2831 89
imp 2812 2832
imp 2833 89
imp 2834 89
imp 466 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
v n19
= 169 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 1410
all 2849
all 2850
v n17
s 2852
* 2853 5
s 2854
= 1589 2855
imp 2856 89
all 2857
imp 2858 89
* 1 2855
+ 2860 359
= 17 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2859 2866
imp 2867 89
imp 2868 89
imp 2851 2869
imp 2870 89
imp 2871 89
imp 466 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
= 280 2805
imp 2881 89
imp 278 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 274 2887
imp 2888 89
imp 270 2889
imp 2890 89
= 1 1469
imp 1765 2892
imp 2891 2893
imp 2880 2894
all 2895
all 2896
all 2897
+ 1478 1
= 2899 1419
imp 2900 89
all 2901
imp 2902 89
+ 1424 935
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 1413 2912
imp 2913 89
imp 2914 89
imp 466 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
= 750 0
imp 2924 1445
= 219 757
imp 2926 89
all 2927
imp 2928 89
= 7 902
imp 2930 89
all 2931
imp 2932 89
* 757 750
+ 2934 1
v n21
= 2935 2936
imp 2937 89
imp 2933 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2929 2943
imp 2944 89
imp 2925 2945
imp 2946 89
imp 2924 1446
* 757 359
+ 2949 1
= 2950 2844
imp 2951 89
imp 2933 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2929 2957
imp 2958 89
imp 2948 2959
imp 2960 89
imp 2924 1328
* 757 127
+ 2963 1
v n18
= 2964 2965
imp 2966 89
imp 2933 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2929 2972
imp 2973 89
imp 2962 2974
imp 2975 89
= 17 359
imp 1689 2977
= 2647 750
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2646 2983
imp 2984 89
imp 1695 2985
imp 2986 89
imp 2978 2987
imp 2988 89
= 5 127
imp 1689 2990
= 2664 359
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2663 2996
imp 2997 89
imp 1695 2998
imp 2999 89
imp 2991 3000
imp 3001 89
imp 1689 311
= 1754 127
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 1753 3008
imp 3009 89
imp 1695 3010
imp 3011 89
imp 3003 3012
imp 3013 89
* 0 5
= 1 3015
imp 1445 3016
* 0 17
= 1 3018
imp 1446 3019
imp 1445 89
imp 2682 2538
imp 3021 3022
imp 2682 2540
imp 3021 3024
imp 2682 2542
imp 3021 3026
imp 2682 2544
imp 3021 3028
imp 3029 89
imp 3027 3030
imp 3031 89
imp 3032 89
imp 3025 3033
imp 3034 89
imp 3035 89
imp 3023 3036
imp 3037 89
imp 3038 89
imp 3020 3039
imp 3040 89
imp 3041 89
imp 3017 3042
imp 3043 89
imp 3014 3044
imp 3002 3045
imp 2989 3046
imp 2976 3047
imp 2961 3048
imp 2947 3049
imp 2923 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
= 2935 1648
imp 3060 89
imp 2933 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 2929 3066
imp 3067 89
imp 2925 3068
imp 3069 89
= 2950 1469
imp 3071 89
imp 2933 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 2929 3077
imp 3078 89
imp 2948 3079
imp 3080 89
= 2964 1416
imp 3082 89
imp 2933 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 2929 3088
imp 3089 89
imp 2962 3090
imp 3091 89
= 757 1469
imp 3093 2684
imp 3093 89
imp 3095 191
imp 3096 89
imp 3094 3097
imp 3098 89
imp 3014 3099
imp 3002 3100
imp 2989 3101
imp 3092 3102
imp 3081 3103
imp 3070 3104
imp 2923 3105
imp 3059 3106
imp 2898 3107
imp 2843 3108
all 3109
all 3110
all 3111
all 3112
all 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
all 3121
* 1 17
= 5 3123
hyp
= 112 1209
refl 1
law 3127
subst 1748 1 51 3125 3128
* 51 112
= 1 3130
* 51 17
spec 56 17 3125
refl 3132
law 3134
subst 3131 3132 17 3133 3135
subst 3126 51 1 3129 3136
= 280 1416
imp 3138 89
imp 278 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 274 3144
imp 3145 89
imp 270 3146
imp 3147 89
imp 3148 1767
imp 1827 3149
imp 1712 3150
imp 1468 3151
imp 1803 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
= 1457 1416
imp 3161 89
imp 1455 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 1451 3167
imp 3168 89
imp 1447 3169
imp 3170 89
imp 3171 1841
imp 1803 3172
all 3173
all 3174
all 3175
all 3176
all 3177
all 3178
all 3179
imp 3180 402
spec 2535 5 3125
spec 3181 17 3182
imp 1445 269
+ 2679 1
= 3185 1416
imp 3186 89
imp 1455 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 1451 3192
imp 3193 89
imp 3184 3194
imp 3195 89
imp 2924 191
+ 2676 1
= 3198 1648
imp 3199 89
imp 2933 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 2929 3205
imp 3206 89
imp 3197 3207
imp 3208 89
imp 3209 89
all 3210
= 254 2815
imp 3212 89
imp 253 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 301 3218
imp 3219 89
imp 297 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
spec 309 1469 3125
spec 3225 359 3226
= 127 5
imp 1765 89
all 3229
spec 352 1 3125
spec 351 450 3231
= 359 17
= 902 1390
imp 3234 89
= 750 1
= 17 112
imp 1689 3237
= 2647 127
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 2646 3243
imp 3244 89
imp 1695 3245
imp 3246 89
imp 3238 3247
imp 3248 89
= 757 0
imp 3250 1328
= 219 902
imp 3252 89
all 3253
imp 3254 89
= 7 935
imp 3256 89
all 3257
imp 3258 89
* 902 127
+ 3260 1
= 3261 1390
imp 3262 89
imp 3259 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3255 3268
imp 3269 89
imp 3251 3270
imp 3271 89
= 169 1648
imp 3273 89
all 3274
imp 3275 89
imp 3276 1410
all 3277
all 3278
+ 1417 1
s 1469
* 3281 5
s 3282
= 3280 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 1416
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
imp 3296 89
imp 3279 3297
imp 3298 89
imp 3299 89
imp 466 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
= 169 2852
imp 3309 89
all 3310
imp 3311 89
imp 3312 1410
all 3313
all 3314
+ 2816 1
s 1639
* 3317 5
s 3318
= 3316 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 2815
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 89
imp 3315 3333
imp 3334 89
imp 3335 89
imp 466 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 169 2965
imp 3345 89
all 3346
imp 3347 89
imp 3348 1410
all 3349
all 3350
+ 3317 1
s 2805
* 3353 5
s 3354
= 3352 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 1639
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3368 89
imp 3351 3369
imp 3370 89
imp 3371 89
imp 466 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
= 169 2815
imp 3381 89
all 3382
imp 3383 89
imp 3384 1410
all 3385
all 3386
+ 3281 1
s 1390
* 3389 5
s 3390
= 3388 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 1469
= 17 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
imp 3404 89
imp 3387 3405
imp 3406 89
imp 3407 89
imp 466 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 935 1648
imp 3417 89
imp 2640 1446
= 219 935
imp 3420 89
all 3421
imp 3422 89
= 7 1416
imp 3424 89
all 3425
imp 3426 89
* 935 359
+ 3428 1
= 3429 1648
imp 3430 89
imp 3427 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3423 3436
imp 3437 89
imp 3419 3438
imp 3439 89
= 1 127
imp 1689 3441
= 1754 359
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 1753 3447
imp 3448 89
imp 1695 3449
imp 3450 89
imp 3442 3451
imp 3452 89
imp 3453 191
imp 3440 3454
imp 3418 3455
imp 3416 3456
imp 3380 3457
+ 3353 1
= 3459 2855
imp 3460 89
all 3461
imp 3462 89
+ 2860 2805
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
imp 3471 89
imp 2851 3472
imp 3473 89
imp 3474 89
imp 466 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
= 169 1639
imp 3484 89
all 3485
imp 3486 89
imp 3487 1410
all 3488
all 3489
+ 3389 1
* 2813 5
s 3492
= 3491 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 1390
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
imp 3506 89
imp 3490 3507
imp 3508 89
imp 3509 89
imp 466 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
= 1416 2815
imp 3519 89
= 935 0
imp 3521 269
= 219 1416
imp 3523 89
all 3524
imp 3525 89
= 7 1469
imp 3527 89
all 3528
imp 3529 89
* 1416 17
+ 3531 1
= 3532 2815
imp 3533 89
imp 3530 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3526 3539
imp 3540 89
imp 3522 3541
imp 3542 89
imp 3543 2474
imp 3520 3544
imp 3518 3545
imp 3483 3546
all 3547
v n20
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 1410
all 3554
all 3555
+ 2853 1
s 2965
* 3558 5
s 3559
= 3557 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 2852
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
imp 3573 89
imp 3556 3574
imp 3575 89
imp 3576 89
imp 466 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
= 1589 2818
imp 3586 89
all 3587
imp 3588 89
+ 2823 359
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 2812 3598
imp 3599 89
imp 3600 89
imp 466 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
= 1469 1639
imp 3610 89
= 280 1639
imp 3612 89
imp 278 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 274 3618
imp 3619 89
imp 270 3620
imp 3621 89
imp 3622 2474
imp 3611 3623
imp 3609 3624
imp 3585 3625
all 3626
all 3627
= 169 2936
imp 3629 89
all 3630
imp 3631 89
imp 3632 1410
all 3633
all 3634
s 2844
* 3636 5
s 3637
= 1477 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 750
= 17 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
imp 3651 89
imp 3635 3652
imp 3653 89
imp 3654 89
imp 466 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
= 1589 3319
imp 3664 89
all 3665
imp 3666 89
+ 3324 359
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 3315 3676
imp 3677 89
imp 3678 89
imp 466 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
= 1390 2805
imp 3688 89
imp 3689 2771
imp 3687 3690
imp 3663 3691
all 3692
all 3693
all 3694
v n22
= 169 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 1410
all 3701
all 3702
s 3549
* 3704 5
s 3705
= 1477 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 750
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
imp 3719 89
imp 3703 3720
imp 3721 89
imp 3722 89
imp 466 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
= 127 2852
imp 3732 89
imp 3733 2771
imp 2628 3734
imp 3731 3735
all 3736
all 3737
all 3738
all 3739
spec 2803 1390 3125
spec 3740 902 3741
spec 3695 1469 3742
spec 3628 757 3743
spec 3548 112 3744
spec 3458 17 3745
mp 3344 3746 3125
mp 3308 3747 3125
mp 3235 3748 3125
mp 3272 3749 3125
mp 3249 3750 3125
refl 17
law 3752
subst 311 17 0 3751 3753
= 359 935
imp 3234 3755
imp 3235 1445
imp 3757 89
imp 3756 3758
= 359 750
imp 1689 3760
= 1477 450
imp 3762 89
all 3763
imp 3764 89
+ 1700 750
= 3766 757
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 1695 3773
imp 3774 89
imp 3761 3775
imp 3776 89
imp 3250 2924
* 902 757
+ 3779 1
= 3780 1469
imp 3781 89
imp 3259 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3255 3787
imp 3788 89
imp 3778 3789
imp 3790 89
imp 3250 269
* 902 17
+ 3793 1
= 3794 2815
imp 3795 89
imp 3259 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3255 3801
imp 3802 89
imp 3792 3803
imp 3804 89
= 2935 3696
imp 3806 89
imp 2933 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 2929 3812
imp 3813 89
imp 2925 3814
imp 3815 89
= 2950 3549
imp 3817 89
imp 2933 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 2929 3823
imp 3824 89
imp 2948 3825
imp 3826 89
= 2964 2844
imp 3828 89
imp 2933 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 2929 3834
imp 3835 89
imp 2962 3836
imp 3837 89
imp 3838 3047
imp 3827 3839
imp 3816 3840
imp 2923 3841
all 3842
all 3843
all 3844
all 3845
all 3846
all 3847
all 3848
all 3849
= 1589 3560
imp 3851 89
all 3852
imp 3853 89
+ 3565 359
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 3556 3863
imp 3864 89
imp 3865 89
imp 466 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
= 280 2852
imp 3875 89
imp 278 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 274 3881
imp 3882 89
imp 270 3883
imp 3884 89
= 1 1390
imp 1765 3886
imp 3885 3887
imp 3874 3888
all 3889
all 3890
all 3891
= 1589 3638
imp 3893 89
all 3894
imp 3895 89
+ 3643 359
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 3635 3905
imp 3906 89
imp 3907 89
imp 466 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
= 280 2965
imp 3917 89
imp 278 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 274 3923
imp 3924 89
imp 270 3925
imp 3926 89
= 1 1648
imp 1765 3928
imp 3927 3929
imp 3916 3930
all 3931
all 3932
all 3933
v n23
= 2935 3935
imp 3936 89
imp 2933 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 2929 3942
imp 3943 89
imp 2925 3944
imp 3945 89
= 2950 2936
imp 3947 89
imp 2933 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 2929 3953
imp 3954 89
imp 2948 3955
imp 3956 89
= 2964 3549
imp 3958 89
imp 2933 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 2929 3964
imp 3965 89
imp 2962 3966
imp 3967 89
imp 3968 3047
imp 3957 3969
imp 3946 3970
imp 2923 3971
all 3972
all 3973
all 3974
all 3975
all 3976
all 3977
all 3978
all 3979
imp 2640 268
* 935 112
+ 3982 1
= 3983 1639
imp 3984 89
imp 3427 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3423 3990
imp 3991 89
imp 3981 3992
imp 3993 89
imp 2640 3250
* 935 902
+ 3996 1
= 3997 1390
imp 3998 89
imp 3427 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3423 4004
imp 4005 89
imp 3995 4006
imp 4007 89
= 5 17
imp 1689 4009
= 2664 112
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 2663 4015
imp 4016 89
imp 1695 4017
imp 4018 89
imp 4010 4019
imp 4020 89
imp 1689 2689
= 1754 902
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 1753 4027
imp 4028 89
imp 1695 4029
imp 4030 89
imp 4022 4031
imp 4032 89
= 1 1416
imp 3417 4034
imp 3418 191
imp 4036 89
imp 4035 4037
imp 4038 89
imp 4033 4039
imp 1712 4040
imp 4021 4041
imp 4008 4042
imp 3440 4043
imp 3994 4044
imp 3416 4045
imp 3980 4046
imp 3934 4047
imp 3380 4048
= 1589 3706
imp 4050 89
all 4051
imp 4052 89
+ 3711 359
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 3703 4062
imp 4063 89
imp 4064 89
imp 466 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
= 280 2844
imp 4074 89
imp 278 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 274 4080
imp 4081 89
imp 270 4082
imp 4083 89
= 1 2815
imp 1765 4085
imp 4084 4086
imp 4073 4087
all 4088
all 4089
all 4090
v n24
= 2935 4092
imp 4093 89
imp 2933 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 2929 4099
imp 4100 89
imp 2925 4101
imp 4102 89
= 2950 3696
imp 4104 89
imp 2933 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 2929 4110
imp 4111 89
imp 2948 4112
imp 4113 89
= 2964 2936
imp 4115 89
imp 2933 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 2929 4121
imp 4122 89
imp 2962 4123
imp 4124 89
imp 4125 3047
imp 4114 4126
imp 4103 4127
imp 2923 4128
all 4129
all 4130
all 4131
all 4132
all 4133
all 4134
all 4135
all 4136
imp 3521 1328
* 1416 127
+ 4139 1
= 4140 2805
imp 4141 89
imp 3530 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 3526 4147
imp 4148 89
imp 4138 4149
imp 4150 89
imp 3521 1445
* 1416 750
+ 4153 1
= 4154 2815
imp 4155 89
imp 3530 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 3526 4161
imp 4162 89
imp 4152 4163
imp 4164 89
imp 3521 2640
* 1416 935
+ 4167 1
= 4168 1648
imp 4169 89
imp 3530 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 3526 4175
imp 4176 89
imp 4166 4177
imp 4178 89
= 5 359
imp 1689 4180
= 2664 750
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 2663 4186
imp 4187 89
imp 1695 4188
imp 4189 89
imp 4181 4190
imp 4191 89
imp 1689 2684
= 1754 935
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 1753 4198
imp 4199 89
imp 1695 4200
imp 4201 89
imp 4193 4202
imp 4203 89
imp 3519 2892
imp 3520 191
imp 4206 89
imp 4205 4207
imp 4208 89
imp 4204 4209
imp 4192 4210
imp 3249 4211
imp 4179 4212
imp 4165 4213
imp 4151 4214
imp 3518 4215
imp 4137 4216
imp 4091 4217
imp 3483 4218
all 4219
= 169 3935
imp 4221 89
all 4222
imp 4223 89
imp 4224 1410
all 4225
all 4226
s 2936
* 4228 5
s 4229
= 1589 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 359
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 89
imp 4227 4244
imp 4245 89
imp 4246 89
imp 466 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
= 280 3549
imp 4256 89
imp 278 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 274 4262
imp 4263 89
imp 270 4264
imp 4265 89
= 1 1639
imp 1765 4267
imp 4266 4268
imp 4255 4269
all 4270
all 4271
all 4272
v n25
= 2935 4274
imp 4275 89
imp 2933 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 2929 4281
imp 4282 89
imp 2925 4283
imp 4284 89
= 2950 3935
imp 4286 89
imp 2933 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 2929 4292
imp 4293 89
imp 2948 4294
imp 4295 89
= 2964 3696
imp 4297 89
imp 2933 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 2929 4303
imp 4304 89
imp 2962 4305
imp 4306 89
imp 4307 3047
imp 4296 4308
imp 4285 4309
imp 2923 4310
all 4311
all 4312
all 4313
all 4314
all 4315
all 4316
all 4317
all 4318
= 1416 0
imp 4320 1446
= 219 1469
imp 4322 89
all 4323
imp 4324 89
= 7 1390
imp 4326 89
all 4327
imp 4328 89
* 1469 359
+ 4330 1
= 4331 2852
imp 4332 89
imp 4329 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4325 4338
imp 4339 89
imp 4321 4340
imp 4341 89
imp 4320 2924
* 1469 757
+ 4344 1
= 4345 1639
imp 4346 89
imp 4329 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4325 4352
imp 4353 89
imp 4343 4354
imp 4355 89
imp 4320 3521
* 1469 1416
+ 4358 1
= 4359 2815
imp 4360 89
imp 4329 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4325 4366
imp 4367 89
imp 4357 4368
imp 4369 89
= 5 750
imp 1689 4371
= 2664 757
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 2663 4377
imp 4378 89
imp 1695 4379
imp 4380 89
imp 4372 4381
imp 4382 89
= 1 935
imp 1689 4384
= 1754 1416
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 1753 4390
imp 4391 89
imp 1695 4392
imp 4393 89
imp 4385 4394
imp 4395 89
imp 3610 3886
imp 3611 191
imp 4398 89
imp 4397 4399
imp 4400 89
imp 4396 4401
imp 4383 4402
imp 2658 4403
imp 4370 4404
imp 4356 4405
imp 4342 4406
imp 2843 4407
imp 4319 4408
imp 4273 4409
imp 3585 4410
all 4411
all 4412
+ 3558 1
= 4414 3638
imp 4415 89
all 4416
imp 4417 89
+ 3643 2965
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
imp 3635 4427
imp 4428 89
imp 4429 89
imp 466 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
= 169 4092
imp 4439 89
all 4440
imp 4441 89
imp 4442 1410
all 4443
all 4444
s 3696
* 4446 5
s 4447
= 1589 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 359
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4445 4462
imp 4463 89
imp 4464 89
imp 466 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
= 280 2936
imp 4474 89
imp 278 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 274 4480
imp 4481 89
imp 270 4482
imp 4483 89
= 1 2805
imp 1765 4485
imp 4484 4486
imp 4473 4487
all 4488
all 4489
all 4490
v n26
= 2935 4492
imp 4493 89
imp 2933 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 2929 4499
imp 4500 89
imp 2925 4501
imp 4502 89
= 2950 4092
imp 4504 89
imp 2933 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 2929 4510
imp 4511 89
imp 2948 4512
imp 4513 89
= 2964 3935
imp 4515 89
imp 2933 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 2929 4521
imp 4522 89
imp 2962 4523
imp 4524 89
imp 4525 3047
imp 4514 4526
imp 4503 4527
imp 2923 4528
all 4529
all 4530
all 4531
all 4532
all 4533
all 4534
all 4535
all 4536
= 1469 0
imp 4538 1445
= 219 1390
imp 4540 89
all 4541
imp 4542 89
= 7 1648
imp 4544 89
all 4545
imp 4546 89
* 1390 750
+ 4548 1
= 4549 2965
imp 4550 89
imp 4547 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4543 4556
imp 4557 89
imp 4539 4558
imp 4559 89
imp 4538 3250
* 1390 902
+ 4562 1
= 4563 2805
imp 4564 89
imp 4547 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4543 4570
imp 4571 89
imp 4561 4572
imp 4573 89
imp 4538 1328
* 1390 127
+ 4576 1
= 4577 1639
imp 4578 89
imp 4547 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4543 4584
imp 4585 89
imp 4575 4586
imp 4587 89
= 5 757
imp 1689 4589
= 2664 902
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 2663 4595
imp 4596 89
imp 1695 4597
imp 4598 89
imp 4590 4599
imp 4600 89
imp 3688 3928
imp 3689 191
imp 4603 89
imp 4602 4604
imp 4605 89
imp 3014 4606
imp 4601 4607
imp 2989 4608
imp 4588 4609
imp 4574 4610
imp 4560 4611
imp 3344 4612
imp 4537 4613
imp 4491 4614
imp 4438 4615
all 4616
all 4617
all 4618
+ 3636 1
= 4620 3706
imp 4621 89
all 4622
imp 4623 89
+ 3711 2844
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
imp 3703 4633
imp 4634 89
imp 4635 89
imp 466 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
= 169 4274
imp 4645 89
all 4646
imp 4647 89
imp 4648 1410
all 4649
all 4650
s 3935
* 4652 5
s 4653
= 1589 4654
imp 4655 89
all 4656
imp 4657 89
* 1 4654
+ 4659 359
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4658 4665
imp 4666 89
imp 4667 89
imp 4651 4668
imp 4669 89
imp 4670 89
imp 466 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
= 280 3696
imp 4680 89
imp 278 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 274 4686
imp 4687 89
imp 270 4688
imp 4689 89
= 1 2852
imp 1765 4691
imp 4690 4692
imp 4679 4693
all 4694
all 4695
all 4696
v n27
= 2935 4698
imp 4699 89
imp 2933 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 2929 4705
imp 4706 89
imp 2925 4707
imp 4708 89
= 2950 4274
imp 4710 89
imp 2933 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 2929 4716
imp 4717 89
imp 2948 4718
imp 4719 89
= 2964 4092
imp 4721 89
imp 2933 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 2929 4727
imp 4728 89
imp 2962 4729
imp 4730 89
imp 4731 3047
imp 4720 4732
imp 4709 4733
imp 2923 4734
all 4735
all 4736
all 4737
all 4738
all 4739
all 4740
all 4741
all 4742
= 1390 0
imp 4744 2924
= 219 1648
imp 4746 89
all 4747
imp 4748 89
= 7 2815
imp 4750 89
all 4751
imp 4752 89
* 1648 757
+ 4754 1
= 4755 2844
imp 4756 89
imp 4753 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4749 4762
imp 4763 89
imp 4745 4764
imp 4765 89
imp 4744 1446
* 1648 359
+ 4768 1
= 4769 2852
imp 4770 89
imp 4753 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4749 4776
imp 4777 89
imp 4767 4778
imp 4779 89
imp 4744 1328
* 1648 127
+ 4782 1
= 4783 2805
imp 4784 89
imp 4753 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4749 4790
imp 4791 89
imp 4781 4792
imp 4793 89
= 17 750
imp 1689 4795
= 2647 757
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 2646 4801
imp 4802 89
imp 1695 4803
imp 4804 89
imp 4796 4805
imp 4806 89
= 1648 2852
imp 4808 4085
imp 4808 89
imp 4810 191
imp 4811 89
imp 4809 4812
imp 4813 89
imp 3014 4814
imp 3002 4815
imp 4807 4816
imp 4794 4817
imp 4780 4818
imp 4766 4819
imp 3380 4820
imp 4743 4821
imp 4697 4822
imp 4644 4823
all 4824
all 4825
all 4826
all 4827
+ 3704 1
= 4829 4230
imp 4830 89
all 4831
imp 4832 89
+ 4235 3549
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4841 89
imp 4227 4842
imp 4843 89
imp 4844 89
imp 466 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
= 169 4492
imp 4854 89
all 4855
imp 4856 89
imp 4857 1410
all 4858
all 4859
s 4092
* 4861 5
s 4862
= 1589 4863
imp 4864 89
all 4865
imp 4866 89
* 1 4863
+ 4868 359
= 17 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
imp 4876 89
imp 4860 4877
imp 4878 89
imp 4879 89
imp 466 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
= 280 3935
imp 4889 89
imp 278 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 274 4895
imp 4896 89
imp 270 4897
imp 4898 89
= 1 2965
imp 1765 4900
imp 4899 4901
imp 4888 4902
all 4903
all 4904
all 4905
v n28
= 2935 4907
imp 4908 89
imp 2933 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 2929 4914
imp 4915 89
imp 2925 4916
imp 4917 89
= 2950 4492
imp 4919 89
imp 2933 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 2929 4925
imp 4926 89
imp 2948 4927
imp 4928 89
= 2964 4274
imp 4930 89
imp 2933 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 2929 4936
imp 4937 89
imp 2962 4938
imp 4939 89
imp 4940 3047
imp 4929 4941
imp 4918 4942
imp 2923 4943
all 4944
all 4945
all 4946
all 4947
all 4948
all 4949
all 4950
all 4951
= 1648 0
imp 4953 1445
= 219 2815
imp 4955 89
all 4956
imp 4957 89
= 7 1639
imp 4959 89
all 4960
imp 4961 89
* 2815 750
+ 4963 1
= 4964 3549
imp 4965 89
imp 4962 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4958 4971
imp 4972 89
imp 4954 4973
imp 4974 89
imp 4953 1446
* 2815 359
+ 4977 1
= 4978 2965
imp 4979 89
imp 4962 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4958 4985
imp 4986 89
imp 4976 4987
imp 4988 89
imp 4953 1328
* 2815 127
+ 4991 1
= 4992 2852
imp 4993 89
imp 4962 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4958 4999
imp 5000 89
imp 4990 5001
imp 5002 89
= 2815 2965
imp 5004 4267
imp 5004 89
imp 5006 191
imp 5007 89
imp 5005 5008
imp 5009 89
imp 3014 5010
imp 3002 5011
imp 2989 5012
imp 5003 5013
imp 4989 5014
imp 4975 5015
imp 3483 5016
imp 4952 5017
imp 4906 5018
imp 4853 5019
all 5020
all 5021
all 5022
all 5023
all 5024
+ 4228 1
= 5026 4448
imp 5027 89
all 5028
imp 5029 89
+ 4453 2936
= 17 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 89
imp 4445 5039
imp 5040 89
imp 5041 89
imp 466 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
= 169 4698
imp 5051 89
all 5052
imp 5053 89
imp 5054 1410
all 5055
all 5056
s 4274
* 5058 5
s 5059
= 1589 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 359
= 17 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
imp 5073 89
imp 5057 5074
imp 5075 89
imp 5076 89
imp 466 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
= 280 4092
imp 5086 89
imp 278 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 274 5092
imp 5093 89
imp 270 5094
imp 5095 89
= 1 2844
imp 1765 5097
imp 5096 5098
imp 5085 5099
all 5100
all 5101
all 5102
v n29
= 2935 5104
imp 5105 89
imp 2933 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 2929 5111
imp 5112 89
imp 2925 5113
imp 5114 89
= 2950 4698
imp 5116 89
imp 2933 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 2929 5122
imp 5123 89
imp 2948 5124
imp 5125 89
= 2964 4492
imp 5127 89
imp 2933 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 2929 5133
imp 5134 89
imp 2962 5135
imp 5136 89
imp 5137 3047
imp 5126 5138
imp 5115 5139
imp 2923 5140
all 5141
all 5142
all 5143
all 5144
all 5145
all 5146
all 5147
all 5148
= 2899 3560
imp 5150 89
all 5151
imp 5152 89
+ 3565 935
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 89
imp 3556 5162
imp 5163 89
imp 5164 89
imp 466 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
= 1639 2844
imp 5174 4485
imp 5174 89
imp 5176 191
imp 5177 89
imp 5175 5178
imp 5179 89
imp 3014 5180
imp 3002 5181
imp 2989 5182
imp 2976 5183
imp 2961 5184
imp 2947 5185
imp 5173 5186
imp 5149 5187
imp 5103 5188
imp 5050 5189
all 5190
all 5191
all 5192
all 5193
all 5194
all 5195
+ 4446 1
= 5197 4654
imp 5198 89
all 5199
imp 5200 89
+ 4659 3696
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
imp 4651 5210
imp 5211 89
imp 5212 89
imp 466 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 169 4907
imp 5222 89
all 5223
imp 5224 89
imp 5225 1410
all 5226
all 5227
s 4492
* 5229 5
s 5230
= 1589 5231
imp 5232 89
all 5233
imp 5234 89
* 1 5231
+ 5236 359
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5235 5242
imp 5243 89
imp 5244 89
imp 5228 5245
imp 5246 89
imp 5247 89
imp 466 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
= 280 4274
imp 5257 89
imp 278 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 274 5263
imp 5264 89
imp 270 5265
imp 5266 89
= 1 3549
imp 1765 5268
imp 5267 5269
imp 5256 5270
all 5271
all 5272
all 5273
v n30
= 2935 5275
imp 5276 89
imp 2933 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 2929 5282
imp 5283 89
imp 2925 5284
imp 5285 89
= 2950 4907
imp 5287 89
imp 2933 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 2929 5293
imp 5294 89
imp 2948 5295
imp 5296 89
= 2964 4698
imp 5298 89
imp 2933 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 2929 5304
imp 5305 89
imp 2962 5306
imp 5307 89
imp 5308 3047
imp 5297 5309
imp 5286 5310
imp 2923 5311
all 5312
all 5313
all 5314
all 5315
all 5316
all 5317
all 5318
all 5319
= 757 3549
imp 5321 4691
imp 5321 89
imp 5323 191
imp 5324 89
imp 5322 5325
imp 5326 89
imp 3014 5327
imp 3002 5328
imp 2989 5329
imp 3838 5330
imp 3827 5331
imp 3816 5332
imp 2923 5333
imp 5320 5334
imp 5274 5335
imp 5221 5336
all 5337
all 5338
all 5339
all 5340
all 5341
all 5342
all 5343
+ 4652 1
= 5345 4863
imp 5346 89
all 5347
imp 5348 89
+ 4868 3935
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5349 5355
imp 5356 89
imp 5357 89
imp 4860 5358
imp 5359 89
imp 5360 89
imp 466 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
= 169 5104
imp 5370 89
all 5371
imp 5372 89
imp 5373 1410
all 5374
all 5375
s 4698
* 5377 5
s 5378
= 1589 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 359
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
imp 5392 89
imp 5376 5393
imp 5394 89
imp 5395 89
imp 466 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 280 4492
imp 5405 89
imp 278 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 274 5411
imp 5412 89
imp 270 5413
imp 5414 89
imp 5415 2893
imp 5404 5416
all 5417
all 5418
all 5419
v n31
= 2935 5421
imp 5422 89
imp 2933 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 2929 5428
imp 5429 89
imp 2925 5430
imp 5431 89
= 2950 5104
imp 5433 89
imp 2933 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 2929 5439
imp 5440 89
imp 2948 5441
imp 5442 89
= 2964 4907
imp 5444 89
imp 2933 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 2929 5450
imp 5451 89
imp 2962 5452
imp 5453 89
imp 5454 3047
imp 5443 5455
imp 5432 5456
imp 2923 5457
all 5458
all 5459
all 5460
all 5461
all 5462
all 5463
all 5464
all 5465
= 757 2936
imp 5467 2684
imp 5467 89
imp 5469 191
imp 5470 89
imp 5468 5471
imp 5472 89
imp 3014 5473
imp 3002 5474
imp 2989 5475
imp 3968 5476
imp 3957 5477
imp 3946 5478
imp 2923 5479
imp 5466 5480
imp 5420 5481
imp 5369 5482
all 5483
all 5484
all 5485
all 5486
all 5487
all 5488
all 5489
all 5490
+ 4861 1
= 5492 5060
imp 5493 89
all 5494
imp 5495 89
+ 5065 4092
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 5057 5505
imp 5506 89
imp 5507 89
imp 466 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 169 5275
imp 5517 89
all 5518
imp 5519 89
imp 5520 1410
all 5521
all 5522
s 4907
* 5524 5
s 5525
= 1589 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 359
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 89
imp 5523 5540
imp 5541 89
imp 5542 89
imp 466 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 280 4698
imp 5552 89
imp 278 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 274 5558
imp 5559 89
imp 270 5560
imp 5561 89
imp 5562 2893
imp 5551 5563
all 5564
all 5565
all 5566
v n32
= 2935 5568
imp 5569 89
imp 2933 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 2929 5575
imp 5576 89
imp 2925 5577
imp 5578 89
= 2950 5275
imp 5580 89
imp 2933 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 2929 5586
imp 5587 89
imp 2948 5588
imp 5589 89
imp 5590 3048
imp 5579 5591
imp 2923 5592
all 5593
all 5594
all 5595
all 5596
all 5597
all 5598
all 5599
all 5600
= 757 3696
imp 5602 2684
imp 5602 89
imp 5604 191
imp 5605 89
imp 5603 5606
imp 5607 89
imp 3014 5608
imp 3002 5609
imp 2989 5610
imp 3092 5611
imp 4114 5612
imp 4103 5613
imp 2923 5614
imp 5601 5615
imp 5567 5616
imp 5516 5617
all 5618
all 5619
all 5620
all 5621
all 5622
all 5623
all 5624
all 5625
all 5626
= 2814 5231
imp 5628 89
all 5629
imp 5630 89
+ 5236 1648
= 17 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 89
imp 5228 5640
imp 5641 89
imp 5642 89
imp 466 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
= 169 5421
imp 5652 89
all 5653
imp 5654 89
imp 5655 1410
all 5656
all 5657
s 5104
* 5659 5
s 5660
= 1589 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 359
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
imp 5674 89
imp 5658 5675
imp 5676 89
imp 5677 89
imp 466 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
= 280 4907
imp 5687 89
imp 278 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 274 5693
imp 5694 89
imp 270 5695
imp 5696 89
imp 5697 2893
imp 5686 5698
all 5699
all 5700
all 5701
v n33
= 2935 5703
imp 5704 89
imp 2933 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 2929 5710
imp 5711 89
imp 2925 5712
imp 5713 89
imp 5714 3049
imp 2923 5715
all 5716
all 5717
all 5718
all 5719
all 5720
all 5721
all 5722
all 5723
= 757 3935
imp 5725 2684
imp 5725 89
imp 5727 191
imp 5728 89
imp 5726 5729
imp 5730 89
imp 3014 5731
imp 3002 5732
imp 2989 5733
imp 3092 5734
imp 3081 5735
imp 4285 5736
imp 2923 5737
imp 5724 5738
imp 5702 5739
imp 5651 5740
all 5741
all 5742
all 5743
all 5744
all 5745
all 5746
all 5747
all 5748
all 5749
all 5750
= 280 5104
imp 5752 89
imp 278 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 274 5758
imp 5759 89
imp 270 5760
imp 5761 89
imp 5762 2893
imp 2880 5763
all 5764
all 5765
all 5766
v n34
= 2935 5768
imp 5769 89
imp 2933 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 2929 5775
imp 5776 89
imp 2925 5777
imp 5778 89
imp 5779 3049
imp 2923 5780
all 5781
all 5782
all 5783
all 5784
all 5785
all 5786
all 5787
all 5788
imp 4503 3104
imp 2923 5790
imp 5789 5791
imp 5767 5792
imp 2843 5793
all 5794
all 5795
all 5796
all 5797
all 5798
all 5799
all 5800
all 5801
all 5802
all 5803
all 5804
spec 3121 1648 3125
spec 5805 1390 5806
spec 5751 1469 5807
spec 5627 1416 5808
spec 5491 935 5809
spec 5344 902 5810
spec 5196 757 5811
spec 5025 5 5812
spec 4828 112 5813
spec 4619 750 5814
spec 4413 1 5815
spec 4220 17 5816
spec 4049 359 5817
mp 3344 5818 3125
mp 3892 5819 3125
mp 3850 5820 3125
mp 3308 5821 3125
mp 3805 5822 3125
mp 3272 5823 3125
mp 3791 5824 3125
mp 1765 5825 3125
mp 3249 5826 3125
mp 3777 5827 3125
mp 3757 3125 3125
intro 5829
intro 5830
mp 3759 5828 5831
intro 5832
dne 5833
mp 3235 5834 3125
subst 3236 0 17 3754 5835
mp 3233 3125 5836
intro 5837
= 1416 1
= 1390 902
= 1648 935
imp 3453 1131
imp 3440 5842
imp 5841 5843
imp 3416 5844
imp 3380 5845
= 2815 1416
imp 3543 2464
imp 5847 5848
imp 3518 5849
imp 3483 5850
all 5851
= 1639 1469
imp 3622 2464
imp 5853 5854
imp 3609 5855
imp 3585 5856
all 5857
all 5858
= 2805 1390
imp 5860 2630
imp 3687 5861
imp 3663 5862
all 5863
all 5864
all 5865
= 2852 127
imp 5867 2630
imp 2628 5868
imp 3731 5869
all 5870
all 5871
all 5872
all 5873
spec 2638 1390 3125
spec 5874 902 5875
spec 5866 1469 5876
spec 5859 757 5877
spec 5852 112 5878
spec 5846 17 5879
mp 3344 5880 3125
mp 3308 5881 3125
refl 902
law 5883
subst 4384 902 1390 3125 5884
mp 5840 5882 5885
mp 3272 5886 3125
mp 3249 5887 3125
subst 311 17 51 5888 3753
subst 5839 51 17 5889 3125
mp 3756 3125 3125
intro 5891
intro 5892
mp 3759 5828 5893
intro 5894
dne 5895
mp 3234 5896 3125
subst 3236 935 17 5890 5897
mp 3233 3125 5898
intro 5899
mp 3235 5838 5900
intro 5901
dne 5902
mp 3233 3125 5903
intro 5904
gen 5905
mp 3230 3232 5906
intro 5907
dne 5908
mp 3228 3125 5909
intro 5910
gen 5911
mp 3211 3227 5912
intro 5913
dne 5914
intro 5915
imp 191 268
+ 1921 1
= 5918 1469
imp 5919 89
imp 336 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 223 5925
imp 5926 89
imp 5917 5927
imp 5928 89
= 1477 1419
imp 5930 89
all 5931
imp 5932 89
+ 1424 750
= 17 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 89
imp 1413 5942
imp 5943 89
imp 5944 89
imp 466 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
= 380 1419
imp 5954 89
all 5955
imp 5956 89
+ 1424 112
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
imp 1413 5966
imp 5967 89
imp 5968 89
imp 466 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 1766
imp 5953 5978
= 358 3283
imp 5980 89
all 5981
imp 5982 89
+ 3288 127
= 17 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5983 5989
imp 5990 89
imp 5991 89
imp 3279 5992
imp 5993 89
imp 5994 89
imp 466 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
= 380 3283
imp 6004 89
all 6005
imp 6006 89
+ 3288 112
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
imp 6015 89
imp 3279 6016
imp 6017 89
imp 6018 89
imp 466 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 104
imp 6003 6028
all 6029
imp 1162 1410
all 6031
all 6032
imp 6033 1233
imp 6034 89
imp 6035 89
imp 466 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6033 1197
imp 6045 89
imp 6046 89
imp 466 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 104
imp 6044 6056
all 6057
all 6058
spec 1249 450 3125
spec 6059 750 6060
spec 6030 17 6061
spec 5979 359 6062
mp 1827 6063 3125
mp 1803 6064 3125
subst 5929 17 359 6065 3125
mp 3196 5916 6066
intro 6067
intro 6068
intro 6069
intro 6070
intro 6071
intro 6072
gen 6073
gen 6074
gen 6075
gen 6076
gen 6077
gen 6078
gen 6079
mp 3160 3183 6080
subst 402 17 3123 3137 6081
intro 6082
spec 214 1 3125
spec 213 51 6084
mp 2128 6085 3125
imp 2531 89
imp 6087 223
imp 97 6088
spec 210 0 3125
spec 6089 1 6090
spec 97 1 3125
mp 97 6091 6092
refl 0
law 6094
subst 191 0 1 3125 6095
mp 191 3125 6096
intro 6097
mp 6087 6093 6098
mp 223 6086 6099
mp 1131 6083 6100
mp 3124 3125 6101
intro 6102
= 0 1209
subst 1748 1 0 3125 3128
* 0 112
= 1 6106
spec 49 17 3125
refl 3018
law 6109
subst 6107 3018 0 6108 6110
subst 6104 0 1 6105 6111
imp 1627 2474
imp 1616 6113
all 6114
all 6115
all 6116
all 6117
spec 2481 5 3125
imp 1328 191
= 396 1416
imp 6121 89
imp 394 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 610 6127
imp 6128 89
imp 6120 6129
imp 6130 89
imp 6131 89
all 6132
= 254 1469
imp 6134 89
imp 253 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 301 6140
imp 6141 89
imp 297 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
spec 309 902 3125
spec 6147 17 6148
imp 1446 191
= 7 750
imp 6151 89
all 6152
imp 6153 89
* 359 5
+ 6155 1
= 6156 935
imp 6157 89
imp 6154 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 2230 6163
imp 6164 89
imp 6150 6165
imp 6166 89
imp 6167 89
all 6168
= 254 1416
imp 6170 89
imp 253 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 301 6176
imp 6177 89
imp 297 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
spec 309 757 3125
spec 6183 112 6184
imp 1689 331
= 1754 112
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 1753 6191
imp 6192 89
imp 1695 6193
imp 6194 89
imp 6186 6195
imp 6196 89
imp 6197 89
all 6198
imp 269 311
= 337 127
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 336 6205
imp 6206 89
imp 301 6207
imp 6208 89
imp 6200 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
spec 352 5 3125
spec 6214 450 6215
= 127 902
imp 3093 6217
imp 3095 1446
imp 6219 89
imp 6218 6220
imp 1689 2794
= 1589 450
imp 6223 89
all 6224
imp 6225 89
+ 1700 359
= 6227 750
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
imp 1695 6234
imp 6235 89
imp 6222 6236
imp 6237 89
= 2935 1416
imp 6239 89
imp 2933 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 2929 6245
imp 6246 89
imp 2925 6247
imp 6248 89
imp 2924 268
* 757 112
+ 6251 1
= 6252 1469
imp 6253 89
imp 2933 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 2929 6259
imp 6260 89
imp 6250 6261
imp 6262 89
= 2964 1648
imp 6264 89
imp 2933 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 2929 6270
imp 6271 89
imp 2962 6272
imp 6273 89
imp 3250 1446
* 902 359
+ 6276 1
= 6277 2815
imp 6278 89
imp 3259 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 3255 6284
imp 6285 89
imp 6275 6286
imp 6287 89
imp 1689 2694
= 1754 757
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 1753 6294
imp 6295 89
imp 1695 6296
imp 6297 89
imp 6289 6298
imp 6299 89
imp 3234 4384
imp 3235 191
imp 6302 89
imp 6301 6303
imp 6304 89
imp 6300 6305
imp 2675 6306
imp 2658 6307
imp 3791 6308
imp 3272 6309
imp 6288 6310
imp 3308 6311
imp 3850 6312
imp 3892 6313
imp 3344 6314
imp 2640 1445
* 935 750
+ 6317 1
= 6318 1639
imp 6319 89
imp 3427 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 3423 6325
imp 6326 89
imp 6316 6327
imp 6328 89
= 112 359
imp 1689 6330
= 1701 750
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 1699 6336
imp 6337 89
imp 1695 6338
imp 6339 89
imp 6331 6340
imp 6341 89
imp 3002 4040
imp 6342 6343
imp 4008 6344
imp 3440 6345
imp 6329 6346
imp 3416 6347
imp 3980 6348
imp 3934 6349
imp 3380 6350
all 6351
imp 3521 2924
* 1416 757
+ 6354 1
= 6355 2805
imp 6356 89
imp 3530 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 3526 6362
imp 6363 89
imp 6353 6364
imp 6365 89
imp 4807 4211
imp 4179 6367
imp 4165 6368
imp 6366 6369
imp 3518 6370
imp 4137 6371
imp 4091 6372
imp 3483 6373
all 6374
all 6375
imp 4320 3250
* 1469 902
+ 6378 1
= 6379 2852
imp 6380 89
imp 4329 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 4325 6386
imp 6387 89
imp 6377 6388
imp 6389 89
imp 4320 1328
* 1469 127
+ 6392 1
= 6393 2815
imp 6394 89
imp 4329 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 4325 6400
imp 6401 89
imp 6391 6402
imp 6403 89
= 17 757
imp 1689 6405
= 2647 902
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 2646 6411
imp 6412 89
imp 1695 6413
imp 6414 89
imp 6406 6415
imp 6416 89
imp 3014 4401
imp 4383 6418
imp 6417 6419
imp 6404 6420
imp 4356 6421
imp 6390 6422
imp 2843 6423
imp 4319 6424
imp 4273 6425
imp 3585 6426
all 6427
all 6428
all 6429
imp 4538 2640
* 1390 935
+ 6432 1
= 6433 2965
imp 6434 89
imp 4547 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 4543 6440
imp 6441 89
imp 6431 6442
imp 6443 89
imp 4538 1446
* 1390 359
+ 6446 1
= 6447 2805
imp 6448 89
imp 4547 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 4543 6454
imp 6455 89
imp 6445 6456
imp 6457 89
= 17 902
imp 1689 6459
= 2647 935
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 2646 6465
imp 6466 89
imp 1695 6467
imp 6468 89
imp 6460 6469
imp 6470 89
imp 3002 4607
imp 6471 6472
imp 4588 6473
imp 6458 6474
imp 6444 6475
imp 3344 6476
imp 4537 6477
imp 4491 6478
imp 4438 6479
all 6480
all 6481
all 6482
all 6483
imp 4744 1445
* 1648 750
+ 6486 1
= 6487 2844
imp 6488 89
imp 4753 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 4749 6494
imp 6495 89
imp 6485 6496
imp 6497 89
imp 2989 4816
imp 4794 6499
imp 4780 6500
imp 6498 6501
imp 3380 6502
imp 4743 6503
imp 4697 6504
imp 4644 6505
all 6506
all 6507
all 6508
all 6509
all 6510
= 2899 2855
imp 6512 89
all 6513
imp 6514 89
+ 2860 935
= 17 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 6523 89
imp 2851 6524
imp 6525 89
imp 6526 89
imp 466 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
= 2935 3549
imp 6536 89
imp 2933 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 2929 6542
imp 6543 89
imp 2925 6544
imp 6545 89
= 2950 2965
imp 6547 89
imp 2933 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 2929 6553
imp 6554 89
imp 2948 6555
imp 6556 89
= 2964 2852
imp 6558 89
imp 2933 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 2929 6564
imp 6565 89
imp 2962 6566
imp 6567 89
imp 6568 5013
imp 6557 6569
imp 6546 6570
imp 6535 6571
imp 4952 6572
imp 4906 6573
imp 4853 6574
all 6575
all 6576
all 6577
all 6578
all 6579
all 6580
= 757 2844
imp 6582 4485
imp 6582 89
imp 6584 191
imp 6585 89
imp 6583 6586
imp 6587 89
imp 3014 6588
imp 3002 6589
imp 2989 6590
imp 2976 6591
imp 2961 6592
imp 2947 6593
imp 2923 6594
imp 5149 6595
imp 5103 6596
imp 5050 6597
all 6598
all 6599
all 6600
all 6601
all 6602
all 6603
all 6604
imp 5267 2893
imp 5256 6606
all 6607
all 6608
all 6609
imp 5321 2684
imp 6611 5325
imp 6612 89
imp 3014 6613
imp 3002 6614
imp 2989 6615
imp 3838 6616
imp 3827 6617
imp 3816 6618
imp 2923 6619
imp 5320 6620
imp 6610 6621
imp 5221 6622
all 6623
all 6624
all 6625
all 6626
all 6627
all 6628
all 6629
all 6630
imp 5443 3048
imp 5432 6632
imp 2923 6633
all 6634
all 6635
all 6636
all 6637
all 6638
all 6639
all 6640
all 6641
imp 3092 5476
imp 3957 6643
imp 3946 6644
imp 2923 6645
imp 6642 6646
imp 5420 6647
imp 5369 6648
all 6649
all 6650
all 6651
all 6652
all 6653
all 6654
all 6655
all 6656
all 6657
= 2814 5060
imp 6659 89
all 6660
imp 6661 89
+ 5065 1648
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6670 89
imp 5057 6671
imp 6672 89
imp 6673 89
imp 466 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 5579 3049
imp 2923 6683
all 6684
all 6685
all 6686
all 6687
all 6688
all 6689
all 6690
all 6691
imp 3081 5612
imp 4103 6693
imp 2923 6694
imp 6692 6695
imp 5567 6696
imp 6682 6697
all 6698
all 6699
all 6700
all 6701
all 6702
all 6703
all 6704
all 6705
all 6706
all 6707
imp 2880 5698
all 6709
all 6710
all 6711
imp 4285 3104
imp 2923 6713
imp 5724 6714
imp 6712 6715
imp 2843 6716
all 6717
all 6718
all 6719
all 6720
all 6721
all 6722
all 6723
all 6724
all 6725
all 6726
all 6727
spec 3121 1390 3125
spec 6728 1469 6729
spec 6708 1416 6730
spec 6658 935 6731
spec 6631 902 6732
spec 6605 757 6733
spec 6581 750 6734
spec 6511 112 6735
spec 6484 17 6736
spec 6430 359 6737
spec 6376 5 6738
spec 6352 1 6739
spec 6315 127 6740
mp 2843 6741 3125
mp 2898 6742 3125
mp 3059 6743 3125
mp 2923 6744 3125
mp 6274 6745 3125
mp 6263 6746 3125
mp 6249 6747 3125
mp 2675 6748 3125
mp 6197 6749 3125
mp 6238 6750 3125
mp 6219 3125 3125
intro 6752
intro 6753
mp 6221 6751 6754
intro 6755
dne 6756
mp 3095 6757 3125
mp 1446 3125 6758
intro 6759
= 359 1
mp 6218 3125 3125
intro 6762
intro 6763
mp 6221 6751 6764
intro 6765
dne 6766
mp 3093 6767 3125
subst 6761 902 0 3125 6768
mp 1446 3125 6769
intro 6770
mp 3095 6760 6771
intro 6772
dne 6773
mp 1446 3125 6774
intro 6775
gen 6776
mp 6199 6216 6777
intro 6778
dne 6779
mp 1328 3125 6780
intro 6781
gen 6782
mp 6199 6216 6783
intro 6784
dne 6785
mp 268 3125 6786
intro 6787
gen 6788
mp 6169 6185 6789
intro 6790
dne 6791
mp 269 3125 6792
intro 6793
gen 6794
mp 6133 6149 6795
intro 6796
dne 6797
intro 6798
intro 6799
intro 6800
gen 6801
gen 6802
gen 6803
gen 6804
mp 6118 6119 6805
subst 402 0 3123 6112 6806
mp 3124 3125 6807
intro 6808
mp 192 6103 6809
intro 6810
dne 6811
intro 6812
intro 6813
intro 6814
intro 6815
gen 6816
gen 6817
gen 6818
gen 6819
gen 6820
intro 6821
= 2899 2818
imp 6823 89
all 6824
imp 6825 89
+ 2823 935
= 17 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
imp 6834 89
imp 2812 6835
imp 6836 89
imp 6837 89
imp 466 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
= 3280 3319
imp 6847 89
all 6848
imp 6849 89
+ 3324 1416
= 17 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 89
imp 3315 6859
imp 6860 89
imp 6861 89
imp 466 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
= 3780 2815
imp 6871 89
imp 3259 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 3255 6877
imp 6878 89
imp 3778 6879
imp 6880 89
imp 6300 4384
imp 6881 6882
imp 6870 6883
= 3388 3355
imp 6885 89
all 6886
imp 6887 89
+ 3360 1469
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 89
imp 3351 6897
imp 6898 89
imp 6899 89
imp 466 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 2640 269
* 935 17
+ 6910 1
= 6911 1639
imp 6912 89
imp 3427 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 3423 6918
imp 6919 89
imp 6909 6920
imp 6921 89
imp 1765 4034
imp 6922 6923
imp 6908 6924
all 6925
spec 2897 750 3125
spec 6926 359 6927
spec 6884 17 6928
imp 749 1410
all 6930
all 6931
* 231 5
s 6933
= 3280 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 1416
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
imp 6947 89
imp 6932 6948
imp 6949 89
imp 6950 89
imp 466 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
subst 6959 757 1469 3125 3125
mp 6846 6929 6960
mp 3070 6961 3125
mp 2989 6962 3125
imp 1328 1069
imp 2541 191
imp 1328 6965
= 112 51
imp 6967 1069
imp 2541 1131
imp 6967 6969
imp 6970 89
imp 6968 6971
imp 6972 89
imp 6973 89
imp 6966 6974
imp 6975 89
imp 6976 89
imp 6964 6977
imp 6978 89
imp 6979 311
imp 2541 6980
imp 2008 6981
imp 1446 297
imp 1446 2539
= 127 51
imp 6985 297
imp 6985 2543
imp 6987 89
imp 6986 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
imp 6993 89
imp 6983 6994
imp 6995 89
imp 6996 3441
imp 2537 6997
imp 2248 6998
all 6999
spec 2558 17 3125
spec 7000 5 7001
spec 6982 1 7002
= 358 6
imp 7004 89
all 7005
imp 7006 89
imp 7007 848
spec 217 17 3125
spec 7008 51 7009
mp 2986 3125 3125
intro 7011
intro 7012
mp 2988 3125 7013
intro 7014
dne 7015
spec 229 51 3125
mp 1695 7016 7017
mp 2646 3125 3125
intro 7019
intro 7020
mp 2984 7018 7021
intro 7022
dne 7023
mp 2646 7010 7024
mp 1953 7003 7025
= 1469 757
imp 3250 1445
* 902 750
+ 7029 1
= 7030 1390
imp 7031 89
imp 3259 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 3255 7037
imp 7038 89
imp 7028 7039
imp 7040 89
imp 1689 2699
= 1754 750
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 1753 7047
imp 7048 89
imp 1695 7049
imp 7050 89
imp 7042 7051
imp 7052 89
imp 7053 1131
imp 7041 7054
imp 5840 7055
imp 3308 7056
imp 3344 7057
= 6911 1648
imp 7059 89
imp 3427 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 3423 7065
imp 7066 89
imp 6909 7067
imp 7068 89
imp 7069 2464
imp 5841 7070
imp 3416 7071
imp 3380 7072
all 7073
= 1589 3493
imp 7075 89
all 7076
imp 7077 89
+ 3498 359
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 3490 7087
imp 7088 89
imp 7089 89
imp 466 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
= 280 2815
imp 7099 89
imp 278 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 274 7105
imp 7106 89
imp 270 7107
imp 7108 89
imp 7109 2464
imp 5847 7110
imp 7098 7111
imp 3483 7112
all 7113
all 7114
= 1477 3560
imp 7116 89
all 7117
imp 7118 89
+ 3565 750
= 17 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 7127 89
imp 3556 7128
imp 7129 89
imp 7130 89
imp 466 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 5853 2630
imp 3609 7140
imp 7139 7141
all 7142
all 7143
all 7144
= 2805 127
imp 7146 2630
imp 2628 7147
imp 3663 7148
all 7149
all 7150
all 7151
all 7152
spec 2638 1469 3125
spec 7153 757 7154
spec 7145 1416 7155
spec 7115 750 7156
spec 7074 127 7157
spec 7058 5 7158
mp 2843 7159 3125
mp 2923 7160 3125
refl 757
law 7162
subst 2684 757 1469 3125 7163
mp 7027 7161 7164
mp 3081 7165 3125
mp 3002 7166 3125
mp 2537 7026 7167
= 112 750
imp 1689 7169
= 1701 757
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 1699 7175
imp 7176 89
imp 1695 7177
imp 7178 89
imp 7170 7179
imp 7180 89
imp 2924 3019
imp 1445 6107
imp 2924 89
imp 3021 6964
imp 7184 7185
imp 3021 6966
imp 7184 7187
imp 3021 6968
imp 7184 7189
imp 3021 6970
imp 7184 7191
imp 7192 89
imp 7190 7193
imp 7194 89
imp 7195 89
imp 7188 7196
imp 7197 89
imp 7198 89
imp 7186 7199
imp 7200 89
imp 7201 89
imp 7183 7202
imp 7203 89
imp 7204 89
imp 7182 7205
imp 7206 89
imp 7207 6979
imp 2989 7208
imp 7181 7209
imp 1900 7210
= 127 757
imp 1689 7212
= 6227 902
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 6226 7218
imp 7219 89
imp 1695 7220
imp 7221 89
imp 7213 7222
imp 7223 89
imp 3250 3016
* 0 127
= 1 7226
imp 2924 7227
imp 3250 89
imp 7184 6983
imp 7229 7230
imp 7184 6984
imp 7229 7232
imp 7184 6986
imp 7229 7234
imp 7184 6987
imp 7229 7236
imp 7237 89
imp 7235 7238
imp 7239 89
imp 7240 89
imp 7233 7241
imp 7242 89
imp 7243 89
imp 7231 7244
imp 7245 89
imp 7246 89
imp 7228 7247
imp 7248 89
imp 7249 89
imp 7225 7250
imp 7251 89
imp 7252 6996
imp 4383 7253
imp 7224 7254
imp 1900 7255
all 7256
imp 2640 3016
imp 3250 3019
imp 2640 89
imp 7229 2538
imp 7260 7261
imp 7229 2540
imp 7260 7263
imp 7229 2542
imp 7260 7265
imp 7229 2544
imp 7260 7267
imp 7268 89
imp 7266 7269
imp 7270 89
imp 7271 89
imp 7264 7272
imp 7273 89
imp 7274 89
imp 7262 7275
imp 7276 89
imp 7277 89
imp 7259 7278
imp 7279 89
imp 7280 89
imp 7258 7281
imp 7282 89
imp 7283 2553
imp 4601 7284
imp 6471 7285
imp 1900 7286
all 7287
all 7288
= 17 935
imp 1689 7290
= 2647 1416
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 2646 7296
imp 7297 89
imp 1695 7298
imp 7299 89
imp 7291 7300
imp 7301 89
imp 3521 3016
imp 1328 3019
imp 3521 89
imp 2683 2538
imp 7305 7306
imp 2683 2540
imp 7305 7308
imp 2683 2542
imp 7305 7310
imp 2683 2544
imp 7305 7312
imp 7313 89
imp 7311 7314
imp 7315 89
imp 7316 89
imp 7309 7317
imp 7318 89
imp 7319 89
imp 7307 7320
imp 7321 89
imp 7322 89
imp 7304 7323
imp 7324 89
imp 7325 89
imp 7303 7326
imp 7327 89
imp 7328 2553
imp 2675 7329
imp 7302 7330
imp 1900 7331
all 7332
all 7333
all 7334
imp 1446 3016
imp 2682 7306
imp 2682 7308
imp 2682 7310
imp 2682 7312
imp 7340 89
imp 7339 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
imp 7346 89
imp 7337 7347
imp 7348 89
imp 7349 89
imp 7304 7350
imp 7351 89
imp 7352 89
imp 7336 7353
imp 7354 89
imp 7355 2553
imp 2675 7356
imp 2658 7357
imp 1900 7358
all 7359
all 7360
all 7361
all 7362
imp 7339 2704
imp 7364 89
imp 7365 89
imp 7338 7366
imp 7367 89
imp 7368 89
imp 7337 7369
imp 7370 89
imp 7371 89
imp 7304 7372
imp 7373 89
imp 7374 89
imp 7336 7375
imp 7376 89
imp 2542 2719
imp 7378 89
imp 7379 89
imp 2540 7380
imp 7381 89
imp 7382 89
imp 2538 7383
imp 7384 89
imp 7377 7385
imp 2675 7386
imp 2658 7387
imp 1900 7388
all 7389
all 7390
all 7391
all 7392
all 7393
imp 7338 2707
imp 7395 89
imp 7396 89
imp 7337 7397
imp 7398 89
imp 7399 89
imp 2681 7400
imp 7401 89
imp 7402 89
imp 7336 7403
imp 7404 89
imp 2540 2722
imp 7406 89
imp 7407 89
imp 2538 7408
imp 7409 89
imp 7405 7410
imp 2675 7411
imp 2658 7412
imp 1900 7413
all 7414
all 7415
all 7416
all 7417
all 7418
all 7419
imp 7337 2710
imp 7421 89
imp 7422 89
imp 2681 7423
imp 7424 89
imp 7425 89
imp 2678 7426
imp 7427 89
imp 2538 2725
imp 7429 89
imp 7428 7430
imp 2675 7431
imp 2658 7432
imp 1900 7433
all 7434
all 7435
all 7436
all 7437
all 7438
all 7439
all 7440
spec 2739 0 3125
spec 7441 0 7442
spec 7420 0 7443
spec 7394 51 7444
spec 7363 359 7445
spec 7335 127 7446
spec 7289 17 7447
spec 7257 5 7448
spec 7211 1 7449
mp 1900 7450 6095
mp 2989 7451 3125
mp 3002 7452 3125
= 6277 1469
imp 7454 89
imp 3259 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 3255 7460
imp 7461 89
imp 6275 7462
imp 7463 89
imp 3453 7207
imp 2989 7465
imp 7181 7466
imp 7464 7467
imp 7041 7468
imp 6881 7469
imp 3308 7470
= 3997 1639
imp 7472 89
imp 3427 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 3423 7478
imp 7479 89
imp 3995 7480
imp 7481 89
imp 2640 2924
* 935 757
+ 7484 1
= 7485 1648
imp 7486 89
imp 3427 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 3423 7492
imp 7493 89
imp 7483 7494
imp 7495 89
= 6318 1390
imp 7497 89
imp 3427 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 3423 7503
imp 7504 89
imp 6316 7505
imp 7506 89
imp 7053 7252
imp 4383 7508
imp 7224 7509
imp 7507 7510
imp 7496 7511
imp 7482 7512
imp 3416 7513
all 7514
= 4168 2805
imp 7516 89
imp 3530 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 3526 7522
imp 7523 89
imp 4166 7524
imp 7525 89
imp 3521 3250
* 1416 902
+ 7528 1
= 7529 2815
imp 7530 89
imp 3530 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 3526 7536
imp 7537 89
imp 7527 7538
imp 7539 89
= 6355 1648
imp 7541 89
imp 3530 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 3526 7547
imp 7548 89
imp 6353 7549
imp 7550 89
imp 6300 7283
imp 4601 7552
imp 6471 7553
imp 7551 7554
imp 7540 7555
imp 7526 7556
imp 3518 7557
all 7558
all 7559
= 4359 2852
imp 7561 89
imp 4329 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 4325 7567
imp 7568 89
imp 4357 7569
imp 7570 89
imp 4320 2640
* 1469 935
+ 7573 1
= 7574 1639
imp 7575 89
imp 4329 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 4325 7581
imp 7582 89
imp 7572 7583
imp 7584 89
= 5 902
imp 1689 7586
= 2664 935
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 2663 7592
imp 7593 89
imp 1695 7594
imp 7595 89
imp 7587 7596
imp 7597 89
imp 2640 3019
imp 7260 2538
imp 7305 7600
imp 7260 2540
imp 7305 7602
imp 7260 2542
imp 7305 7604
imp 7260 2544
imp 7305 7606
imp 7607 89
imp 7605 7608
imp 7609 89
imp 7610 89
imp 7603 7611
imp 7612 89
imp 7613 89
imp 7601 7614
imp 7615 89
imp 7616 89
imp 7599 7617
imp 7618 89
imp 7619 89
imp 7303 7620
imp 7621 89
imp 3014 7622
imp 7598 7623
imp 7302 7624
imp 6404 7625
imp 7585 7626
imp 7571 7627
imp 2843 7628
all 7629
all 7630
all 7631
imp 4538 4320
* 1390 1469
+ 7634 1
= 7635 2965
imp 7636 89
imp 4547 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 4543 7642
imp 7643 89
imp 7633 7644
imp 7645 89
= 17 1416
imp 1689 7647
= 2647 1469
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 2646 7653
imp 7654 89
imp 1695 7655
imp 7656 89
imp 7648 7657
imp 7658 89
imp 4320 3016
imp 4320 89
imp 7661 3022
imp 7661 3024
imp 7661 3026
imp 7661 3028
imp 7665 89
imp 7664 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 7671 89
imp 7662 7672
imp 7673 89
imp 7674 89
imp 3020 7675
imp 7676 89
imp 7677 89
imp 7660 7678
imp 7679 89
imp 3014 7680
imp 3002 7681
imp 7659 7682
imp 4588 7683
imp 6458 7684
imp 7646 7685
imp 3344 7686
all 7687
all 7688
all 7689
all 7690
imp 4794 3047
imp 4780 7692
imp 6498 7693
imp 3380 7694
all 7695
all 7696
all 7697
all 7698
all 7699
imp 6568 3047
imp 6557 7701
imp 6546 7702
imp 6535 7703
all 7704
all 7705
all 7706
all 7707
all 7708
all 7709
spec 3058 757 3125
spec 7710 750 7711
spec 7700 359 7712
spec 7691 127 7713
spec 7632 112 7714
spec 7560 17 7715
spec 7515 5 7716
spec 7471 1 7717
mp 2923 7718 3125
mp 3070 7719 3125
mp 3081 7720 3125
mp 3092 7721 3125
mp 2989 7722 3125
mp 3002 7723 3125
mp 3014 7724 3125
mp 3044 7453 7725
mp 2553 7168 7726
subst 104 17 902 6963 7727
intro 7728
mp 3094 3125 7729
imp 6979 191
imp 268 7731
imp 2008 7732
imp 6996 191
imp 269 7734
imp 2248 7735
all 7736
spec 2745 17 3125
spec 7737 5 7738
spec 7733 1 7739
mp 1953 7740 7025
imp 7053 191
imp 7041 7742
imp 3235 7743
imp 3308 7744
imp 3344 7745
imp 7069 2474
imp 3418 7747
imp 3416 7748
imp 3380 7749
all 7750
imp 7109 2474
imp 3520 7752
imp 7098 7753
imp 3483 7754
all 7755
all 7756
imp 3611 2771
imp 3609 7758
imp 7139 7759
all 7760
all 7761
all 7762
= 127 2805
imp 7764 89
imp 7765 2771
imp 2628 7766
imp 3663 7767
all 7768
all 7769
all 7770
all 7771
spec 2803 1469 3125
spec 7772 757 7773
spec 7763 1416 7774
spec 7757 750 7775
spec 7751 127 7776
spec 7746 5 7777
mp 2843 7778 3125
mp 2923 7779 3125
mp 3095 7780 3125
mp 3081 7781 3125
mp 3002 7782 3125
mp 269 7741 7783
mp 2553 7784 7726
intro 7785
mp 3096 7730 7786
intro 7787
intro 7788
intro 7789
intro 7790
intro 7791
intro 7792
intro 7793
intro 7794
intro 7795
intro 7796
intro 7797
gen 7798
gen 7799
gen 7800
gen 7801
gen 7802
gen 7803
gen 7804
gen 7805
gen 7806
gen 7807
gen 7808
gen 7809
gen 7810
mp 3122 6822 7811
intro 7812
imp 2784 89
+ 2601 1
= 7815 1480
imp 7816 89
all 7817
imp 7818 89
+ 1485 757
= 17 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 89
imp 1476 7828
imp 7829 89
imp 7830 89
imp 466 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
= 7815 750
imp 7840 89
all 7841
imp 7842 89
imp 6197 191
imp 1518 7844
imp 7843 7845
imp 2593 7846
imp 7839 7847
= 1415 757
imp 7849 89
all 7850
imp 7851 89
imp 1446 269
* 359 17
+ 7854 1
= 7855 750
imp 7856 89
imp 6154 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 2230 7862
imp 7863 89
imp 7853 7864
imp 7865 89
imp 7866 2474
imp 7852 7867
imp 7839 7868
imp 1444 7869
all 7870
= 2899 3283
imp 7872 89
all 7873
imp 7874 89
+ 3288 935
= 17 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7875 7881
imp 7882 89
imp 7883 89
imp 3279 7884
imp 7885 89
imp 7886 89
imp 466 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
= 1589 1419
imp 7896 89
all 7897
imp 7898 89
+ 1424 359
= 17 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7899 7905
imp 7906 89
imp 7907 89
imp 1413 7908
imp 7909 89
imp 7910 89
imp 466 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
= 2899 902
imp 7920 89
all 7921
imp 7922 89
= 280 757
imp 7924 89
imp 278 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 274 7930
imp 7931 89
imp 270 7932
imp 7933 89
imp 7934 2474
imp 7923 7935
imp 7919 7936
imp 7895 7937
all 7938
all 7939
= 1477 3391
imp 7941 89
all 7942
imp 7943 89
+ 3396 750
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 7952 89
imp 3387 7953
imp 7954 89
imp 7955 89
imp 466 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
= 1589 3283
imp 7965 89
all 7966
imp 7967 89
+ 3288 359
= 17 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 7976 89
imp 3279 7977
imp 7978 89
imp 7979 89
imp 466 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
= 3280 935
imp 7989 89
all 7990
imp 7991 89
imp 7992 2771
imp 7988 7993
imp 7964 7994
all 7995
all 7996
all 7997
= 1477 3493
imp 7999 89
all 8000
imp 8001 89
+ 3498 750
= 17 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8002 8008
imp 8009 89
imp 8010 89
imp 3490 8011
imp 8012 89
imp 8013 89
imp 466 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
= 3388 359
imp 8023 89
all 8024
imp 8025 89
imp 8026 2771
imp 2628 8027
imp 8022 8028
all 8029
all 8030
all 8031
all 8032
spec 2779 359 3125
spec 8033 127 8034
spec 7998 112 8035
spec 7940 17 8036
spec 7871 5 8037
spec 7848 1 8038
mp 2593 8039 3125
mp 2628 8040 3125
imp 2629 89
+ 750 1
= 8043 359
imp 8044 89
all 8045
imp 8046 89
+ 757 1
= 8048 5
imp 8049 89
all 8050
imp 8051 89
imp 3236 89
= 7815 5
imp 8054 89
all 8055
imp 8056 89
imp 8053 8057
imp 8052 8058
spec 210 359 3125
spec 8059 127 8060
= 1477 5
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
= 8 750
imp 8067 89
all 8068
imp 8069 89
imp 8066 8070
spec 1999 127 3125
spec 8071 359 8072
mp 7814 8073 3125
mp 8047 8061 8074
refl 359
law 8076
subst 2694 359 127 3125 8077
mp 2794 3125 8078
intro 8079
mp 8042 8075 8080
mp 2770 8041 8081
mp 291 8082 3125
mp 1765 8083 3125
mp 191 3125 8084
intro 8085
= 1477 757
imp 8087 89
all 8088
imp 8089 89
imp 8090 7845
imp 2593 8091
imp 7839 8092
= 7815 902
imp 8094 89
all 8095
imp 8096 89
imp 8097 7867
imp 7839 8098
imp 1444 8099
all 8100
= 1415 935
imp 8102 89
all 8103
imp 8104 89
imp 8105 7935
imp 7919 8106
imp 7895 8107
all 8108
all 8109
= 2899 1416
imp 8111 89
all 8112
imp 8113 89
imp 8114 2771
imp 7988 8115
imp 7964 8116
all 8117
all 8118
all 8119
= 1589 1469
imp 8121 89
all 8122
imp 8123 89
imp 8124 2771
imp 2628 8125
imp 8022 8126
all 8127
all 8128
all 8129
all 8130
spec 2792 359 3125
spec 8131 127 8132
spec 8120 112 8133
spec 8110 17 8134
spec 8101 5 8135
spec 8093 1 8136
mp 2593 8137 3125
mp 2628 8138 3125
mp 2784 8139 3125
mp 291 8140 3125
mp 1765 8141 3125
mp 191 3125 8142
intro 8143
mp 7814 8086 8144
intro 8145
dne 8146
intro 8147
intro 8148
intro 8149
intro 8150
intro 8151
gen 8152
gen 8153
gen 8154
gen 8155
gen 8156
gen 8157
mp 2804 7813 8158
intro 8159
imp 2431 89
all 8161
imp 8162 89
spec 1047 450 3125
spec 8163 1 8164
= 0 112
imp 1689 8166
+ 1700 0
= 8168 127
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 1695 8173
imp 8174 89
imp 1695 8175
imp 8176 89
imp 8167 8177
imp 8178 89
imp 3453 1766
imp 1712 8180
imp 7053 104
imp 4192 8182
all 8183
imp 268 4371
= 1051 757
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 952 8190
imp 8191 89
imp 274 8192
imp 8193 89
imp 8185 8194
imp 8195 89
imp 268 2694
= 314 757
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 253 8202
imp 8203 89
imp 274 8204
imp 8205 89
imp 8197 8206
imp 8207 89
imp 8208 104
imp 8196 8209
all 8210
all 8211
spec 1067 112 3125
spec 8212 450 8213
spec 8184 17 8214
spec 8181 0 8215
mp 3249 8216 3125
imp 1689 2531
= 8168 5
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 1695 8223
imp 8224 89
imp 1695 8225
imp 8226 89
imp 8218 8227
imp 8228 89
= 1868 1
* 1 450
= 8231 0
imp 1446 8232
* 359 1395
+ 8234 1
= 8235 750
imp 8236 89
imp 6154 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 2230 8242
imp 8243 89
imp 8233 8244
imp 8245 89
imp 1446 1328
+ 1358 1
= 8248 750
imp 8249 89
imp 6154 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 2230 8255
imp 8256 89
imp 8247 8257
imp 8258 89
= 1457 757
imp 8260 89
imp 1455 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 1451 8266
imp 8267 89
imp 1447 8268
imp 8269 89
imp 1445 191
* 750 5
+ 8272 1
= 8273 757
imp 8274 89
imp 1455 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 1451 8280
imp 8281 89
imp 8271 8282
imp 8283 89
= 127 1
imp 8284 8285
imp 8270 8286
imp 2924 269
* 757 17
+ 8289 1
= 8290 902
imp 8291 89
imp 2933 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 2929 8297
imp 8298 89
imp 8288 8299
imp 8300 89
= 3198 902
imp 8302 89
imp 2933 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 2929 8308
imp 8309 89
imp 3197 8310
imp 8311 89
imp 8312 104
imp 8301 8313
all 8314
= 280 935
imp 8316 89
imp 278 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 274 8322
imp 8323 89
imp 270 8324
imp 8325 89
= 1070 935
imp 8327 89
imp 278 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 274 8333
imp 8334 89
imp 1069 8335
imp 8336 89
imp 8337 104
imp 8326 8338
all 8339
all 8340
spec 1086 359 3125
spec 8341 127 8342
spec 8315 112 8343
spec 8287 8231 8344
mp 8259 8345 3125
* 127 8231
+ 8347 0
= 8348 359
imp 8349 89
imp 2230 8350
imp 8351 89
= 1395 0
imp 1445 8353
* 17 450
* 750 8355
+ 8356 1
= 8357 757
imp 8358 89
imp 1455 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 1451 8364
imp 8365 89
imp 8354 8366
imp 8367 89
imp 8239 8368
imp 8277 8301
all 8370
= 254 902
imp 8372 89
imp 253 8373
imp 8374 89
imp 8375 8326
all 8376
all 8377
spec 295 359 3125
spec 8378 127 8379
spec 8371 8231 8380
spec 8369 0 8381
imp 5977 223
imp 2431 223
all 8384
spec 1388 450 3125
mp 1695 8386 7017
spec 8385 750 8387
spec 8383 127 8388
mp 7839 8389 3125
mp 2230 3125 8390
+ 8234 0
= 8392 1
* 112 450
* 757 8394
s 8395
+ 8396 1
= 8397 1419
imp 8398 89
all 8399
imp 8400 89
+ 1424 8395
= 17 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8409 89
imp 1413 8410
imp 8411 89
imp 8412 89
imp 466 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
* 127 450
* 902 8422
s 8423
+ 8424 1
= 8425 3283
imp 8426 89
all 8427
imp 8428 89
+ 3288 8423
= 17 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8429 8435
imp 8436 89
imp 8437 89
imp 3279 8438
imp 8439 89
imp 8440 89
imp 466 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
= 8234 1
imp 6027 8450
imp 8449 8451
= 358 3391
imp 8453 89
all 8454
imp 8455 89
+ 3396 127
= 17 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8456 8462
imp 8463 89
imp 8464 89
imp 3387 8465
imp 8466 89
imp 8467 89
imp 466 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
= 380 3391
imp 8477 89
all 8478
imp 8479 89
+ 3396 112
= 17 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8480 8486
imp 8487 89
imp 8488 89
imp 3387 8489
imp 8490 89
imp 8491 89
imp 466 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 104
imp 8476 8501
all 8502
spec 6059 757 6060
spec 8503 8347 8504
spec 8452 359 8505
= 8425 6934
imp 8507 89
all 8508
imp 8509 89
+ 6939 8423
= 17 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8510 8516
imp 8517 89
imp 8518 89
imp 6932 8519
imp 8520 89
imp 8521 89
imp 466 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
+ 750 6
+ 757 168
= 8532 1
+ 1001 5
+ 5 750
+ 51 8535
+ 2601 17
= 1 8537
= 8537 1
+ 51 750
+ 8540 5
+ 51 757
+ 8542 17
= 8543 1
+ 750 5
+ 51 8545
+ 757 17
+ 51 8547
= 8548 219
+ 1 757
= 8048 8550
spec 15 750 3125
spec 8551 5 8552
refl 8546
law 8554
subst 8549 8545 8535 8553 8555
+ 8542 1
+ 51 8048
= 8557 8558
+ 51 5
+ 8560 1
+ 51 8
= 8561 8562
all 8563
spec 23 51 3125
spec 8564 750 8565
spec 8559 5 8566
subst 8544 8546 8536 8556 8567
= 8537 42
= 2601 1
+ 750 51
spec 8551 51 8552
+ 757 51
= 1 8573
= 8573 1
+ 750 0
s 8576
+ 757 0
s 8578
= 8579 193
add0 750
law 8581
refl 8577
law 8583
subst 8580 8576 750 8582 8584
addS 750 0
law 8586
subst 8575 8577 1001 8585 8587
refl 8571
law 8589
subst 8574 8571 1001 8588 8590
subst 8570 8571 8540 8572 8591
refl 8534
law 8593
subst 8569 1001 8540 8592 8594
subst 8539 8541 8536 8568 8595
subst 8538 8534 8536 8596 8594
+ 750 8560
+ 51 17
+ 757 8599
= 8600 1
+ 757 219
= 8602 8558
+ 902 8
+ 902 1
+ 5 8605
= 8604 8606
all 8607
spec 34 750 3125
spec 8608 51 8609
spec 8603 5 8610
subst 8601 8546 8536 8556 8611
= 8532 8048
= 168 1
+ 5 51
= 25 42
spec 15 5 3125
spec 8616 51 8617
+ 17 51
= 1 8619
= 8619 1
+ 5 0
s 8622
+ 17 0
s 8624
= 8625 193
add0 5
law 8627
refl 8623
law 8629
subst 8626 8622 5 8628 8630
addS 5 0
law 8632
subst 8621 8623 6 8631 8633
refl 8615
law 8635
subst 8620 8615 6 8634 8636
subst 8614 8615 8560 8618 8637
refl 8531
law 8639
subst 8613 6 8560 8638 8640
subst 8533 8598 8536 8612 8641
subst 8533 8536 8534 8597 8642
subst 8533 8534 757 3125 8643
imp 1005 1410
all 8645
all 8646
s 8394
+ 8648 1
= 8649 1014
imp 8650 89
all 8651
imp 8652 89
+ 1019 8394
= 17 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
imp 8661 89
imp 8647 8662
imp 8663 89
imp 8664 89
imp 466 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
= 169 2601
imp 8674 89
all 8675
imp 8676 89
imp 8677 1410
all 8678
all 8679
s 360
* 8681 5
s 8682
= 380 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 112
= 17 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
imp 8696 89
imp 8680 8697
imp 8698 89
imp 8699 89
imp 466 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
+ 1390 2601
= 169 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 1410
all 8714
all 8715
* 902 112
s 8717
+ 8718 1
+ 1416 360
s 8720
* 8721 5
s 8722
= 8719 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 8717
= 17 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
imp 8736 89
imp 8716 8737
imp 8738 89
imp 8739 89
imp 466 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8708 8748
+ 1648 750
= 169 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 1410
all 8755
all 8756
s 3982
+ 8758 1
+ 1469 127
s 8760
* 8761 5
s 8762
= 8759 8763
imp 8764 89
all 8765
imp 8766 89
* 1 8763
+ 8768 3982
= 17 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8767 8774
imp 8775 89
imp 8776 89
imp 8757 8777
imp 8778 89
imp 8779 89
imp 466 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 2431 8788
all 8789
+ 2815 750
= 169 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 1410
all 8796
all 8797
+ 1390 127
s 8799
* 8800 5
s 8801
= 1291 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 1289
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
imp 8815 89
imp 8798 8816
imp 8817 89
imp 8818 89
imp 466 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 2431 8827
all 8828
all 8829
imp 5977 8830
imp 1285 1410
all 8832
all 8833
imp 8834 1309
imp 8835 89
imp 8836 89
imp 466 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 2431 8845
all 8846
all 8847
imp 2431 8848
all 8849
spec 1326 450 3125
spec 8850 750 8851
spec 8831 127 8852
mp 7839 8853 3125
spec 8790 6 8854
spec 8749 8231 8855
= 8649 8683
imp 8857 89
all 8858
imp 8859 89
+ 8688 8394
= 17 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8860 8866
imp 8867 89
imp 8868 89
imp 8680 8869
imp 8870 89
imp 8871 89
imp 466 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 6055 8880
imp 2431 8673
all 8882
spec 1042 450 3125
spec 8883 5 8884
spec 8881 1 8885
mp 2431 8886 3125
mp 8673 8856 8887
subst 8530 8531 757 8644 8888
mp 8421 8506 8889
mp 1444 8890 3125
* 1 127
+ 8892 8892
= 1 8234
+ 1 1
* 127 8895
+ 5 5
* 359 8897
= 8898 1
* 127 1
+ 8900 8900
+ 6155 6155
= 8902 1
+ 8892 8900
+ 486 6155
+ 486 1
= 8905 8906
* 359 1
* 1 359
= 8908 8909
spec 66 127 3125
spec 8910 1 8911
refl 8904
law 8913
subst 8907 8900 8892 8912 8914
+ 1 6155
= 8902 8916
refl 8901
law 8918
subst 8917 8900 8892 8912 8919
subst 8903 8904 8893 8915 8920
* 359 8
+ 6155 8908
= 8922 8923
* 750 8
* 750 1
+ 8272 8926
= 8925 8927
all 8928
spec 74 127 3125
spec 8929 1 8930
spec 8924 1 8931
subst 8899 8901 8893 8921 8932
= 8234 8908
= 1395 1
+ 51 51
* 1 8936
* 5 8936
= 8938 1
+ 52 52
* 5 51
+ 8941 8941
= 8942 1
+ 1 52
+ 5 8941
= 8945 8
spec 53 1 3125
refl 8944
law 8948
subst 8946 52 1 8947 8949
+ 1 8941
= 8942 8951
refl 8940
law 8953
subst 8952 52 1 8947 8954
subst 8943 8944 8895 8950 8955
* 5 219
+ 8941 59
= 8957 8958
spec 74 1 3125
spec 73 51 8960
spec 8959 51 8961
subst 8939 8940 8895 8956 8962
= 1395 59
= 1 8936
= 8936 1
+ 51 0
s 8967
= 8968 193
add0 51
law 8970
refl 8968
law 8972
subst 8969 8967 51 8971 8973
addS 51 0
law 8975
subst 8966 8968 450 8974 8976
refl 8936
law 8978
subst 8965 8936 450 8977 8979
refl 8231
law 8981
subst 8964 450 8936 8980 8982
subst 8935 8937 8895 8963 8983
refl 8347
law 8985
subst 8934 8231 8895 8984 8986
subst 8450 8896 8893 8933 8987
subst 8894 8347 8893 8988 8986
+ 8893 0
add0 8893
law 8991
+ 1 0
= 8392 8993
refl 8348
law 8995
subst 8994 8347 8893 8988 8996
subst 8393 8990 8893 8992 8997
subst 8393 8893 8347 8989 8998
subst 8393 8347 359 8891 8999
mp 8349 8391 9000
intro 9001
mp 8352 8382 9002
mp 8246 8346 9003
refl 112
law 9005
subst 3441 112 8231 9004 9006
= 1 1395
subst 9008 8231 8895 8984 8982
* 8936 1
* 8936 5
= 9011 1
+ 55 55
+ 452 452
= 9014 1
+ 1 55
+ 5 452
= 9017 8
spec 56 1 3125
refl 9016
law 9020
subst 9018 55 1 9019 9021
+ 1 452
= 9014 9023
refl 9013
law 9025
subst 9024 55 1 9019 9026
subst 9015 9016 8895 9022 9027
= 9010 9013
* 8560 1
+ 55 59
= 9030 9031
all 9032
spec 80 51 3125
spec 9033 51 9034
spec 9029 1 9035
subst 9012 9013 8895 9028 9036
= 1868 64
refl 1700
law 9039
subst 9038 450 8936 8980 9040
subst 8230 9010 8895 9037 9041
subst 8230 8895 8231 9009 9042
subst 8230 8231 112 9007 9043
= 8168 1700
imp 9045 89
imp 1695 9046
imp 9047 89
+ 1868 1
= 9049 1868
imp 9050 89
imp 1753 9051
imp 9052 89
= 1 1868
imp 1689 9054
* 450 17
= 1754 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 1753 9061
imp 9062 89
imp 1695 9063
imp 9064 89
imp 9055 9065
imp 9066 89
imp 9053 9067
= 9049 9056
imp 9069 89
imp 1753 9070
imp 9071 89
= 1 9056
imp 1689 9073
* 450 112
= 1754 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 1753 9080
imp 9081 89
imp 1695 9082
imp 9083 89
imp 9074 9084
imp 9085 89
imp 9072 9086
all 9087
= 254 9075
imp 9089 89
imp 253 9090
imp 9091 89
= 1 9075
imp 268 9093
* 450 127
= 314 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 253 9100
imp 9101 89
imp 274 9102
imp 9103 89
imp 9094 9104
imp 9105 89
imp 9092 9106
all 9107
all 9108
spec 329 1700 3125
spec 9109 450 9110
spec 9088 1 9111
spec 9068 0 9112
mp 1695 3125 7017
+ 1868 0
= 9115 1
subst 9054 1700 8895 9042 9040
+ 8895 0
add0 8895
law 9119
= 9115 8993
refl 8168
law 9122
subst 9121 1700 8895 9042 9123
subst 9116 9118 8895 9120 9124
subst 9116 8895 1700 9117 9125
mp 9045 9114 9126
intro 9127
mp 9048 9113 9128
subst 8229 1700 112 9044 9129
mp 8179 8217 9130
mp 268 3125 9131
intro 9132
gen 9133
mp 8162 8165 9134
intro 9135
dne 9136
mp 269 3125 9137
intro 9138
gen 9139
mp 2783 3125 9140
intro 9141
dne 9142
intro 9143
intro 9144
intro 9145
intro 9146
intro 9147
gen 9148
gen 9149
gen 9150
gen 9151
gen 9152
gen 9153
mp 2793 8160 9154
intro 9155
= 1589 127
imp 9157 89
all 9158
imp 9159 89
imp 9160 7845
imp 2593 9161
imp 2770 7867
imp 7839 9163
all 9164
= 7815 112
imp 9166 89
all 9167
imp 9168 89
imp 9169 7935
imp 7919 9170
all 9171
all 9172
= 1415 112
imp 9174 89
all 9175
imp 9176 89
imp 1838 2474
imp 9177 9178
imp 1616 9179
all 9180
all 9181
all 9182
spec 2756 112 3125
spec 9183 127 9184
spec 9173 17 9185
spec 9165 5 9186
spec 9162 1 9187
mp 2628 9188 3125
= 380 2568
imp 9190 89
all 9191
imp 9192 89
+ 2573 112
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 89
imp 2566 9202
imp 9203 89
imp 9204 89
imp 466 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
= 1589 5
imp 9214 89
all 9215
imp 9216 89
imp 9213 9217
imp 7839 9218
imp 7843 9219
imp 2417 9220
= 358 1419
imp 9222 89
all 9223
imp 9224 89
+ 1424 127
= 17 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
imp 9233 89
imp 1413 9234
imp 9235 89
imp 9236 89
imp 466 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
= 380 1480
imp 9246 89
all 9247
imp 9248 89
+ 1485 112
= 17 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9249 9255
imp 9256 89
imp 9257 89
imp 1476 9258
imp 9259 89
imp 9260 89
imp 466 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 186
imp 9245 9270
imp 7852 9271
imp 2417 9272
all 9273
= 2899 112
imp 9275 89
all 9276
imp 9277 89
imp 6055 186
imp 6003 9279
imp 9278 9280
imp 2417 9281
all 9282
all 9283
imp 1588 2207
imp 9285 89
imp 9286 89
imp 466 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 9279
imp 430 9296
imp 2417 9297
all 9298
all 9299
all 9300
spec 2765 450 3125
spec 9301 359 9302
spec 9284 127 9303
spec 9274 112 9304
spec 9221 17 9305
spec 92 450 3125
mp 2417 9306 9307
mp 2770 9308 3125
mp 2593 9309 3125
mp 2628 9310 3125
mp 430 9189 9311
mp 291 9312 3125
mp 1765 9313 3125
intro 9314
intro 9315
intro 9316
intro 9317
intro 9318
gen 9319
gen 9320
gen 9321
gen 9322
gen 9323
gen 9324
mp 2780 9156 9325
intro 9326
* 17 359
+ 9328 1
= 9329 5
imp 9330 89
all 9331
imp 9332 89
= 169 9328
imp 9334 89
all 9335
imp 9336 89
* 112 750
= 380 9338
imp 9339 89
all 9340
imp 9341 89
+ 9338 1
= 9343 5
imp 9344 89
all 9345
imp 9346 89
= 380 5
imp 9348 89
all 9349
imp 9350 89
imp 9347 9351
imp 9342 9352
= 358 17
imp 9354 89
all 9355
imp 9356 89
imp 108 2325
imp 9357 9358
all 9359
spec 125 6 3125
spec 9360 1969 9361
spec 9353 1 9362
s 3132
+ 9364 1
= 9365 9328
imp 9366 89
all 9367
imp 9368 89
= 169 9364
imp 9370 89
all 9371
imp 9372 89
s 3130
= 380 9374
imp 9375 89
all 9376
imp 9377 89
+ 9374 1
= 9379 5
imp 9380 89
all 9381
imp 9382 89
imp 9383 9351
imp 9378 9384
spec 9360 453 9361
spec 9385 1969 9386
= 6 453
imp 8614 9351
spec 110 6 3125
spec 9389 453 9390
= 1 9364
= 9364 1
= 9364 193
spec 56 5 3125
refl 453
law 9396
subst 9394 452 5 9395 9397
subst 9393 6 8615 8637 9398
subst 9393 8615 8560 8618 9399
subst 9392 453 8560 9400 9397
subst 8614 8560 453 9401 8638
mp 9388 9391 9402
mp 9373 9387 9403
= 7855 9328
imp 9405 89
all 9406
imp 9407 89
= 9365 7854
imp 9409 89
all 9410
imp 9411 89
* 750 112
= 9379 9413
imp 9414 89
all 9415
imp 9416 89
+ 9413 1
= 9418 5
imp 9419 89
all 9420
imp 9421 89
imp 9422 9383
imp 9417 9423
* 51 127
s 9425
+ 9426 1
= 9427 17
imp 9428 89
all 9429
imp 9430 89
= 9427 5
imp 9432 89
all 9433
imp 9434 89
imp 108 9435
imp 9431 9436
all 9437
spec 125 453 3125
spec 9438 395 9439
spec 9424 1969 9440
= 25 17
imp 9442 89
all 9443
imp 9444 89
= 451 750
imp 9446 89
all 9447
imp 9448 89
= 9379 8272
imp 9450 89
all 9451
imp 9452 89
imp 121 9453
imp 274 9454
imp 9449 9455
= 451 757
imp 9457 89
all 9458
imp 9459 89
= 9365 2676
imp 9461 89
all 9462
imp 9463 89
imp 108 9464
imp 301 9465
imp 9460 9466
all 9467
= 9365 148
imp 9469 89
all 9470
imp 9471 89
imp 108 9472
imp 301 9473
imp 1949 9474
all 9475
all 9476
spec 442 51 3125
spec 9477 127 9478
spec 9468 5 9479
spec 9456 5 9480
mp 2243 9481 3125
imp 2597 2265
all 9483
all 9484
= 380 2603
imp 9486 89
all 9487
imp 9488 89
+ 2608 112
= 17 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9497 89
imp 9485 9498
imp 9499 89
imp 9500 89
imp 466 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 223
* 5 1469
s 9511
+ 9512 1
= 9513 491
imp 9514 89
all 9515
imp 9516 89
+ 496 9511
= 127 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9517 9523
imp 9524 89
imp 485 9525
imp 895 9526
all 9527
all 9528
imp 9529 989
imp 9530 89
imp 9531 89
imp 466 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 223
all 9541
spec 1388 127 3125
imp 2085 223
imp 1695 9544
imp 108 223
imp 301 9546
all 9547
spec 125 51 3125
spec 9548 450 9549
spec 9545 127 9550
spec 102 51 3125
mp 1695 9551 9552
mp 2243 9553 3125
mp 2230 9543 9554
spec 9542 112 9555
spec 9510 5 9556
mp 2218 9557 3125
mp 301 9482 9558
spec 92 5 3125
mp 9445 9559 9560
mp 9412 9441 9561
= 395 1969
= 7854 1
imp 9564 9422
spec 110 395 3125
spec 9565 1969 9566
spec 8910 5 8911
mp 9563 9567 9568
mp 9408 9562 9569
mp 9369 9404 9570
mp 9337 9363 9571
= 169 1414
imp 9573 89
all 9574
imp 9575 89
imp 9576 1266
all 9577
all 9578
* 127 757
s 9580
+ 9581 1
s 1001
* 9583 5
s 9584
= 9582 9585
imp 9586 89
all 9587
imp 9588 89
* 1 9585
+ 9590 9580
= 17 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9589 9596
imp 9597 89
imp 9598 89
imp 9579 9599
imp 9600 89
imp 9601 89
imp 466 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
= 169 1478
imp 9611 89
all 9612
imp 9613 89
imp 9614 2265
all 9615
all 9616
* 359 902
s 9618
+ 9619 1
s 2601
* 9621 5
s 9622
= 9620 9623
imp 9624 89
all 9625
imp 9626 89
* 1 9623
+ 9628 9618
= 17 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9627 9634
imp 9635 89
imp 9636 89
imp 9617 9637
imp 9638 89
imp 9639 89
imp 466 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 2292 9347
imp 9648 9649
imp 9160 9650
imp 1451 9651
= 169 1417
imp 9653 89
all 9654
imp 9655 89
imp 9656 9526
all 9657
all 9658
s 1414
* 9660 5
s 9661
= 358 9662
imp 9663 89
all 9664
imp 9665 89
* 1 9662
+ 9667 127
= 17 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9666 9673
imp 9674 89
imp 9675 89
imp 9659 9676
imp 9677 89
imp 9678 89
imp 466 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 2597 9526
all 9688
all 9689
imp 9690 9498
imp 9691 89
imp 9692 89
imp 466 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 108
imp 9687 9702
imp 2770 9703
imp 2929 9704
all 9705
= 169 3281
imp 9707 89
all 9708
imp 9709 89
* 5 1390
s 9711
+ 9712 1
= 9713 491
imp 9714 89
all 9715
imp 9716 89
+ 496 9711
= 127 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9717 9723
imp 9724 89
imp 485 9725
imp 9710 9726
all 9727
all 9728
s 1478
* 9730 5
s 9731
= 358 9732
imp 9733 89
all 9734
imp 9735 89
* 1 9732
+ 9737 127
= 17 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9736 9743
imp 9744 89
imp 9745 89
imp 9729 9746
imp 9747 89
imp 9748 89
imp 466 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 1162 9726
all 9758
all 9759
imp 9760 1197
imp 9761 89
imp 9762 89
imp 466 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 108
imp 9757 9772
imp 9169 9773
imp 3255 9774
all 9775
all 9776
* 5 1648
s 9778
+ 9779 1
= 9780 491
imp 9781 89
all 9782
imp 9783 89
+ 496 9778
= 127 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
imp 485 9792
imp 1585 9793
all 9794
all 9795
imp 9796 2207
imp 9797 89
imp 9798 89
imp 466 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 1162 9793
all 9808
all 9809
imp 9810 1197
imp 9811 89
imp 9812 89
imp 466 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 108
imp 9807 9822
imp 132 9823
imp 3423 9824
all 9825
all 9826
all 9827
spec 2238 127 3125
spec 9828 231 9829
spec 9777 17 9830
spec 9706 1969 9831
spec 9652 1 9832
mp 2230 9833 9554
mp 430 9834 3125
* 112 902
s 9836
+ 9837 1
= 9838 9623
imp 9839 89
all 9840
imp 9841 89
+ 9628 9836
= 17 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9842 9848
imp 9849 89
imp 9850 89
imp 9617 9851
imp 9852 89
imp 9853 89
imp 466 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9509 9862
imp 1005 9526
all 9864
all 9865
* 112 935
s 9867
+ 9868 1
= 9869 1014
imp 9870 89
all 9871
imp 9872 89
+ 1019 9867
= 17 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9873 9879
imp 9880 89
imp 9881 89
imp 9866 9882
imp 9883 89
imp 9884 89
imp 466 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9540 9893
all 9894
spec 1042 127 3125
spec 9895 112 9896
spec 9863 5 9897
mp 2218 9898 3125
mp 9610 9835 9899
mp 2023 9900 3125
mp 9333 9572 9901
intro 9902
intro 9903
intro 9904
intro 9905
gen 9906
gen 9907
gen 9908
gen 9909
gen 9910
mp 2766 9327 9911
intro 9912
imp 1689 191
= 1754 0
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 1753 9919
imp 9920 89
imp 1695 9921
imp 9922 89
imp 9914 9923
imp 9924 89
imp 9925 191
spec 2495 450 3125
spec 9926 1 9927
imp 1689 104
= 2664 5
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 2663 9934
imp 9935 89
imp 1695 9936
imp 9937 89
imp 9929 9938
imp 9939 89
imp 268 1900
* 112 0
+ 9942 1
= 9943 359
imp 9944 89
imp 278 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 274 9950
imp 9951 89
imp 9941 9952
imp 9953 89
= 1507 750
imp 9955 89
imp 394 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 610 9961
imp 9962 89
imp 1506 9963
imp 9964 89
= 396 750
imp 9966 89
imp 394 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 610 9972
imp 9973 89
imp 6120 9974
imp 9975 89
imp 9976 402
imp 9965 9977
= 7855 757
imp 9979 89
imp 6154 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 2230 9985
imp 9986 89
imp 7853 9987
imp 9988 89
= 6156 757
imp 9990 89
imp 6154 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 2230 9996
imp 9997 89
imp 6150 9998
imp 9999 89
imp 10000 104
imp 9989 10001
all 10002
= 1070 902
imp 10004 89
imp 278 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 274 10010
imp 10011 89
imp 1069 10012
imp 10013 89
imp 10014 104
imp 1838 10015
all 10016
all 10017
spec 1086 127 3125
spec 10018 17 10019
spec 10003 5 10020
spec 9978 0 10021
mp 2463 10022 3125
* 17 0
+ 10024 127
= 10025 127
imp 10026 89
imp 2750 10027
imp 10028 89
imp 1328 1900
* 127 0
+ 10031 1
= 10032 750
imp 10033 89
imp 394 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 610 10039
imp 10040 89
imp 10030 10041
imp 10042 89
imp 9947 10043
imp 9969 9989
all 10045
= 254 757
imp 10047 89
imp 253 10048
imp 10049 89
imp 10050 1838
all 10051
all 10052
spec 295 127 3125
spec 10053 17 10054
spec 10046 0 10055
spec 10044 127 10056
mp 2750 3125 3125
+ 9942 359
= 10059 1
+ 0 127
spec 3 127 3125
+ 1 359
= 10059 10063
mul0 17
law 10065
refl 10025
law 10067
subst 10064 10024 0 10066 10068
subst 10060 10061 127 10062 10069
mp 10026 10058 10070
intro 10071
mp 10029 10057 10072
mp 9954 10023 10073
subst 9940 5 0 10074 3125
mp 9925 9928 10075
intro 10076
intro 10077
intro 10078
intro 10079
gen 10080
gen 10081
gen 10082
gen 10083
gen 10084
mp 2757 9913 10085
intro 10086
imp 268 89
mp 2550 3125 3125
intro 10089
intro 10090
mp 2552 3125 10091
intro 10092
dne 10093
mp 2547 3125 3125
intro 10095
intro 10096
mp 2549 10094 10097
intro 10098
dne 10099
mp 2542 3125 3125
intro 10101
intro 10102
mp 2546 10100 10103
intro 10104
dne 10105
mp 2541 10106 3125
mp 269 10107 3125
intro 10108
imp 614 1766
imp 848 10110
spec 214 17 3125
spec 10111 51 10112
mp 1953 10113 3125
= 0 17
imp 10115 89
= 2 112
imp 10117 89
all 10118
imp 10119 89
spec 6089 17 6090
spec 97 17 3125
mp 10120 10121 10122
subst 191 0 17 3125 6095
mp 268 3125 10124
intro 10125
mp 10116 10123 10126
mp 274 10114 10127
mp 2541 10109 10128
mp 191 3125 10129
intro 10130
mp 2538 3125 3125
intro 10132
intro 10133
mp 2552 3125 10134
intro 10135
dne 10136
mp 268 10137 3125
mp 269 10138 3125
mp 191 3125 10139
intro 10140
mp 10088 10131 10141
intro 10142
dne 10143
intro 10144
intro 10145
intro 10146
gen 10147
gen 10148
gen 10149
mp 2746 10087 10150
intro 10151
mp 2715 3125 3125
intro 10153
intro 10154
mp 2717 3125 10155
intro 10156
dne 10157
mp 2712 3125 3125
intro 10159
intro 10160
mp 2714 10158 10161
intro 10162
dne 10163
mp 2688 3125 3125
intro 10165
intro 10166
mp 2711 10164 10167
intro 10168
dne 10169
mp 2682 10170 3125
mp 2683 10171 3125
mp 268 10172 3125
mp 269 10173 3125
mp 2684 3125 10174
intro 10175
* 757 1
= 10177 935
subst 311 17 0 3125 3753
* 757 0
= 10180 1
subst 4384 902 0 3125 5884
mul0 750
law 10183
subst 10181 0 902 10182 10184
subst 10178 0 17 10179 10185
mp 2681 3125 3125
intro 10187
intro 10188
mp 2714 10158 10189
intro 10190
dne 10191
mp 1328 10192 3125
subst 104 2679 902 10186 10193
mp 2684 3125 10194
intro 10195
mp 2683 10176 10196
intro 10197
dne 10198
mp 2684 3125 10199
intro 10200
* 902 1
= 10202 935
refl 5
law 10204
subst 331 5 0 3125 10205
* 902 0
= 10207 1
mul0 757
law 10209
subst 10208 0 902 10182 10210
subst 10203 0 5 10206 10211
mp 2678 3125 3125
intro 10213
intro 10214
mp 2717 3125 10215
intro 10216
dne 10217
mp 1446 10218 3125
subst 104 2676 902 10212 10219
mp 2684 3125 10220
intro 10221
mp 2682 10201 10222
intro 10223
dne 10224
intro 10225
intro 10226
mp 2686 3125 10227
mp 2709 3125 3125
intro 10229
intro 10230
mp 2711 10164 10231
intro 10232
dne 10233
mp 2693 3125 3125
intro 10235
intro 10236
mp 2708 10234 10237
intro 10238
dne 10239
mp 2682 10240 3125
mp 2683 10241 3125
mp 268 10242 3125
mp 2537 10243 3125
mp 2689 3125 10244
intro 10245
= 0 51
= 219 51
imp 10248 89
all 10249
imp 10250 89
imp 223 6087
spec 189 0 3125
spec 10252 51 10253
spec 229 0 3125
mp 10251 10254 10255
imp 1689 269
= 2664 0
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 2663 10262
imp 10263 89
imp 1695 10264
imp 10265 89
imp 10257 10266
imp 10267 89
spec 9926 5 9927
imp 1689 402
= 2647 5
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 2646 10275
imp 10276 89
imp 1695 10277
imp 10278 89
imp 10270 10279
imp 10280 89
subst 10281 112 0 3125 3125
mp 10268 10269 10282
subst 331 5 0 10283 10205
subst 2531 5 51 3125 10284
mp 10247 10256 10285
intro 10286
dne 10287
mp 2689 3125 10288
intro 10289
mp 2683 10246 10290
intro 10291
dne 10292
mp 2689 3125 10293
intro 10294
= 10202 902
subst 331 5 51 3125 10205
spec 53 757 3125
subst 10296 51 5 10297 10298
subst 104 2676 757 10299 10219
mp 2689 3125 10300
intro 10301
mp 2682 10295 10302
intro 10303
dne 10304
intro 10305
intro 10306
mp 2691 3125 10307
mp 2706 3125 3125
intro 10309
intro 10310
mp 2708 10234 10311
intro 10312
dne 10313
mp 2698 3125 3125
intro 10315
intro 10316
mp 2705 10314 10317
intro 10318
dne 10319
mp 2682 10320 3125
mp 2683 10321 3125
mp 2541 10322 3125
mp 269 10323 3125
mp 2694 3125 10324
intro 10325
= 10177 757
subst 311 17 51 3125 3753
spec 53 750 3125
subst 10327 51 17 10328 10329
subst 104 2679 750 10330 10193
mp 2694 3125 10331
intro 10332
mp 2683 10326 10333
intro 10334
dne 10335
mp 2694 3125 10336
intro 10337
imp 1689 268
= 2647 0
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 2646 10344
imp 10345 89
imp 1695 10346
imp 10347 89
imp 10339 10348
imp 10349 89
spec 9926 17 9927
imp 1689 1766
= 1701 5
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 1699 10357
imp 10358 89
imp 1695 10359
imp 10360 89
imp 10352 10361
imp 10362 89
subst 10363 127 0 3125 3125
mp 10350 10351 10364
subst 311 17 0 10365 3753
subst 2531 17 51 3125 10366
mp 10247 10256 10367
intro 10368
dne 10369
mp 2694 3125 10370
intro 10371
mp 2682 10338 10372
intro 10373
dne 10374
intro 10375
intro 10376
mp 2696 3125 10377
mp 2703 3125 3125
intro 10379
intro 10380
mp 2705 10314 10381
intro 10382
dne 10383
mp 2682 10384 3125
mp 2683 10385 3125
mp 2541 10386 3125
mp 2537 10387 3125
mp 2699 3125 10388
intro 10389
mp 2699 3125 10288
intro 10391
mp 2683 10390 10392
intro 10393
dne 10394
mp 2699 3125 10395
intro 10396
mp 2699 3125 10370
intro 10398
mp 2682 10397 10399
intro 10400
dne 10401
intro 10402
intro 10403
mp 2701 10378 10404
intro 10405
mp 2721 10308 10406
intro 10407
mp 2724 10228 10408
intro 10409
intro 10410
intro 10411
intro 10412
intro 10413
gen 10414
gen 10415
gen 10416
gen 10417
gen 10418
gen 10419
gen 10420
gen 10421
gen 10422
mp 2740 10152 10423
intro 10424
spec 2182 1 3125
= 51 0
imp 268 10427
* 112 51
+ 10429 1
= 10430 127
imp 10431 89
imp 278 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 274 10437
imp 10438 89
imp 10428 10439
imp 10440 89
imp 400 89
all 10442
imp 10443 89
imp 610 10444
imp 10445 89
imp 6120 10446
imp 10447 89
imp 10448 402
imp 1518 10449
= 6156 750
imp 10451 89
imp 6154 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 2230 10457
imp 10458 89
imp 6150 10459
imp 10460 89
imp 10461 104
imp 7866 10462
all 10463
= 1070 757
imp 10465 89
imp 278 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 274 10471
imp 10472 89
imp 1069 10473
imp 10474 89
imp 10475 104
imp 7934 10476
all 10477
all 10478
spec 1086 112 3125
spec 10479 17 10480
spec 10464 5 10481
spec 10450 51 10482
mp 291 10483 3125
* 17 51
+ 10485 0
= 10486 112
imp 10487 89
imp 274 10488
imp 10489 89
imp 1328 10427
* 127 51
+ 10492 1
= 10493 359
imp 10494 89
imp 394 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 610 10500
imp 10501 89
imp 10491 10502
imp 10503 89
imp 10434 10504
imp 400 7866
all 10506
= 254 750
imp 10508 89
imp 253 10509
imp 10510 89
imp 10511 7934
all 10512
all 10513
spec 295 112 3125
spec 10514 17 10515
spec 10507 51 10516
spec 10505 0 10517
imp 9213 223
spec 8385 127 8387
spec 10519 17 10520
mp 2628 10521 3125
mp 274 3125 10522
+ 10429 0
= 10524 1
= 1477 2603
imp 10526 89
all 10527
imp 10528 89
+ 2608 750
= 17 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 10529 10535
imp 10536 89
imp 10537 89
imp 2600 10538
imp 10539 89
imp 10540 89
imp 466 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
= 7815 2568
imp 10550 89
all 10551
imp 10552 89
+ 2573 757
= 17 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10553 10559
imp 10560 89
imp 10561 89
imp 2566 10562
imp 10563 89
imp 10564 89
imp 466 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 9213 8285
imp 10573 10574
= 358 1480
imp 10576 89
all 10577
imp 10578 89
+ 1485 127
= 17 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10579 10585
imp 10586 89
imp 10587 89
imp 1476 10588
imp 10589 89
imp 10590 89
imp 466 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 9269 104
imp 10599 10600
all 10601
spec 6059 127 6060
spec 10602 112 10603
spec 10575 17 10604
= 7815 6934
imp 10606 89
all 10607
imp 10608 89
+ 6939 757
= 17 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10609 10615
imp 10616 89
imp 10617 89
imp 6932 10618
imp 10619 89
imp 10620 89
imp 466 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
subst 10629 359 127 3125 3125
mp 10549 10605 10630
mp 2628 10631 3125
subst 3441 112 17 10632 9006
add0 17
law 10634
= 10524 8993
spec 53 17 3125
refl 10486
law 10638
subst 10636 10485 17 10637 10639
subst 10525 8624 17 10635 10640
subst 10525 17 112 10633 10641
mp 10487 10523 10642
intro 10643
mp 10490 10518 10644
mp 10441 10484 10645
subst 9940 5 51 10646 3125
mp 2181 10426 10647
intro 10648
intro 10649
intro 10650
intro 10651
intro 10652
gen 10653
gen 10654
gen 10655
gen 10656
gen 10657
gen 10658
mp 2639 10425 10659
intro 10660
mp 2544 3125 3125
intro 10662
intro 10663
mp 2546 10100 10664
intro 10665
dne 10666
mp 2541 10667 3125
mp 2537 10668 3125
subst 104 51 17 10328 10669
intro 10670
mp 2541 10671 10128
mp 331 3125 10672
intro 10673
mp 2540 3125 3125
intro 10675
intro 10676
mp 2549 10094 10677
intro 10678
dne 10679
mp 268 10680 3125
mp 2537 10681 3125
subst 104 0 17 10179 10682
mp 331 3125 10683
intro 10684
mp 10088 10674 10685
intro 10686
dne 10687
intro 10688
intro 10689
intro 10690
gen 10691
gen 10692
gen 10693
mp 2559 10661 10694
intro 10695
imp 336 2535
all 10697
all 10698
= 7 6
imp 10700 89
all 10701
imp 10702 89
= 7 168
imp 10704 89
all 10705
imp 10706 89
imp 10707 2535
spec 10698 193 3125
spec 10708 1 10709
spec 92 193 3125
mp 10703 10710 10711
gen 10712
intro 10713
all 10708
imp 10698 10715
all 10716
= 7 0
imp 10718 89
all 10719
imp 10720 89
imp 10721 2535
all 10722
ind 10698
spec 181 1 3125
imp 97 186
imp 470 10726
imp 108 9351
imp 2321 10728
all 10729
spec 125 193 3125
spec 10730 0 10731
spec 10727 1 10732
mp 10721 10733 3125
mp 97 10734 6092
mp 180 10725 10735
intro 10736
dne 10737
intro 10738
gen 10739
mp 10723 10724 10740
= 9049 112
imp 10742 89
imp 1753 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 1695 10748
imp 10749 89
imp 9914 10750
imp 10751 89
imp 10752 89
all 10753
= 254 127
imp 10755 89
imp 253 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 301 10761
imp 10762 89
imp 297 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
spec 309 5 3125
spec 10768 450 10769
= 112 17
imp 3453 89
all 10772
imp 269 2699
= 337 750
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 336 10779
imp 10780 89
imp 301 10781
imp 10782 89
imp 10774 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
spec 352 112 3125
spec 10788 450 10789
= 127 112
+ 9075 5
+ 9095 17
= 10793 1
+ 9056 1
+ 9075 1
= 10796 359
imp 10797 89
imp 1753 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 1695 10803
imp 10804 89
imp 10339 10805
imp 10806 89
imp 1689 1328
+ 9095 1
= 10809 750
imp 10810 89
imp 1753 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 1695 10816
imp 10817 89
imp 10808 10818
imp 10819 89
imp 7053 10797
imp 10820 10821
= 10795 757
imp 10823 89
imp 1753 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 1695 10829
imp 10830 89
imp 10257 10831
imp 10832 89
= 9049 750
imp 6300 10834
imp 10833 10835
all 10836
imp 268 2689
= 314 902
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 253 10843
imp 10844 89
imp 274 10845
imp 10846 89
imp 10838 10847
imp 10848 89
imp 10849 10047
imp 1838 10850
all 10851
all 10852
spec 425 127 3125
spec 10853 450 10854
spec 10837 17 10855
spec 10822 1 10856
mp 10807 10857 3125
mp 3453 10858 3125
= 2664 10792
= 1457 1469
imp 10861 89
imp 1455 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 1451 10867
imp 10868 89
imp 1447 10869
imp 10870 89
imp 10871 3151
imp 1803 10872
all 10873
all 10874
all 10875
all 10876
all 10877
all 10878
all 10879
= 1457 1390
imp 10881 89
imp 1455 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 1451 10887
imp 10888 89
imp 1447 10889
imp 10890 89
imp 10891 1841
imp 1803 10892
all 10893
all 10894
all 10895
all 10896
all 10897
all 10898
all 10899
imp 10900 8285
= 358 750
imp 10902 89
all 10903
imp 10904 89
imp 1455 2535
spec 10906 112 3125
all 10811
imp 10908 89
= 358 9095
imp 10910 89
all 10911
imp 10912 89
* 450 359
= 1589 10914
imp 10915 89
all 10916
imp 10917 89
+ 10914 1
= 10919 5
imp 10920 89
all 10921
imp 10922 89
imp 10923 9217
imp 10918 10924
= 1477 17
imp 10926 89
all 10927
imp 10928 89
imp 108 8065
imp 10929 10930
all 10931
spec 125 231 3125
spec 10932 9075 10933
spec 10925 359 10934
= 9427 9095
imp 10936 89
all 10937
imp 10938 89
= 358 9426
imp 10940 89
all 10941
imp 10942 89
* 51 359
s 10944
= 1589 10945
imp 10946 89
all 10947
imp 10948 89
+ 10945 1
= 10950 5
imp 10951 89
all 10952
imp 10953 89
imp 10954 9217
imp 10949 10955
spec 10932 9374 10933
spec 10956 9075 10957
= 231 9374
= 357 1
imp 10960 9217
spec 110 231 3125
spec 10961 9374 10962
+ 51 112
= 1 9426
= 9426 1
+ 112 51
+ 1 127
= 128 10968
spec 15 112 3125
spec 10969 51 10970
+ 127 51
= 1 10972
= 10972 1
+ 112 0
s 10975
+ 127 0
s 10977
= 10978 193
add0 112
law 10980
refl 10976
law 10982
subst 10979 10975 112 10981 10983
addS 112 0
law 10985
subst 10974 10976 231 10984 10986
refl 10967
law 10988
subst 10973 10967 231 10987 10989
= 9426 193
spec 56 112 3125
refl 9374
law 10993
subst 10991 3130 112 10992 10994
subst 10966 231 10967 10990 10995
subst 10966 10967 10964 10971 10996
subst 10965 9374 10964 10997 10994
subst 10960 10967 10964 10971 10990
subst 10960 10964 9374 10998 10999
mp 10959 10963 11000
mp 10943 10958 11001
= 10809 9095
imp 11003 89
all 11004
imp 11005 89
= 10950 10914
imp 11007 89
all 11008
imp 11009 89
imp 10923 10954
imp 11010 11011
* 51 750
s 11013
+ 11014 1
= 11015 17
imp 11016 89
all 11017
imp 11018 89
= 11015 5
imp 11020 89
all 11021
imp 11022 89
imp 108 11023
imp 11019 11024
all 11025
spec 125 9374 3125
spec 11026 9075 11027
spec 11012 9075 11028
= 128 127
imp 11030 89
all 11031
imp 11032 89
= 2244 5
imp 11034 89
all 11035
imp 11036 89
= 10950 1868
imp 11038 89
all 11039
imp 11040 89
imp 11037 11041
imp 2230 11042
imp 2417 11043
= 9365 1868
imp 11045 89
all 11046
imp 11047 89
imp 108 11048
imp 301 11049
imp 2417 11050
all 11051
spec 9477 450 9478
spec 11052 112 11053
spec 11044 112 11054
mp 2417 11055 9307
imp 8166 89
= 2 127
imp 11058 89
all 11059
imp 11060 89
spec 6089 112 6090
spec 97 112 3125
mp 11061 11062 11063
subst 191 0 112 3125 6095
mp 1328 3125 11065
intro 11066
mp 11057 11064 11067
mp 610 11056 11068
spec 92 112 3125
mp 11033 11069 11070
mp 10939 11029 11071
= 9075 9075
= 9095 1
imp 11074 10923
spec 110 9075 3125
spec 11075 9075 11076
refl 9075
law 11078
mp 11073 11077 11079
mp 11006 11072 11080
mp 10939 11002 11081
mp 10913 10935 11082
= 9049 757
imp 11084 89
imp 1753 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 1695 11090
imp 11091 89
imp 9914 11092
imp 11093 89
all 11085
imp 11095 89
imp 11094 11096
imp 8375 89
all 11098
imp 11099 89
imp 301 11100
imp 11101 89
imp 297 11102
imp 11103 89
all 8373
imp 11105 89
imp 11104 11106
all 11107
spec 448 359 3125
spec 11108 450 11109
spec 11097 112 11110
mp 10820 11111 3125
mp 10909 11083 11112
mp 10905 3125 11113
intro 11114
subst 3441 112 0 3125 9006
= 0 359
imp 11117 89
= 2 750
imp 11119 89
all 11120
imp 11121 89
spec 6089 359 6090
spec 97 359 3125
mp 11122 11123 11124
subst 191 0 359 3125 6095
mp 1445 3125 11126
intro 11127
mp 11118 11125 11128
subst 1455 0 112 11116 11129
mp 10905 3125 11130
intro 11131
mp 2683 11115 11132
intro 11133
dne 11134
mp 10905 10907 11135
spec 10901 17 11136
+ 51 1469
= 169 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 1410
all 11143
all 11144
+ 51 935
s 11146
* 11147 5
s 11148
= 1415 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 902
= 17 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11153 11160
imp 11161 89
imp 11162 89
imp 11145 11163
imp 11164 89
imp 11165 89
imp 466 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
= 1589 11149
imp 11175 89
all 11176
imp 11177 89
+ 11154 359
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 11145 11187
imp 11188 89
imp 11189 89
imp 466 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 1768
imp 1712 11199
imp 1688 11200
imp 11174 11201
all 11202
all 11203
all 11204
all 11205
all 11206
all 11207
all 11208
imp 1864 1410
all 11210
all 11211
s 450
+ 11213 1
= 11214 1869
imp 11215 89
all 11216
imp 11217 89
+ 1874 450
= 17 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 11218 11224
imp 11225 89
imp 11226 89
imp 11212 11227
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
imp 1689 1446
= 10919 757
imp 11240 89
imp 1753 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 1695 11246
imp 11247 89
imp 11239 11248
imp 11249 89
imp 10834 89
imp 1753 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 1695 11256
imp 11257 89
imp 9914 11258
imp 11259 89
= 1457 2815
imp 11261 89
imp 1455 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 1451 11267
imp 11268 89
imp 1447 11269
imp 11270 89
= 280 1648
imp 11272 89
imp 278 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 274 11278
imp 11279 89
imp 270 11280
imp 11281 89
imp 11282 1767
imp 11198 11283
imp 1712 11284
imp 11271 11285
imp 11174 11286
all 11287
all 11288
all 11289
all 11290
all 11291
all 11292
all 11293
imp 11294 10900
imp 11260 11295
imp 11250 11296
imp 11238 11297
= 10795 902
imp 11299 89
imp 1753 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 1695 11305
imp 11306 89
imp 10257 11307
imp 11308 89
= 1457 1639
imp 11310 89
imp 1455 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 1451 11316
imp 11317 89
imp 1447 11318
imp 11319 89
imp 7109 1767
imp 11198 11321
imp 1712 11322
imp 11320 11323
imp 11174 11324
all 11325
all 11326
all 11327
all 11328
all 11329
all 11330
all 11331
imp 11332 1850
imp 11094 11333
imp 11309 11334
imp 11238 11335
all 11336
= 1589 1869
imp 11338 89
all 11339
imp 11340 89
+ 1874 359
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 11212 11350
imp 11351 89
imp 11352 89
imp 466 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
= 1457 2805
imp 11362 89
imp 1455 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 1451 11368
imp 11369 89
imp 1447 11370
imp 11371 89
imp 3622 1767
imp 11198 11373
imp 1712 11374
imp 11372 11375
imp 11174 11376
all 11377
all 11378
all 11379
all 11380
all 11381
all 11382
all 11383
imp 11384 1850
imp 10014 11385
imp 8326 11386
imp 11361 11387
all 11388
all 11389
= 1457 2852
imp 11391 89
imp 1455 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 1451 11397
imp 11398 89
imp 1447 11399
imp 11400 89
imp 2891 1767
imp 1736 11402
imp 1712 11403
imp 11401 11404
imp 1677 11405
all 11406
all 11407
all 11408
all 11409
all 11410
all 11411
all 11412
imp 11413 1850
imp 8337 11414
imp 3148 11415
imp 1616 11416
all 11417
all 11418
all 11419
= 280 1469
imp 11421 89
imp 278 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 274 11427
imp 11428 89
imp 270 11429
imp 11430 89
= 1457 2965
imp 11432 89
imp 1455 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 1451 11438
imp 11439 89
imp 1447 11440
imp 11441 89
imp 11442 1770
imp 1677 11443
all 11444
all 11445
all 11446
all 11447
all 11448
all 11449
all 11450
imp 11451 1850
imp 1638 11452
imp 11431 11453
imp 1616 11454
all 11455
all 11456
all 11457
all 11458
spec 1859 359 3125
spec 11459 127 11460
spec 11420 51 11461
spec 11390 450 11462
spec 11337 112 11463
spec 11298 17 11464
spec 1894 450 3125
mp 11238 11465 11466
mp 10820 11467 3125
mp 10807 11468 3125
imp 1827 11283
imp 1712 11470
imp 11271 11471
imp 1803 11472
all 11473
all 11474
all 11475
all 11476
all 11477
all 11478
spec 11479 219 3125
gen 11480
mp 11209 11469 11481
mp 10880 11137 11482
subst 3441 112 17 11483 9006
= 10796 10792
imp 10427 1446
= 7 51
imp 11487 89
all 11488
imp 11489 89
+ 10944 1
= 11491 359
imp 11492 89
imp 11490 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 10251 11498
imp 11499 89
imp 11486 11500
imp 11501 89
imp 470 1410
all 11503
all 11504
imp 11505 509
imp 11506 89
imp 11507 89
imp 466 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 10427 1445
+ 11013 1
= 11518 750
imp 11519 89
imp 11490 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 10251 11525
imp 11526 89
imp 11517 11527
imp 11528 89
imp 10427 2924
* 51 757
+ 11531 1
= 11532 757
imp 11533 89
imp 11490 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 10251 11539
imp 11540 89
imp 11530 11541
imp 11542 89
imp 7053 402
imp 11529 11544
imp 11516 11545
imp 4807 11546
imp 11543 11547
imp 11516 11548
imp 10427 3250
* 51 902
+ 11551 1
= 11552 902
imp 11553 89
imp 11490 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 10251 11559
imp 11560 89
imp 11550 11561
imp 11562 89
= 112 757
imp 1689 11564
= 1701 902
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 1699 11570
imp 11571 89
imp 1695 11572
imp 11573 89
imp 11565 11574
imp 11575 89
imp 10427 269
+ 3132 1
= 11578 757
imp 11579 89
imp 11490 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 10251 11585
imp 11586 89
imp 11577 11587
imp 11588 89
imp 11589 1767
imp 11516 11590
imp 11576 11591
imp 11563 11592
imp 11516 11593
all 11594
imp 10427 2640
* 51 935
+ 11597 1
= 11598 935
imp 11599 89
imp 11490 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 10251 11605
imp 11606 89
imp 11596 11607
imp 11608 89
imp 1689 6217
= 6227 935
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 6226 11615
imp 11616 89
imp 1695 11617
imp 11618 89
imp 11610 11619
imp 11620 89
= 1589 453
imp 11622 89
all 11623
imp 11624 89
+ 458 359
= 17 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11625 11631
imp 11632 89
imp 11633 89
imp 11505 11634
imp 11635 89
imp 11636 89
imp 466 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 1765 8285
imp 1838 11646
imp 11645 11647
imp 11621 11648
imp 11609 11649
imp 11516 11650
all 11651
all 11652
imp 10427 3521
* 51 1416
+ 11655 1
= 11656 1416
imp 11657 89
imp 11490 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 10251 11663
imp 11664 89
imp 11654 11665
imp 11666 89
= 112 935
imp 1689 11668
= 1701 1416
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 1699 11674
imp 11675 89
imp 1695 11676
imp 11677 89
imp 11669 11678
imp 11679 89
imp 8326 1767
imp 11645 11681
imp 11680 11682
imp 11667 11683
imp 11516 11684
all 11685
all 11686
all 11687
= 11491 1469
imp 11689 89
imp 11490 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 10251 11695
imp 11696 89
imp 11486 11697
imp 11698 89
imp 11645 3149
imp 1712 11700
imp 11699 11701
imp 11516 11702
all 11703
all 11704
all 11705
all 11706
= 1415 453
imp 11708 89
all 11709
imp 11710 89
+ 458 902
= 17 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 11719 89
imp 11505 11720
imp 11721 89
imp 11722 89
imp 466 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11431 1767
imp 11645 11732
imp 1712 11733
imp 10891 11734
imp 11731 11735
all 11736
all 11737
all 11738
all 11739
all 11740
imp 1827 1768
imp 1712 11742
imp 1688 11743
imp 1803 11744
all 11745
all 11746
all 11747
all 11748
all 11749
all 11750
spec 11751 0 3125
spec 11741 51 11752
spec 11707 359 11753
spec 11688 5 11754
spec 11653 51 11755
spec 11595 127 11756
spec 11549 1 11757
spec 520 450 3125
mp 11516 11758 11759
+ 10944 0
= 11761 359
imp 11762 89
imp 10251 11763
imp 11764 89
imp 11522 11543
+ 452 1
= 11767 757
imp 11768 89
imp 11490 11769
imp 11770 89
= 11578 902
imp 11772 89
imp 11490 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 10251 11778
imp 11779 89
imp 11577 11780
imp 11781 89
imp 11771 11782
all 11783
spec 8378 51 8379
spec 11784 359 11785
spec 11766 0 11786
mp 10251 3125 10255
+ 11013 0
= 11789 1
+ 359 0
add0 359
law 11792
= 11789 8993
spec 56 359 3125
refl 11761
law 11796
subst 11794 10944 359 11795 11797
subst 11790 11791 359 11793 11798
mp 11762 11788 11799
intro 11800
mp 11765 11787 11801
mp 11529 11760 11802
mp 4192 11803 3125
mp 11516 11804 11759
+ 9425 0
= 11806 127
imp 11807 89
imp 10251 11808
imp 11809 89
imp 11495 11529
= 11767 750
imp 11812 89
imp 11490 11813
imp 11814 89
imp 11815 11589
all 11816
spec 10053 51 10054
spec 11817 127 11818
spec 11811 0 11819
= 11761 1
add0 127
law 11822
= 11761 8993
spec 56 127 3125
refl 11806
law 11826
subst 11824 9425 127 11825 11827
subst 11821 10977 127 11823 11828
mp 11807 11788 11829
intro 11830
mp 11810 11820 11831
mp 11502 11805 11832
mp 3453 11833 3125
subst 331 5 1 11834 10205
refl 10795
law 11836
subst 11485 1 5 11835 11837
subst 10860 17 112 11484 11838
subst 10794 10795 127 10859 11839
= 1 10793
imp 6300 10810
imp 11250 11842
imp 4033 11084
imp 11309 11844
all 11845
imp 268 2684
= 314 935
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 253 11852
imp 11853 89
imp 274 11854
imp 11855 89
imp 11847 11856
imp 11857 89
imp 11858 8372
imp 8326 11859
all 11860
all 11861
spec 425 359 3125
spec 11862 450 11863
spec 11846 112 11864
spec 11843 5 11865
mp 10820 11866 3125
mp 4192 11867 3125
refl 10792
law 11869
subst 11841 10792 359 11868 11870
subst 3236 10792 127 11840 11871
mp 2629 3125 11872
intro 11873
gen 11874
mp 10773 10790 11875
intro 11876
dne 11877
mp 10791 3125 11878
intro 11879
gen 11880
mp 10773 10790 11881
intro 11882
dne 11883
mp 10771 3125 11884
intro 11885
gen 11886
mp 10754 10770 11887
intro 11888
dne 11889
mp 37 3125 11890
intro 11891
gen 11892
mp 10754 10770 11893
intro 11894
dne 11895
mp 104 3125 11896
intro 11897
spec 2532 1 3125
= 1457 902
imp 11900 89
imp 1455 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 1451 11906
imp 11907 89
imp 1447 11908
imp 11909 89
imp 1827 11681
imp 1712 11911
imp 11910 11912
imp 1803 11913
all 11914
all 11915
all 11916
all 11917
all 11918
all 11919
all 11920
subst 11921 5 0 3125 3125
mp 2530 11899 11922
subst 402 0 1 11923 3125
mp 104 3125 11924
intro 11925
mp 2408 11898 11926
intro 11927
dne 11928
intro 11929
gen 11930
intro 11931
imp 278 2535
spec 11933 1 3125
imp 121 186
imp 952 11935
spec 10730 5 10731
spec 11936 17 11937
mp 336 11938 3125
= 380 6
imp 11940 89
all 11941
imp 11942 89
imp 11943 121
spec 217 5 3125
spec 11944 17 11945
mp 799 11946 3125
mp 625 11939 11947
mp 253 11934 11948
intro 11949
gen 11950
mp 10698 11932 11951
intro 11952
gen 11953
intro 11954
gen 11955
mp 10717 10741 11956
mp 10699 10714 11957
mp 2536 10696 11958
intro 11959
spec 2481 1 3125
imp 2600 9498
imp 11962 89
imp 11963 89
imp 466 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
spec 8163 112 8164
imp 2507 89
all 11976
imp 11977 89
spec 309 0 3125
spec 11978 1 11979
= 280 0
imp 11981 89
imp 278 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 274 11987
imp 11988 89
imp 270 11989
imp 11990 89
= 396 0
imp 11992 89
imp 394 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 610 11998
imp 11999 89
imp 6120 12000
imp 12001 89
imp 12002 191
spec 2509 17 3125
spec 12003 5 12004
mp 11991 12005 3125
subst 9940 5 0 12006 3125
mp 9925 9928 12007
= 1507 0
imp 12009 89
imp 394 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 610 12015
imp 12016 89
imp 1506 12017
imp 12018 89
= 2935 935
imp 12020 89
imp 2933 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 2929 12026
imp 12027 89
imp 2925 12028
imp 12029 89
imp 12030 8182
imp 2923 12031
imp 4021 12032
imp 12019 12033
imp 5953 12034
= 7815 3283
imp 12036 89
all 12037
imp 12038 89
+ 3288 757
= 17 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12039 12045
imp 12046 89
imp 12047 89
imp 3279 12048
imp 12049 89
imp 12050 89
imp 466 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
= 8248 0
imp 12060 89
imp 6154 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 2230 12066
imp 12067 89
imp 8247 12068
imp 12069 89
= 3794 1416
imp 12071 89
imp 3259 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 3255 12077
imp 12078 89
imp 3792 12079
imp 12080 89
imp 1765 402
imp 12081 12082
imp 3308 12083
imp 3249 12084
imp 12070 12085
imp 12059 12086
all 12087
= 1415 3391
imp 12089 89
all 12090
imp 12091 89
+ 3396 902
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 3387 12101
imp 12102 89
imp 12103 89
imp 466 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
= 1589 3391
imp 12113 89
all 12114
imp 12115 89
+ 3396 359
= 17 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 12116 12122
imp 12123 89
imp 12124 89
imp 3387 12125
imp 12126 89
imp 12127 89
imp 466 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 11732
imp 1712 12137
imp 2521 12138
imp 12112 12139
all 12140
all 12141
= 2899 3493
imp 12143 89
all 12144
imp 12145 89
+ 3498 935
= 17 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 89
imp 3490 12155
imp 12156 89
imp 12157 89
imp 466 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
= 2935 0
imp 12167 89
imp 2933 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 2929 12173
imp 12174 89
imp 2925 12175
imp 12176 89
imp 7098 1768
imp 6342 12178
imp 12177 12179
imp 12166 12180
all 12181
all 12182
all 12183
= 3280 2818
imp 12185 89
all 12186
imp 12187 89
+ 2823 1416
= 17 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12188 12194
imp 12195 89
imp 12196 89
imp 2812 12197
imp 12198 89
imp 12199 89
imp 466 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
= 6277 0
imp 12209 89
imp 3259 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 3255 12215
imp 12216 89
imp 6275 12217
imp 12218 89
imp 3609 11283
imp 1712 12220
imp 12219 12221
imp 12208 12222
all 12223
all 12224
all 12225
all 12226
= 1415 3319
imp 12228 89
all 12229
imp 12230 89
+ 3324 902
= 17 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 89
imp 3315 12240
imp 12241 89
imp 12242 89
imp 466 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 3687 11321
imp 1712 12252
imp 2521 12253
imp 12251 12254
all 12255
all 12256
all 12257
all 12258
all 12259
imp 1827 11373
imp 1712 12261
imp 2521 12262
imp 1803 12263
all 12264
all 12265
all 12266
all 12267
all 12268
all 12269
spec 12270 750 3125
spec 12260 17 12271
spec 12227 5 12272
spec 12184 1 12273
spec 12142 359 12274
spec 12088 127 12275
spec 12035 112 12276
mp 1827 12277 3125
mp 11991 12278 3125
mp 1765 12279 3125
mp 1803 12280 3125
mp 11910 12281 3125
mp 1712 12282 3125
subst 1748 1 112 12283 3128
subst 8285 1 0 12008 12284
mp 1328 3125 12285
intro 12286
gen 12287
mp 3230 3232 12288
intro 12289
dne 12290
mp 268 3125 12291
intro 12292
gen 12293
mp 11977 11980 12294
intro 12295
dne 12296
mp 269 3125 12297
intro 12298
gen 12299
mp 11974 11975 12300
intro 12301
dne 12302
intro 12303
intro 12304
intro 12305
gen 12306
gen 12307
gen 12308
gen 12309
mp 2480 11961 12310
subst 1748 1 0 12311 3128
intro 12312
gen 12313
mp 2533 11960 12314
intro 12315
imp 269 1900
+ 10024 1
= 12318 0
imp 12319 89
imp 253 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 301 12325
imp 12326 89
imp 12317 12327
imp 12328 89
= 1070 0
imp 12330 89
imp 278 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 274 12336
imp 12337 89
imp 1069 12338
imp 12339 89
imp 12340 104
imp 11991 12341
= 147 0
imp 12343 89
imp 394 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 610 12349
imp 12350 89
imp 1329 12351
imp 12352 89
imp 12002 104
imp 12353 12354
all 12355
all 12342
all 12357
spec 1086 0 3125
spec 12358 5 12359
spec 12356 1 12360
spec 12342 0 12361
mp 2507 12362 3125
intro 6095
mp 12317 3125 12364
* 5 0
+ 12366 0
= 12367 0
imp 12368 89
imp 301 12369
imp 12370 89
spec 12323 0 3125
mp 301 3125 3125
+ 10024 0
= 12374 1
+ 0 0
add0 0
law 12377
= 12374 8993
mul0 5
law 12380
refl 12367
law 12382
subst 12379 12366 0 12381 12383
subst 12375 12376 0 12378 12384
mp 12368 12373 12385
intro 12386
mp 12371 12372 12387
intro 12388
intro 12389
mp 12326 12365 12390
intro 12391
mp 12329 12363 12392
intro 12393
gen 12394
gen 12395
mp 2510 12316 12396
intro 12397
+ 70 0
= 12399 0
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 301 12404
imp 12405 89
imp 301 12406
imp 12407 89
imp 12317 12408
imp 12409 89
= 1051 0
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 952 12415
imp 12416 89
imp 274 12417
imp 12418 89
imp 270 12419
imp 12420 89
= 314 0
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 253 12426
imp 12427 89
imp 274 12428
imp 12429 89
imp 1069 12430
imp 12431 89
imp 12432 104
imp 12421 12433
= 169 127
imp 12435 89
all 12436
imp 12437 89
+ 8900 17
= 12439 0
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 610 12446
imp 12447 89
imp 1329 12448
imp 12449 89
+ 8900 5
= 12451 0
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 278 12456
imp 12457 89
imp 610 12458
imp 12459 89
imp 6120 12460
imp 12461 89
imp 12462 104
imp 12450 12463
all 12464
all 12434
all 12466
spec 1067 0 3125
spec 12467 5 12468
spec 12465 1 12469
spec 12434 0 12470
mp 2493 12471 3125
spec 12401 0 3125
mp 12368 12473 12385
intro 12474
mp 12403 12373 12475
intro 12476
intro 12477
mp 12407 12365 12478
intro 12479
mp 12410 12472 12480
intro 12481
gen 12482
gen 12483
mp 2496 12398 12484
intro 12485
imp 2452 89
all 12487
imp 12488 89
spec 2168 450 3125
spec 12489 1 12490
= 254 359
imp 12492 89
imp 253 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 301 12498
imp 12499 89
imp 297 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
spec 309 17 3125
spec 12505 1 12506
imp 6197 1131
imp 9965 12508
imp 10549 12509
imp 9989 2464
imp 10573 12511
all 12512
imp 1838 2464
imp 1827 12514
all 12515
all 12516
imp 2412 1328
= 1477 1395
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 8070 12523
imp 12524 89
imp 12525 89
imp 11972 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 2230 12531
imp 2417 12532
imp 12533 89
imp 8247 12534
imp 12535 89
imp 12536 89
imp 12518 12537
imp 12538 89
= 8 757
imp 12540 89
all 12541
imp 12542 89
= 7815 1395
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 12543 12548
imp 12549 89
imp 12550 89
imp 2431 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 1451 12556
imp 2417 12557
imp 12558 89
imp 8271 12559
imp 12560 89
imp 12561 89
imp 2413 12562
imp 12563 89
imp 8326 2464
imp 1616 12565
all 12566
all 12567
all 12568
imp 12564 12569
imp 3021 12570
spec 2472 127 3125
spec 12571 112 12572
mp 2682 12573 3125
mp 12539 12574 3125
spec 12517 17 12575
spec 12513 5 12576
spec 12510 1 12577
mp 1616 12578 3125
mp 2463 12579 3125
mp 1765 12580 3125
imp 9965 7844
imp 10549 12582
imp 9989 2474
imp 10573 12584
all 12585
imp 1827 9178
all 12587
all 12588
imp 8326 2474
imp 1616 12590
all 12591
all 12592
all 12593
spec 12594 112 3125
spec 12589 17 12595
spec 12586 5 12596
spec 12583 1 12597
mp 1616 12598 3125
mp 2463 12599 3125
mp 1765 12600 3125
subst 1748 1 0 12601 3128
subst 2531 1 51 12581 12602
mp 10247 10256 12603
mp 89 3125 12604
intro 12605
gen 12606
mp 3230 3232 12607
intro 12608
dne 12609
mp 89 3125 12610
intro 12611
gen 12612
mp 10767 12507 12613
intro 12614
dne 12615
mp 89 3125 12616
intro 12617
gen 12618
mp 8162 8165 12619
intro 12620
dne 12621
mp 89 3125 12622
intro 12623
gen 12624
mp 12488 12491 12625
intro 12626
dne 12627
intro 12628
dne 12629
intro 12630
gen 12631
mp 2482 12486 12632
intro 12633
imp 552 402
imp 121 12635
spec 214 5 3125
spec 12636 51 12637
imp 1906 89
imp 2085 89
imp 12640 2128
spec 1999 51 3125
spec 12641 5 12642
= 1589 359
imp 12644 89
all 12645
imp 12646 89
spec 181 127 3125
+ 8394 1
= 12649 359
imp 12650 89
all 12651
imp 12652 89
= 1589 8394
imp 12654 89
all 12655
imp 12656 89
= 1477 8422
imp 12658 89
all 12659
imp 12660 89
+ 8422 1
= 12662 5
imp 12663 89
all 12664
imp 12665 89
imp 12666 8065
imp 12661 12667
= 7815 17
imp 12669 89
all 12670
imp 12671 89
imp 108 8057
imp 12672 12673
all 12674
spec 125 357 3125
spec 12675 8355 12676
spec 12668 127 12677
= 9075 1
+ 17 17
= 1 8394
= 8394 1
* 17 8936
* 112 8936
= 12684 1
+ 10485 10485
+ 10429 10429
= 12687 1
+ 17 10485
+ 112 10429
= 12690 113
refl 12689
law 12692
subst 12691 10485 17 10637 12693
+ 1 10429
= 12687 12695
refl 12686
law 12697
subst 12696 10485 17 10637 12698
subst 12688 12689 12680 12694 12699
* 112 219
+ 10429 313
= 12701 12702
* 127 8
+ 395 8900
= 12704 12705
all 12706
spec 74 17 3125
spec 12707 51 12708
spec 12703 51 12709
subst 12685 12686 12680 12700 12710
= 8394 313
refl 8355
law 12713
subst 12712 450 8936 8980 12714
subst 12682 12683 12680 12711 12715
subst 12681 8355 12680 12716 12714
* 8936 17
* 8936 112
= 12719 1
+ 3132 3132
+ 3130 3130
= 12722 1
+ 17 3132
+ 112 3130
= 12725 113
refl 12724
law 12727
subst 12726 3132 17 3133 12728
+ 1 3130
= 12722 12730
refl 12721
law 12732
subst 12731 3132 17 3133 12733
subst 12723 12724 12680 12729 12734
spec 9029 17 9035
subst 12720 12721 12680 12735 12736
= 9075 1209
refl 9056
law 12739
subst 12738 450 8936 8980 12740
subst 12679 12718 12680 12737 12741
subst 12679 12680 8355 12717 12742
subst 9093 9056 12680 12742 12740
subst 12682 12680 9056 12744 12716
imp 9576 1410
all 12746
all 12747
* 359 450
s 12749
+ 12750 1
= 12751 9585
imp 12752 89
all 12753
imp 12754 89
+ 9590 12749
= 17 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 89
imp 12748 12764
imp 12765 89
imp 12766 89
imp 466 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
= 358 357
imp 12776 89
all 12777
imp 12778 89
imp 2412 1446
imp 9213 12551
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 1451 12785
imp 2417 12786
imp 12787 89
imp 1447 12788
imp 12789 89
imp 12790 89
imp 12780 12791
imp 12792 89
= 1589 360
imp 12794 89
all 12795
imp 12796 89
imp 9614 1410
all 12798
all 12799
= 380 9623
imp 12801 89
all 12802
imp 12803 89
+ 9628 112
= 17 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 12804 12810
imp 12811 89
imp 12812 89
imp 12800 12813
imp 12814 89
imp 12815 89
imp 466 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 8065
imp 12797 12825
imp 12793 12826
imp 2417 12827
imp 2412 1445
= 8 902
imp 12830 89
all 12831
imp 12832 89
= 1415 1395
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12833 12838
imp 12839 89
imp 12840 89
imp 9269 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 2929 12846
imp 2417 12847
imp 12848 89
imp 2925 12849
imp 12850 89
imp 12851 89
imp 12829 12852
imp 12853 89
imp 2431 8057
imp 10929 12855
imp 12854 12856
imp 2417 12857
all 12858
imp 2412 268
imp 3250 268
imp 1588 2281
imp 12862 89
imp 12863 89
imp 466 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
= 8 935
imp 12873 89
all 12874
imp 12875 89
= 2899 1395
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12876 12881
imp 12882 89
imp 12883 89
imp 12872 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 3255 12889
imp 2417 12890
imp 12891 89
imp 12861 12892
imp 12893 89
imp 12894 89
imp 12860 12895
imp 12896 89
= 1415 5
imp 12898 89
all 12899
imp 12900 89
imp 2431 12901
imp 2321 12902
imp 12897 12903
imp 2417 12904
all 12905
all 12906
= 1589 1395
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 2296 12912
imp 12913 89
imp 12914 89
imp 12872 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 610 12920
imp 2417 12921
imp 12922 89
imp 1506 12923
imp 12924 89
imp 12925 89
imp 12860 12926
imp 12927 89
imp 2431 2325
imp 2321 12929
imp 12928 12930
imp 2417 12931
all 12932
all 12933
all 12934
spec 2349 450 3125
spec 12935 127 12936
spec 12907 112 12937
spec 12859 231 12938
spec 12828 8355 12939
mp 2417 12940 9307
mp 12539 12941 3125
spec 92 231 3125
mp 12779 12942 12943
= 8649 9623
imp 12945 89
all 12946
imp 12947 89
+ 9628 8394
= 17 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12948 12954
imp 12955 89
imp 12956 89
imp 12800 12957
imp 12958 89
imp 12959 89
imp 466 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 11972 12968
spec 8883 112 8884
spec 12969 17 12970
mp 1616 12971 3125
mp 12775 12944 12972
subst 8065 8355 9056 12745 12973
subst 8065 9056 8355 12743 12974
mp 12657 12678 12975
imp 1906 12653
imp 12653 1906
imp 12978 89
imp 12977 12979
all 9967
imp 12981 89
imp 552 12982
imp 12982 552
imp 12984 89
imp 12983 12985
imp 12986 89
imp 9965 12987
imp 610 12988
all 9991
imp 12990 89
imp 204 12991
imp 12991 204
imp 12993 89
imp 12992 12994
imp 12995 89
imp 9989 12996
imp 2230 12997
all 12998
all 10005
imp 13000 89
imp 204 13001
imp 13001 204
imp 13003 89
imp 13002 13004
imp 13005 89
imp 1838 13006
imp 274 13007
all 13008
all 13009
spec 2384 127 3125
spec 13010 17 13011
spec 12999 5 13012
spec 12989 450 13013
imp 11972 223
spec 8385 112 8387
spec 13015 17 13016
mp 1616 13017 3125
mp 274 13014 13018
mp 2463 13019 3125
mp 12977 3125 3125
intro 13021
intro 13022
mp 12980 13020 13023
intro 13024
dne 13025
mp 1906 13026 3125
mp 12653 12976 13027
mp 12647 12648 13028
intro 13029
mp 12639 12643 13030
mp 1899 12638 13031
= 10430 359
imp 13033 89
all 13034
imp 13035 89
imp 301 13036
imp 13036 301
imp 13038 89
imp 13037 13039
spec 12989 51 13013
mp 274 13041 13018
mp 2463 13042 3125
mp 13038 3125 3125
intro 13044
intro 13045
mp 13040 13043 13046
intro 13047
dne 13048
= 113 359
imp 13050 89
all 13051
imp 13052 89
= 10430 112
imp 13054 89
all 13055
imp 13056 89
= 10493 127
imp 13058 89
all 13059
imp 13060 89
= 10493 5
imp 13062 89
all 13063
imp 13064 89
imp 848 13065
imp 13061 13066
* 359 51
+ 13068 1
= 13069 17
imp 13070 89
all 13071
imp 13072 89
= 13069 5
imp 13074 89
all 13075
imp 13076 89
imp 108 13077
imp 13073 13078
all 13079
spec 125 10485 3125
spec 13080 17 13081
spec 13067 127 13082
= 10485 17
= 10429 1
imp 13085 13065
spec 110 10485 3125
spec 13086 17 13087
mp 13084 13088 10637
mp 13057 13083 13089
= 2244 359
imp 13091 89
all 13092
imp 13093 89
= 128 750
imp 13095 89
all 13096
imp 13097 89
= 8043 5
imp 13099 89
all 13100
imp 13101 89
imp 13102 848
imp 13098 13103
= 2244 17
imp 13105 89
all 13106
imp 13107 89
imp 108 11037
imp 13108 13109
all 13110
spec 125 17 3125
spec 13111 127 13112
spec 13104 127 13113
imp 11972 8070
imp 13094 13115
imp 12793 13116
imp 1451 13117
= 25 750
imp 13119 89
all 13120
imp 13121 89
imp 2431 12543
imp 13122 13123
imp 12854 13124
imp 2929 13125
all 13126
imp 2431 12833
imp 625 13128
imp 12897 13129
imp 3255 13130
all 13131
all 13132
imp 2431 614
imp 625 13134
imp 12928 13135
imp 610 13136
all 13137
all 13138
all 13139
spec 2406 450 3125
spec 13140 127 13141
spec 13133 112 13142
spec 13127 112 13143
spec 13118 17 13144
= 0 127
imp 13146 89
= 2 359
imp 13148 89
all 13149
imp 13150 89
spec 6089 127 6090
spec 97 127 3125
mp 13151 13152 13153
subst 191 0 127 3125 6095
mp 1446 3125 13155
intro 13156
mp 13147 13154 13157
mp 2230 13145 13158
mp 12539 13159 3125
mp 11033 13160 11070
mp 1616 13161 3125
mp 13053 13114 13162
= 127 127
imp 6761 13102
spec 110 127 3125
spec 13165 127 13166
refl 127
law 13168
mp 13164 13167 13169
mp 13094 13163 13170
mp 13053 13090 13171
mp 13036 13049 13172
mp 301 13032 13173
subst 9940 5 51 13174 3125
mp 2181 10426 13175
intro 13176
intro 13177
intro 13178
gen 13179
gen 13180
gen 13181
intro 13182
intro 13183
gen 13184
gen 13185
mp 2473 12634 13186
intro 13187
imp 2248 89
= 8043 51
imp 13190 89
all 13191
imp 13192 89
imp 13193 1328
= 1477 970
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 8070 13199
imp 13200 89
imp 13201 89
imp 9701 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 2230 13207
imp 9449 13208
imp 13209 89
imp 8247 13210
imp 13211 89
imp 13212 89
imp 13194 13213
imp 13214 89
= 113 127
imp 13216 89
all 13217
imp 13218 89
imp 1162 2265
all 13220
all 13221
imp 13222 1197
imp 13223 89
imp 13224 89
imp 466 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 2296
imp 13219 13234
imp 13215 13235
imp 2230 13236
imp 9449 13237
= 8048 51
imp 13239 89
all 13240
imp 13241 89
imp 13242 1446
imp 2563 9726
all 13244
all 13245
imp 13246 9202
imp 13247 89
imp 13248 89
imp 466 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
= 7815 1163
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 12543 13262
imp 13263 89
imp 13264 89
imp 13257 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 1451 13270
imp 9460 13271
imp 13272 89
imp 1447 13273
imp 13274 89
imp 13275 89
imp 13243 13276
imp 13277 89
= 25 359
imp 13279 89
all 13280
imp 13281 89
imp 9540 8070
imp 13282 13283
imp 13278 13284
imp 1451 13285
imp 9460 13286
all 13287
= 451 902
imp 13289 89
all 13290
imp 13291 89
= 8605 51
imp 13293 89
all 13294
imp 13295 89
imp 13296 268
imp 9796 2281
imp 13298 89
imp 13299 89
imp 466 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
= 1415 1251
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 12833 13313
imp 13314 89
imp 13315 89
imp 13308 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 2929 13321
imp 13292 13322
imp 13323 89
imp 6250 13324
imp 13325 89
imp 13326 89
imp 13297 13327
imp 13328 89
imp 895 9726
all 13330
all 13331
imp 13332 989
imp 13333 89
imp 13334 89
imp 466 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 12543
imp 625 13344
imp 13329 13345
imp 2929 13346
imp 13292 13347
all 13348
all 13349
= 451 935
imp 13351 89
all 13352
imp 13353 89
+ 935 1
= 13355 51
imp 13356 89
all 13357
imp 13358 89
imp 13359 268
* 5 2815
s 13361
+ 13362 1
= 13363 491
imp 13364 89
all 13365
imp 13366 89
+ 496 13361
= 127 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
imp 485 13375
imp 1585 13376
all 13377
all 13378
imp 13379 2281
imp 13380 89
imp 13381 89
imp 466 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
= 1589 2250
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 2296 13395
imp 13396 89
imp 13397 89
imp 13390 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 610 13403
imp 13354 13404
imp 13405 89
imp 1506 13406
imp 13407 89
imp 13408 89
imp 13360 13409
imp 13410 89
imp 895 9793
all 13412
all 13413
imp 13414 989
imp 13415 89
imp 13416 89
imp 466 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13425 614
imp 625 13426
imp 13411 13427
imp 610 13428
imp 13354 13429
all 13430
all 13431
all 13432
spec 2394 127 3125
spec 13433 112 13434
spec 13350 17 13435
spec 13288 5 13436
spec 13238 1 13437
imp 13102 89
imp 13439 6154
spec 355 127 3125
spec 13440 51 13441
mp 13189 13442 3125
mp 2243 13438 13443
mp 610 13444 3125
mp 2317 13445 3125
mp 625 13446 3125
mp 1280 13447 3125
mp 614 3125 13448
intro 13449
imp 470 1266
all 13451
all 13452
imp 13453 1119
imp 13454 89
imp 13455 89
imp 466 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 470 2265
all 13465
all 13466
imp 13467 1119
imp 13468 89
imp 13469 89
imp 466 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 1131
spec 1133 127 3125
spec 13479 1 13480
imp 749 2265
all 13482
all 13483
= 358 6934
imp 13485 89
all 13486
imp 13487 89
+ 6939 127
= 17 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13488 13494
imp 13495 89
imp 13496 89
imp 13484 13497
imp 13498 89
imp 13499 89
imp 466 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
= 25 0
imp 13509 89
all 13510
imp 13511 89
spec 2396 5 3125
imp 13193 191
imp 9540 13202
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 2230 13519
imp 9449 13520
imp 13521 89
imp 6150 13522
imp 13523 89
imp 13524 89
imp 13514 13525
imp 13526 89
imp 13527 191
imp 13193 13528
imp 13242 191
= 380 1163
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 552 13535
imp 13536 89
imp 13537 89
imp 13343 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 301 13543
imp 9460 13544
imp 13545 89
imp 297 13546
imp 13547 89
imp 13548 89
imp 13530 13549
imp 13550 89
imp 13551 191
imp 13242 13552
all 13553
spec 2401 127 3125
spec 13554 112 13555
spec 13529 17 13556
mp 2248 13557 3125
mp 2317 13558 3125
subst 121 17 0 13559 3125
mp 13512 13513 13560
subst 13508 5 0 13561 3125
mp 13464 13481 13562
subst 1748 1 51 13563 3128
subst 2296 51 1 13564 3125
mp 614 3125 13565
intro 13566
mp 13189 13450 13567
intro 13568
dne 13569
intro 13570
intro 13571
intro 13572
intro 13573
gen 13574
gen 13575
gen 13576
gen 13577
gen 13578
mp 2407 13188 13579
intro 13580
mp 1954 3125 3125
intro 13582
intro 13583
mp 1989 3125 13584
intro 13585
dne 13586
mp 1953 13587 3125
intro 13588
intro 13589
gen 13590
gen 13591
gen 13592
mp 2402 13581 13593
intro 13594
spec 213 0 6084
mp 2138 13596 3125
mp 97 13597 6092
intro 13598
gen 13599
mp 2397 13595 13600
intro 13601
imp 13527 13519
imp 2230 13603
imp 9449 13604
imp 13551 13543
imp 301 13606
imp 9460 13607
all 13608
spec 1995 127 3125
spec 13609 112 13610
spec 13605 17 13611
mp 2243 13612 3125
mp 610 13613 3125
mp 2317 13614 3125
= 128 17
imp 13616 89
all 13617
imp 13618 89
imp 108 848
imp 13619 13620
all 13621
spec 125 5 3125
spec 13622 1 13623
spec 123 127 13624
imp 13222 1233
imp 13626 89
imp 13627 89
imp 466 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
= 128 359
imp 13637 89
all 13638
imp 13639 89
imp 1585 9526
all 13641
all 13642
imp 13643 1605
imp 13644 89
imp 13645 89
imp 466 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 9701 121
imp 13654 13655
imp 13640 13656
imp 2929 13657
= 2244 750
imp 13659 89
all 13660
imp 13661 89
imp 2597 9726
all 13663
all 13664
= 358 2603
imp 13666 89
all 13667
imp 13668 89
+ 2608 127
= 17 13670
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13669 13675
imp 13676 89
imp 13677 89
imp 13665 13678
imp 13679 89
imp 13680 89
imp 466 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13257 108
imp 13689 13690
imp 13662 13691
imp 3255 13692
all 13693
= 8043 112
imp 13695 89
all 13696
imp 13697 89
imp 2563 9793
all 13699
all 13700
= 358 2568
imp 13702 89
all 13703
imp 13704 89
+ 2573 127
= 17 13706
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13705 13711
imp 13712 89
imp 13713 89
imp 13701 13714
imp 13715 89
imp 13716 89
imp 466 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 9822
imp 13698 13726
imp 3423 13727
all 13728
all 13729
imp 13379 2207
imp 13731 89
imp 13732 89
imp 466 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 1162 13376
all 13742
all 13743
imp 13744 1197
imp 13745 89
imp 13746 89
imp 466 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 108
imp 13741 13756
imp 132 13757
imp 3526 13758
all 13759
all 13760
all 13761
spec 2238 359 3125
spec 13762 17 13763
spec 13730 112 13764
spec 13694 5 13765
spec 13658 1 13766
spec 9545 359 9550
mp 1695 13768 9552
mp 9449 13769 3125
mp 1451 13767 13770
mp 13219 13771 3125
mp 13636 13772 3125
mp 2292 13773 3125
mp 108 13625 13774
mp 2296 13775 3125
intro 13776
mp 2300 3125 3125
intro 13778
intro 13779
mp 2302 3125 13780
intro 13781
dne 13782
mp 2300 13777 13783
intro 13784
mp 2296 3125 3125
intro 13786
intro 13787
mp 2302 3125 13788
intro 13789
dne 13790
mp 2296 13785 13791
intro 13792
mp 2303 3125 3125
intro 13794
intro 13795
mp 2305 3125 13796
intro 13797
dne 13798
mp 2303 13793 13799
intro 13800
mp 2292 3125 3125
intro 13802
intro 13803
mp 2305 3125 13804
intro 13805
dne 13806
mp 2292 13801 13807
intro 13808
mp 2306 13809 3125
mp 13282 3125 13810
intro 13811
gen 13812
mp 2308 13615 13813
intro 13814
dne 13815
intro 13816
intro 13817
intro 13818
intro 13819
intro 13820
gen 13821
gen 13822
gen 13823
gen 13824
gen 13825
mp 2395 13602 13826
intro 13827
all 282
imp 13829 89
= 1070 279
imp 13831 89
all 13832
imp 13833 89
= 147 385
imp 13835 89
all 13836
imp 13837 89
= 1507 5
imp 13839 89
all 13840
imp 13841 89
= 147 5
imp 13843 89
all 13844
imp 13845 89
imp 13842 13846
imp 13838 13847
+ 1289 1
= 13849 17
imp 13850 89
all 13851
imp 13852 89
= 13849 5
imp 13854 89
all 13855
imp 13856 89
imp 108 13857
imp 13853 13858
all 13859
spec 125 70 3125
spec 13860 69 13861
spec 13848 112 13862
= 113 112
imp 13864 89
all 13865
imp 13866 89
= 147 395
imp 13868 89
all 13869
imp 13870 89
imp 108 13871
imp 11033 13872
= 7855 6155
imp 13874 89
all 13875
imp 13876 89
imp 108 13877
imp 13094 13878
all 13879
= 3185 148
imp 13881 89
all 13882
imp 13883 89
imp 108 13884
imp 13698 13885
all 13886
all 13887
spec 157 17 3125
spec 13888 17 13889
spec 13880 1 13890
spec 13873 5 13891
spec 92 17 3125
mp 13867 13892 13893
mp 204 13894 3125
mp 13834 13863 13895
all 398
imp 13897 89
imp 10448 13898
imp 10511 89
all 13900
imp 13901 89
imp 301 13902
imp 13903 89
imp 297 13904
imp 13905 89
all 10509
imp 13907 89
imp 13906 13908
all 13909
spec 448 112 3125
spec 13910 17 13911
spec 13899 5 13912
mp 291 13913 3125
mp 13830 13896 13914
intro 13915
mp 2375 3125 13916
= 358 127
imp 13918 89
all 13919
imp 13920 89
spec 181 112 3125
= 358 148
imp 13923 89
all 13924
imp 13925 89
= 1589 146
imp 13927 89
all 13928
imp 13929 89
imp 13846 9217
imp 13930 13931
spec 10932 70 10933
spec 13932 112 13933
* 112 168
+ 13935 1
= 13936 148
imp 13937 89
all 13938
imp 13939 89
= 358 13935
imp 13941 89
all 13942
imp 13943 89
* 127 231
= 1589 13945
imp 13946 89
all 13947
imp 13948 89
+ 13945 1
= 13950 5
imp 13951 89
all 13952
imp 13953 89
imp 13954 9217
imp 13949 13955
spec 10932 2363 10933
spec 13956 70 13957
* 127 6
= 1589 13959
imp 13960 89
all 13961
imp 13962 89
imp 10448 13963
imp 610 13964
= 1477 2363
imp 13966 89
all 13967
imp 13968 89
imp 13906 13969
imp 301 13970
all 13971
spec 2371 112 3125
spec 13972 17 13973
spec 13965 5 13974
mp 274 13975 3125
mp 291 13976 3125
mp 13944 13958 13977
= 13950 395
imp 13979 89
all 13980
imp 13981 89
imp 9351 13982
imp 11033 13983
spec 13880 6 13890
spec 13984 1 13985
mp 13867 13986 13893
imp 204 89
spec 355 1 3125
spec 354 5 13989
mp 13988 13990 3125
mp 186 13987 13991
mp 13940 13978 13992
mp 13926 13934 13993
mp 2374 13994 3125
mp 13921 13922 13995
intro 13996
dne 13997
intro 13998
mp 2376 13917 13999
intro 14000
intro 14001
intro 14002
gen 14003
gen 14004
gen 14005
gen 14006
mp 2385 13828 14007
intro 14008
mp 302 3125 3125
intro 14010
intro 14011
mp 304 3125 14012
intro 14013
dne 14014
mp 301 14015 3125
+ 5 279
s 14017
+ 14018 1
= 14019 13935
imp 14020 89
all 14021
imp 14022 89
= 358 14018
imp 14024 89
all 14025
imp 14026 89
+ 17 385
s 14028
= 1589 14029
imp 14030 89
all 14031
imp 14032 89
+ 14029 1
= 14034 5
imp 14035 89
all 14036
imp 14037 89
imp 14038 9217
imp 14033 14039
+ 1 69
s 14041
spec 10932 14042 10933
spec 14040 2363 14043
= 231 14042
spec 10961 14042 10962
= 357 193
= 687 1
+ 1 2139
= 1 14017
= 14017 8
= 313 1209
spec 66 17 3125
spec 14052 5 14053
refl 14041
law 14055
subst 14051 69 2139 14054 14056
subst 14050 14041 14049 14057 14056
+ 2139 1
* 17 112
+ 14060 1
+ 1 14060
= 14061 14062
spec 15 2139 3125
spec 14063 1 14064
= 687 13
refl 254
law 14067
subst 14066 69 2139 14054 14068
subst 14048 14059 14049 14065 14069
subst 14048 14049 14041 14058 14070
= 1 687
subst 14072 254 112 3125 14068
subst 8285 254 14041 14071 14073
refl 231
law 14075
subst 14047 112 14041 14074 14076
mp 14045 14046 14077
mp 14027 14044 14078
+ 112 279
+ 14080 1
= 14081 13935
imp 14082 89
all 14083
imp 14084 89
= 14019 14080
imp 14086 89
all 14087
imp 14088 89
+ 127 385
= 14034 14090
imp 14091 89
all 14092
imp 14093 89
+ 14090 1
= 14095 5
imp 14096 89
all 14097
imp 14098 89
imp 14099 14038
imp 14094 14100
+ 112 1358
s 14102
+ 14103 1
= 14104 17
imp 14105 89
all 14106
imp 14107 89
= 14104 5
imp 14109 89
all 14110
imp 14111 89
imp 108 14112
imp 14108 14113
all 14114
+ 17 69
spec 125 14042 3125
spec 14115 14116 14117
spec 14101 2363 14118
= 280 279
imp 14120 89
all 14121
imp 14122 89
+ 127 5
= 14034 14124
imp 14125 89
all 14126
imp 14127 89
imp 13842 14128
imp 12438 14129
+ 112 17
s 14131
+ 14132 1
= 14133 717
imp 14134 89
all 14135
imp 14136 89
imp 108 14137
imp 384 14138
all 14139
spec 2361 1 3125
spec 2360 17 14141
spec 14140 69 14142
spec 14130 69 14143
mp 253 14144 3125
spec 92 69 3125
mp 14123 14145 14146
mp 14089 14119 14147
= 14116 2363
= 14080 1
imp 14150 14099
spec 110 14116 3125
spec 14151 2363 14152
+ 2139 17
= 1 13935
= 13935 1
* 17 8560
* 112 8599
= 14158 1
+ 17 2139
+ 1 112
= 113 14161
spec 15 17 3125
spec 14162 2139 14163
+ 10485 69
+ 10429 279
= 14166 1
= 14080 113
refl 14116
law 14169
subst 14168 69 2139 14054 14170
+ 1 279
= 14166 14172
refl 14165
law 14174
subst 14173 10485 17 10637 14175
subst 14167 14116 14160 14171 14176
spec 12703 5 12709
subst 14159 14165 14160 14177 14178
subst 14159 14160 14154 14164 14179
= 13935 313
refl 2363
law 14182
subst 14181 6 8560 8638 14183
subst 14156 14157 14154 14180 14184
subst 14155 2363 14154 14185 14183
subst 14150 14160 14154 14164 14171
subst 14150 14154 2363 14186 14187
mp 14149 14153 14188
mp 14085 14148 14189
mp 14023 14079 14190
intro 14191
mp 255 3125 3125
intro 14193
intro 14194
mp 257 3125 14195
intro 14196
dne 14197
mp 255 14192 14198
intro 14199
mp 253 3125 3125
intro 14201
intro 14202
mp 257 3125 14203
intro 14204
dne 14205
mp 253 14200 14206
intro 14207
mp 258 14208 3125
mp 13944 3125 14209
intro 14210
gen 14211
mp 260 14016 14212
intro 14213
dne 14214
intro 14215
intro 14216
gen 14217
gen 14218
gen 14219
mp 2372 14009 14220
intro 14221
+ 357 17
+ 14223 1
= 14224 135
imp 14225 89
all 14226
imp 14227 89
= 2352 14223
imp 14229 89
all 14230
imp 14231 89
+ 359 112
s 14233
+ 14234 1
+ 360 112
= 14235 14236
imp 14237 89
all 14238
imp 14239 89
+ 14236 1
= 14241 5
imp 14242 89
all 14243
imp 14244 89
= 14235 5
imp 14246 89
all 14247
imp 14248 89
imp 14245 14249
imp 14240 14250
+ 1293 1
= 14252 17
imp 14253 89
all 14254
imp 14255 89
= 14252 5
imp 14257 89
all 14258
imp 14259 89
imp 108 14260
imp 14256 14261
all 14262
+ 231 5
s 135
spec 125 14265 3125
spec 14263 14264 14266
spec 14251 25 14267
= 14265 14264
= 2351 1
imp 14270 14249
spec 110 14265 3125
spec 14271 14264 14272
= 1 14223
s 128
= 358 14275
spec 11 112 3125
spec 14276 5 14277
refl 14264
law 14279
subst 14274 14264 14265 14278 14280
mp 14269 14273 14281
mp 14232 14268 14282
= 14241 14124
imp 14284 89
all 14285
imp 14286 89
imp 121 14287
imp 9160 14288
+ 1001 17
+ 14290 1
= 14291 717
imp 14292 89
all 14293
imp 14294 89
imp 108 14295
imp 2770 14296
all 14297
+ 8537 1
= 14299 135
imp 14300 89
all 14301
imp 14302 89
imp 108 14303
imp 9169 14304
all 14305
all 14306
spec 144 231 3125
spec 14307 17 14308
spec 14298 5 14309
spec 14289 1 14310
mp 430 14311 3125
mp 108 14312 3125
mp 14228 14283 14313
intro 14314
intro 14315
gen 14316
gen 14317
gen 14318
gen 14319
mp 2362 14222 14320
intro 14321
imp 614 89
spec 354 112 13989
= 380 112
imp 14325 89
all 14326
imp 14327 89
spec 181 17 3125
imp 121 2325
imp 430 14330
= 1589 17
imp 14332 89
all 14333
imp 14334 89
imp 108 9217
imp 14335 14336
all 14337
spec 125 168 3125
spec 14338 5 14339
spec 14331 17 14340
mp 2321 14341 3125
imp 2296 13219
imp 13233 14343
imp 13215 14344
imp 9449 14345
imp 8070 13282
imp 9540 14347
imp 13278 14348
imp 9460 14349
all 14350
imp 12543 625
imp 13343 14352
imp 13329 14353
imp 13292 14354
all 14355
all 14356
imp 13425 2336
imp 13411 14358
imp 13354 14359
all 14360
all 14361
all 14362
spec 2343 127 3125
spec 14363 112 14364
spec 14357 17 14365
spec 14351 5 14366
spec 14346 1 14367
mp 2243 14368 3125
mp 2317 14369 3125
mp 1280 14370 3125
mp 614 14371 3125
mp 625 14342 14372
mp 14328 14329 14373
intro 14374
mp 14323 14324 14375
intro 14376
intro 14377
intro 14378
intro 14379
gen 14380
gen 14381
gen 14382
gen 14383
gen 14384
mp 2350 14322 14385
intro 14386
imp 2321 89
imp 2325 89
imp 14389 614
spec 1999 17 3125
spec 14390 5 14391
spec 10932 1 10933
spec 14337 112 14393
imp 13233 9217
imp 430 14395
imp 13215 14396
imp 2230 14397
imp 9449 14398
imp 9540 8065
imp 14335 14400
imp 13278 14401
imp 1451 14402
imp 9460 14403
all 14404
imp 13343 8057
imp 2321 14406
imp 13329 14407
imp 2929 14408
imp 13292 14409
all 14410
all 14411
imp 13425 2325
imp 2321 14413
imp 13411 14414
imp 610 14415
imp 13354 14416
all 14417
all 14418
all 14419
spec 2334 127 3125
spec 14420 112 14421
spec 14412 17 14422
spec 14405 5 14423
spec 14399 1 14424
mp 2243 14425 3125
spec 9548 1 9549
spec 9547 112 14427
imp 13233 223
spec 9542 5 9555
spec 14429 1 14430
mp 1280 14431 3125
mp 223 14428 14432
mp 614 14433 3125
mp 610 14426 14434
mp 2317 14435 3125
mp 2321 14436 3125
mp 1280 14437 3125
mp 2325 14394 14438
mp 614 14439 3125
mp 13921 13922 14440
intro 14441
mp 14388 14392 14442
intro 14443
intro 14444
intro 14445
intro 14446
gen 14447
gen 14448
gen 14449
gen 14450
gen 14451
mp 2344 14387 14452
intro 14453
+ 1088 1
= 14455 17
imp 14456 89
all 14457
imp 14458 89
* 17 757
= 1477 14460
imp 14461 89
all 14462
imp 14463 89
+ 14460 1
= 14465 5
imp 14466 89
all 14467
imp 14468 89
imp 14469 8065
imp 14464 14470
spec 12675 8909 12676
spec 14471 5 14472
mp 2300 14473 3125
imp 9576 2265
all 14475
all 14476
= 9838 9585
imp 14478 89
all 14479
imp 14480 89
+ 9590 9836
= 17 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14481 14487
imp 14488 89
imp 14489 89
imp 14477 14490
imp 14491 89
imp 14492 89
imp 466 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 9614 9526
all 14502
all 14503
* 127 935
s 14505
+ 14506 1
= 14507 9623
imp 14508 89
all 14509
imp 14510 89
+ 9628 14505
= 17 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14511 14517
imp 14518 89
imp 14519 89
imp 14504 14520
imp 14521 89
imp 14522 89
imp 466 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 13643 2281
imp 14532 89
imp 14533 89
imp 466 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 14469
imp 14531 14543
imp 9160 14544
imp 2929 14545
imp 9656 9726
all 14547
all 14548
imp 14549 9676
imp 14550 89
imp 14551 89
imp 466 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 13665 9498
imp 14561 89
imp 14562 89
imp 466 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14571 108
imp 14560 14572
imp 2770 14573
imp 3255 14574
all 14575
imp 9710 9793
all 14577
all 14578
imp 14579 9746
imp 14580 89
imp 14581 89
imp 466 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 9822
imp 9169 14591
imp 3423 14592
all 14593
all 14594
spec 13762 231 13763
spec 14595 17 14596
spec 14576 8909 14597
spec 14546 5 14598
mp 1451 14599 13770
mp 430 14600 3125
= 9869 9623
imp 14602 89
all 14603
imp 14604 89
+ 9628 9867
= 17 14606
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14605 14611
imp 14612 89
imp 14613 89
imp 14504 14614
imp 14615 89
imp 14616 89
imp 466 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 9701 14625
imp 1005 9726
all 14627
all 14628
* 112 1416
s 14630
+ 14631 1
= 14632 1014
imp 14633 89
all 14634
imp 14635 89
+ 1019 14630
= 17 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14636 14642
imp 14643 89
imp 14644 89
imp 14629 14645
imp 14646 89
imp 14647 89
imp 466 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 13343 14656
all 14657
spec 1042 359 3125
spec 14658 112 14659
spec 14626 1 14660
mp 2292 14661 3125
mp 14501 14601 14662
mp 13636 14663 3125
mp 14459 14474 14664
intro 14665
mp 2300 14666 13783
intro 14667
mp 2296 14668 13791
intro 14669
mp 2303 14670 13799
intro 14671
mp 2292 14672 13807
intro 14673
mp 2306 14674 3125
mp 14335 3125 14675
intro 14676
gen 14677
mp 2308 13615 14678
intro 14679
dne 14680
intro 14681
intro 14682
intro 14683
intro 14684
intro 14685
gen 14686
gen 14687
gen 14688
gen 14689
gen 14690
mp 2335 14454 14691
intro 14692
= 313 5
imp 14694 89
all 14695
imp 14696 89
imp 192 121
imp 14697 14698
spec 2190 5 3125
spec 14699 1 14700
= 2244 127
imp 14702 89
all 14703
imp 14704 89
imp 9485 2617
imp 14706 89
imp 14707 89
imp 466 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 2292 14697
imp 14716 14717
imp 14705 14718
imp 2563 9526
all 14720
all 14721
imp 14722 13714
imp 14723 89
imp 14724 89
imp 466 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 9701 2187
imp 14733 14734
imp 8047 14735
all 14736
= 8048 112
imp 14738 89
all 14739
imp 14740 89
imp 1473 9726
all 14742
all 14743
imp 14744 10588
imp 14745 89
imp 14746 89
imp 466 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
imp 9771 2187
imp 14755 14756
imp 14741 14757
all 14758
all 14759
imp 9821 2187
imp 9807 14761
imp 132 14762
all 14763
all 14764
all 14765
spec 2225 127 3125
spec 14766 112 14767
spec 14760 17 14768
spec 14737 5 14769
spec 14719 1 14770
mp 132 14771 3125
mp 2218 14772 3125
mp 2023 14773 3125
mp 2187 14701 14774
spec 10252 1 10253
imp 2292 223
mp 2230 9543 3125
spec 9542 17 14778
spec 14777 1 14779
mp 2023 14780 3125
mp 223 14776 14781
mp 2531 14782 6105
intro 14783
mp 192 14775 14784
intro 14785
intro 14786
intro 14787
intro 14788
gen 14789
gen 14790
gen 14791
gen 14792
gen 14793
mp 2239 14693 14794
intro 14795
imp 9540 89
all 14797
imp 13343 89
all 14799
imp 14800 89
spec 1047 359 3125
spec 14801 1 14802
= 8900 112
imp 14804 89
all 14805
imp 14806 89
= 8908 5
imp 14808 89
all 14809
imp 14810 89
imp 9690 2617
imp 14812 89
imp 14813 89
imp 466 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
s 9413
+ 14823 1
= 14824 2603
imp 14825 89
all 14826
imp 14827 89
+ 2608 9413
= 17 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14828 14834
imp 14835 89
imp 14836 89
imp 9690 14837
imp 14838 89
imp 14839 89
imp 466 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
s 2963
+ 14849 1
= 14850 2568
imp 14851 89
all 14852
imp 14853 89
+ 2573 2963
= 17 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14862 89
imp 13246 14863
imp 14864 89
imp 14865 89
imp 466 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
= 395 1
imp 13257 14875
imp 14874 14876
imp 1473 9793
all 14878
all 14879
imp 14880 10588
imp 14881 89
imp 14882 89
imp 466 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14880 9258
imp 14892 89
imp 14893 89
imp 466 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14902 104
imp 14891 14903
all 14904
imp 13744 1233
imp 14906 89
imp 14907 89
imp 466 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 13755 104
imp 14916 14917
all 14918
all 14919
spec 1249 750 3125
spec 14920 127 14921
spec 14905 313 14922
spec 14877 17 14923
imp 749 9726
all 14925
all 14926
= 14850 6934
imp 14928 89
all 14929
imp 14930 89
+ 6939 2963
= 17 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
imp 14939 89
imp 14927 14940
imp 14941 89
imp 14942 89
imp 466 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
+ 1469 757
= 169 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 9726
all 14957
all 14958
s 6251
+ 14960 1
+ 935 359
s 14962
* 14963 5
s 14964
= 14961 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 6251
= 17 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
imp 14978 89
imp 14959 14979
imp 14980 89
imp 14981 89
imp 466 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 9771 14990
+ 1390 750
= 169 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 9793
all 14997
all 14998
+ 1416 127
s 15000
* 15001 5
s 15002
= 8719 15003
imp 15004 89
all 15005
imp 15006 89
* 1 15003
+ 15008 8717
= 17 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15007 15014
imp 15015 89
imp 15016 89
imp 14999 15017
imp 15018 89
imp 15019 89
imp 466 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 13425 15028
all 15029
imp 14722 2582
imp 15031 89
imp 15032 89
imp 466 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 14744 9258
imp 15042 89
imp 15043 89
imp 466 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 895 13376
all 15053
all 15054
imp 15055 989
imp 15056 89
imp 15057 89
imp 466 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 8754 13376
all 15067
all 15068
= 1291 8763
imp 15070 89
all 15071
imp 15072 89
+ 8768 1289
= 17 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
imp 15081 89
imp 15069 15082
imp 15083 89
imp 15084 89
imp 466 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15066 15093
all 15094
all 15095
imp 15052 15096
* 5 1639
s 15098
+ 15099 1
= 15100 491
imp 15101 89
all 15102
imp 15103 89
+ 496 15098
= 127 15105
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 15104 15110
imp 15111 89
imp 485 15112
imp 895 15113
all 15114
all 15115
imp 15116 989
imp 15117 89
imp 15118 89
imp 466 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 1285 15113
all 15128
all 15129
imp 15130 1309
imp 15131 89
imp 15132 89
imp 466 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15127 15141
all 15142
all 15143
imp 13425 15144
all 15145
spec 1326 750 3125
spec 15146 359 15147
spec 15097 112 15148
mp 15041 15149 3125
spec 15030 5 15150
spec 14991 1 15151
mp 9540 15152 3125
subst 14951 717 127 3125 15153
mp 14848 14924 15154
mp 14822 15155 3125
= 313 313
= 8900 395
imp 15158 89
spec 15159 1 3125
refl 313
law 15161
mp 15157 15160 15162
intro 15163
subst 14811 313 17 15156 15164
mp 14807 3125 15165
intro 15166
gen 15167
mp 14798 14803 15168
intro 15169
dne 15170
mp 533 3125 15171
intro 15172
gen 15173
mp 131 3125 15174
intro 15175
dne 15176
intro 15177
intro 15178
intro 15179
gen 15180
gen 15181
gen 15182
gen 15183
gen 15184
mp 2226 14796 15185
intro 15186
all 1342
imp 15188 89
= 113 148
imp 15190 89
all 15191
imp 15192 89
= 128 146
imp 15194 89
all 15195
imp 15196 89
imp 13846 848
imp 15197 15198
spec 13111 70 13112
spec 15199 5 15200
= 128 395
imp 15202 89
all 15203
imp 15204 89
imp 223 15205
spec 547 17 3125
spec 15206 1 15207
mp 223 15208 6099
mp 15193 15201 15209
= 148 1
imp 15211 13846
spec 110 70 3125
spec 15212 5 15213
mp 2184 15214 3125
mp 15189 15210 15215
intro 15216
= 148 313
refl 70
law 15219
subst 15218 1 0 3125 15220
subst 15211 10024 0 10066 15221
= 1 148
subst 15223 70 5 3125 15220
subst 402 70 0 15222 15224
mp 269 3125 15225
intro 15226
mp 192 15217 15227
mp 117 3125 15228
intro 15229
gen 15230
mp 2186 3125 15231
intro 15232
dne 15233
intro 15234
intro 15235
gen 15236
gen 15237
mp 2191 15187 15238
intro 15239
= 51 51
imp 1689 15241
+ 1700 51
= 15243 51
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 2417 15248
imp 15249 89
imp 1695 15250
imp 15251 89
imp 15242 15252
imp 15253 89
imp 1689 2537
= 2664 51
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 2663 15260
imp 15261 89
imp 1695 15262
imp 15263 89
imp 15255 15264
imp 15265 89
imp 2181 104
imp 15266 15267
all 15268
imp 268 2537
= 1051 51
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 952 15275
imp 15276 89
imp 274 15277
imp 15278 89
imp 15270 15279
imp 15280 89
imp 268 1131
= 314 51
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 253 15287
imp 15288 89
imp 274 15289
imp 15290 89
imp 15282 15291
imp 15292 89
imp 15293 104
imp 15281 15294
all 15295
all 15296
spec 1067 51 3125
spec 15297 450 15298
spec 15269 1 15299
spec 15268 51 15300
mp 2181 15301 3125
* 450 0
+ 15303 51
= 15304 51
imp 15305 89
imp 2417 15306
imp 15307 89
+ 15303 1
= 15309 51
imp 15310 89
imp 1753 15311
imp 15312 89
imp 15313 2181
= 9049 51
imp 15315 89
imp 1753 15316
imp 15317 89
imp 15318 2181
all 15319
= 254 51
imp 15321 89
imp 253 15322
imp 15323 89
imp 15324 15293
all 15325
all 15326
spec 329 51 3125
spec 15327 450 15328
spec 15320 0 15329
spec 15314 51 15330
= 451 6
imp 15332 89
all 15333
imp 15334 89
imp 223 15335
spec 175 51 3125
spec 15336 51 15337
spec 92 51 3125
mp 10251 15338 15339
mp 2417 3125 15340
= 15304 1
+ 0 51
spec 3 51 3125
+ 1 51
= 15304 15345
= 15303 1
* 8936 0
mul0 8936
law 15349
* 1 0
= 15303 15351
refl 15303
law 15353
subst 15352 450 8936 8980 15354
subst 15347 15348 0 15350 15355
refl 15304
law 15357
subst 15346 15303 0 15356 15358
subst 15342 15343 51 15344 15359
mp 15305 15341 15360
intro 15361
mp 15308 15331 15362
mp 15254 15302 15363
intro 15364
gen 15365
mp 2183 15240 15366
intro 15367
imp 1899 89
spec 198 1 3125
mp 192 15370 3125
imp 2008 191
imp 1280 2031
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 274 15377
imp 2004 15378
imp 15379 89
imp 1069 15380
imp 15381 89
imp 15382 89
imp 15372 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 2248 191
imp 895 2265
all 15390
all 15391
imp 15392 989
imp 15393 89
imp 15394 89
imp 466 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
= 380 1088
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 552 15408
imp 15409 89
imp 15410 89
imp 15403 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 301 15416
imp 2243 15417
imp 15418 89
imp 297 15419
imp 15420 89
imp 15421 89
imp 15389 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
subst 331 5 193 3125 10205
= 2097 1088
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 2095 15433
imp 15434 89
imp 15435 89
imp 15403 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 2091 15441
imp 2243 15442
imp 15443 89
imp 2087 15444
imp 15445 89
imp 15446 89
imp 15389 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
spec 2123 17 3125
imp 1953 89
imp 848 89
imp 15455 278
spec 355 17 3125
spec 15456 51 15457
mp 15454 15458 3125
mp 1949 15453 15459
spec 15452 1 15460
subst 15427 193 5 15428 15461
mp 15388 3125 15462
intro 15463
gen 15464
mp 196 15371 15465
intro 15466
dne 15467
mp 2167 3125 15468
intro 15469
spec 2165 0 3125
imp 1953 1900
imp 470 1178
all 15473
all 15474
imp 15475 1119
imp 15476 89
imp 15477 89
imp 466 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15486 2063
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 223 15491
imp 1949 15492
imp 15493 89
imp 1902 15494
imp 15495 89
imp 15496 89
imp 15472 15497
imp 15498 89
spec 2160 5 3125
subst 15499 0 1 6105 15500
mp 1942 15471 15501
intro 15502
mp 2167 3125 15503
intro 15504
mp 192 15470 15505
intro 15506
dne 15507
mp 2167 3125 15508
intro 15509
imp 1953 15499
spec 2163 5 3125
spec 15511 1 15512
mp 1899 15513 3125
mp 1942 15471 15514
intro 15515
mp 2167 3125 15516
intro 15517
mp 15369 15510 15518
intro 15519
dne 15520
gen 15521
gen 15522
mp 2169 15368 15523
intro 15524
mp 1901 3125 12364
mp 1902 3125 12364
spec 181 51 3125
imp 121 2085
imp 1949 15529
imp 108 2085
imp 1906 15531
all 15532
spec 125 450 3125
spec 15533 5 15534
spec 15530 51 15535
mp 1906 15536 3125
mp 1899 15537 3125
mp 2412 15528 15538
intro 15539
dne 15540
intro 15541
intro 15542
mp 1936 15527 15543
intro 15544
mp 1939 15526 15545
intro 15546
intro 15547
gen 15548
gen 15549
mp 2164 15525 15550
intro 15551
mp 2129 3125 12364
mp 2130 3125 12364
spec 181 0 3125
= 2 0
imp 15556 89
all 15557
imp 15558 89
imp 97 223
imp 2134 15560
spec 9548 0 9549
spec 15561 0 15562
mp 2134 15563 3125
spec 92 0 3125
mp 15559 15564 15565
mp 2134 15555 15566
intro 15567
dne 15568
intro 15569
intro 15570
mp 2154 15554 15571
intro 15572
mp 2157 15553 15573
intro 15574
gen 15575
mp 2161 15552 15576
intro 15577
s 6
= 15579 0
imp 15580 191
= 219 489
imp 15582 89
all 15583
imp 15584 89
= 8 2096
imp 15586 89
all 15587
imp 15588 89
s 2096
+ 15590 1
= 15591 1969
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
imp 15598 89
imp 1968 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15585 15604
imp 1949 15605
imp 15606 89
imp 15581 15607
imp 15608 89
imp 15609 89
imp 1954 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
imp 2121 15615
all 15616
imp 1899 191
imp 10427 191
= 451 1921
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 2128 15624
imp 15625 89
imp 15626 89
imp 1000 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 10251 15632
imp 1906 15633
imp 15634 89
imp 15619 15635
imp 15636 89
imp 15637 89
imp 15618 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
ind 2121
imp 10427 1900
= 451 2139
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 2128 15650
imp 15651 89
imp 15652 89
imp 1130 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 10251 15658
imp 2085 15659
imp 15660 89
imp 15645 15661
imp 15662 89
imp 15663 89
imp 2129 15664
imp 15665 89
spec 15641 0 3125
spec 1944 1 3125
spec 1943 51 15668
mp 2085 15669 3125
mp 15666 15667 15670
intro 15671
mp 15643 15644 15672
= 489 0
imp 15674 191
= 219 2096
imp 15676 89
all 15677
imp 15678 89
= 8 1012
imp 15680 89
all 15681
imp 15682 89
s 1012
+ 15684 1
= 15685 486
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
imp 15692 89
imp 1280 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15679 15698
imp 2004 15699
imp 15700 89
imp 15675 15701
imp 15702 89
imp 15703 89
imp 15372 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
= 219 231
imp 15710 89
all 15711
imp 15712 89
= 168 0
imp 15714 191
= 8 357
imp 15716 89
all 15717
imp 15718 89
+ 1012 1
= 15720 486
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 15719 15725
imp 15726 89
imp 15727 89
imp 1280 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 15713 15733
imp 2004 15734
imp 15735 89
imp 15715 15736
imp 15737 89
imp 15738 89
imp 15372 15739
imp 15740 89
imp 15741 15733
imp 15713 15742
imp 2004 15743
imp 15424 15416
imp 301 15745
imp 2243 15746
all 15747
spec 1995 17 3125
spec 15748 6 15749
spec 15744 1 15750
mp 1949 15751 3125
spec 229 5 3125
mp 2091 15752 15753
mp 2118 15754 3125
= 2096 0
imp 15756 191
= 219 1012
imp 15758 89
all 15759
imp 15760 89
= 8 8681
imp 15762 89
all 15763
imp 15764 89
s 8681
+ 15766 1
= 15767 1088
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15765 15772
imp 15773 89
imp 15774 89
imp 15403 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15761 15780
imp 2243 15781
imp 15782 89
imp 15757 15783
imp 15784 89
imp 15785 89
imp 15389 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 2008 2086
imp 15674 2086
imp 8677 1266
all 15794
all 15795
imp 15796 8697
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
imp 15807 15693
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15679 15812
imp 2004 15813
imp 15814 89
imp 15793 15815
imp 15816 89
imp 15817 89
imp 15792 15818
imp 15819 89
spec 15789 6 3125
imp 2248 15714
imp 191 15714
= 380 9585
imp 15824 89
all 15825
imp 15826 89
+ 9590 112
= 17 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15827 15833
imp 15834 89
imp 15835 89
imp 14477 15836
imp 15837 89
imp 15838 89
imp 466 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
= 169 1088
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 204 15852
imp 15853 89
imp 15854 89
imp 15847 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 223 15860
imp 2243 15861
imp 15862 89
imp 15823 15863
imp 15864 89
imp 15865 89
imp 15822 15866
imp 15867 89
+ 1969 1
= 15869 2096
imp 15870 89
all 15871
imp 15872 89
= 8 9328
imp 15874 89
all 15875
imp 15876 89
= 1969 1
imp 15877 15878
imp 9333 15879
spec 214 1209 3125
spec 15880 489 15881
= 15685 5
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15887 15683
spec 1999 489 3125
spec 15888 1209 15889
mp 15596 15890 3125
mp 15873 15882 15891
mp 2101 15892 3125
imp 1005 1178
all 15894
all 15895
s 9338
+ 15897 1
= 15898 1014
imp 15899 89
all 15900
imp 15901 89
+ 1019 9338
= 17 15903
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15902 15908
imp 15909 89
imp 15910 89
imp 15896 15911
imp 15912 89
imp 15913 89
imp 466 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 15807 15868
imp 2243 15923
imp 13193 269
imp 1162 9526
all 15926
all 15927
imp 15928 1197
imp 15929 89
imp 15930 89
imp 466 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
= 169 970
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 204 15944
imp 15945 89
imp 15946 89
imp 15939 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 223 15952
imp 9449 15953
imp 15954 89
imp 2055 15955
imp 15956 89
imp 15957 89
imp 15925 15958
imp 15959 89
imp 15403 15960
imp 9449 15961
all 15962
spec 2080 112 3125
spec 15963 6 15964
spec 15924 1209 15965
mp 2004 15966 3125
* 112 757
s 15968
+ 15969 1
= 15970 8683
imp 15971 89
all 15972
imp 15973 89
+ 8688 15968
= 17 15975
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 15974 15980
imp 15981 89
imp 15982 89
imp 15796 15983
imp 15984 89
imp 15985 89
imp 466 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
imp 2023 15994
imp 1005 2265
all 15996
all 15997
= 9838 1014
imp 15999 89
all 16000
imp 16001 89
+ 1019 9836
= 17 16003
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
imp 16002 16008
imp 16009 89
imp 16010 89
imp 15998 16011
imp 16012 89
imp 16013 89
imp 466 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 15403 16022
all 16023
spec 1042 112 3125
spec 16024 5 16025
spec 15995 1 16026
mp 1968 16027 3125
mp 15922 15967 16028
subst 15868 1209 489 15893 16029
mp 15820 15821 16030
intro 16031
mp 15791 3125 16032
intro 16033
imp 15674 269
imp 2023 15693
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 15679 16040
imp 2004 16041
imp 16042 89
imp 16035 16043
imp 16044 89
imp 16045 89
imp 2009 16046
imp 16047 89
spec 15789 5 3125
imp 15756 268
imp 2292 15775
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 15761 16055
imp 2243 16056
imp 16057 89
imp 16050 16058
imp 16059 89
imp 16060 89
imp 2249 16061
imp 16062 89
imp 15689 16063
imp 15683 16064
imp 2023 16065
imp 15761 16066
imp 2243 16067
= 219 8681
imp 16069 89
all 16070
imp 16071 89
= 1012 0
imp 16073 269
= 8 9583
imp 16075 89
all 16076
imp 16077 89
s 9583
+ 16079 1
= 16080 970
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16078 16085
imp 16086 89
imp 16087 89
imp 15939 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16072 16093
imp 9449 16094
imp 16095 89
imp 16074 16096
imp 16097 89
imp 16098 89
imp 15925 16099
imp 16100 89
imp 15771 16101
imp 15765 16102
imp 15403 16103
imp 16072 16104
imp 9449 16105
all 16106
= 380 970
imp 16108 89
all 16109
imp 16110 89
imp 13242 269
= 358 1163
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 614 16117
imp 16118 89
imp 16119 89
imp 9771 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
imp 274 16125
imp 9460 16126
imp 16127 89
imp 270 16128
imp 16129 89
imp 16130 89
imp 16112 16131
imp 16132 89
imp 16111 16133
imp 552 16134
imp 9540 16135
imp 274 16136
imp 9460 16137
all 16138
all 16139
spec 2052 112 3125
spec 16140 489 16141
spec 16107 5 16142
spec 16068 1 16143
mp 2004 16144 3125
spec 229 168 3125
mp 15679 16145 16146
mp 1968 16147 3125
= 380 2096
imp 16149 89
all 16150
imp 16151 89
= 25 357
imp 16153 89
all 16154
imp 16155 89
imp 2325 108
imp 16156 16157
spec 125 1 3125
spec 124 168 16159
spec 16158 489 16160
mp 2095 16161 3125
spec 102 168 3125
mp 16152 16162 16163
mp 15589 16148 16164
mp 15595 16165 3125
mp 16048 16049 16166
intro 16167
mp 15791 3125 16168
intro 16169
mp 15596 16034 16170
intro 16171
dne 16172
intro 16173
mp 2101 3125 3125
intro 16175
intro 16176
mp 2103 3125 16177
intro 16178
dne 16179
mp 2101 16174 16180
intro 16181
mp 2095 3125 3125
intro 16183
intro 16184
mp 2103 3125 16185
intro 16186
dne 16187
mp 2095 16182 16188
intro 16189
mp 2104 3125 3125
intro 16191
intro 16192
mp 2106 3125 16193
intro 16194
dne 16195
mp 2104 16190 16196
intro 16197
mp 1968 3125 3125
intro 16199
intro 16200
mp 2106 3125 16201
intro 16202
dne 16203
mp 1968 16198 16204
intro 16205
mp 2107 16206 3125
mp 15791 3125 16207
intro 16208
gen 16209
mp 2109 15755 16210
intro 16211
dne 16212
mp 15709 3125 16213
intro 16214
gen 16215
mp 2120 3125 16216
intro 16217
dne 16218
intro 16219
gen 16220
mp 15617 15673 16221
intro 16222
gen 16223
mp 2124 15578 16224
intro 16225
= 7 1921
imp 16227 89
all 16228
imp 16229 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 16233 89
imp 16234 89
imp 466 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
= 380 486
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 552 16248
imp 16249 89
imp 16250 89
imp 16243 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 301 16256
imp 2004 16257
imp 16258 89
imp 16232 16259
imp 16260 89
imp 16261 89
imp 16231 16262
imp 16263 89
imp 2059 16264
imp 204 16265
imp 1208 16266
imp 301 16267
imp 2004 16268
imp 2248 269
= 358 1088
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
imp 614 16275
imp 16276 89
imp 16277 89
imp 13233 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 274 16283
imp 2243 16284
imp 16285 89
imp 270 16286
imp 16287 89
imp 16288 89
imp 16270 16289
imp 16290 89
imp 16247 16291
imp 552 16292
imp 1280 16293
imp 274 16294
imp 2243 16295
all 16296
= 358 970
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 614 16302
imp 16303 89
imp 16304 89
imp 15939 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 274 16310
imp 9449 16311
imp 16312 89
imp 270 16313
imp 16314 89
imp 16315 89
imp 15925 16316
imp 16317 89
imp 15407 16318
imp 552 16319
imp 15403 16320
imp 274 16321
imp 9449 16322
all 16323
all 16324
spec 2052 17 3125
spec 16325 1 16326
spec 16297 5 16327
spec 16269 1 16328
mp 1949 16329 3125
imp 1208 223
imp 1280 223
all 16332
spec 1388 17 3125
spec 9545 17 9550
mp 1695 16335 9552
mp 1949 16336 3125
mp 274 16334 16337
spec 16333 5 16338
spec 16331 1 16339
mp 1000 16340 3125
mp 223 16330 16341
mp 1000 16342 3125
spec 92 1 3125
mp 92 16343 16344
+ 453 1
= 16346 1921
imp 16347 89
all 16348
imp 16349 89
= 7 453
imp 16351 89
all 16352
imp 16353 89
= 9365 5
imp 16355 89
all 16356
imp 16357 89
imp 16358 186
imp 9373 16359
s 55
spec 10730 16361 10731
spec 16360 3123 16362
= 193 16361
= 6 1
imp 16365 186
spec 110 193 3125
spec 16366 16361 16367
= 1 453
= 453 1
spec 15 1 3125
spec 14 51 16371
= 1 8615
= 8615 1
s 8993
= 8623 193
add0 1
law 16377
refl 16375
law 16379
subst 16376 8993 1 16378 16380
addS 1 0
law 16382
subst 16374 16375 193 16381 16383
refl 15345
law 16385
subst 16373 15345 193 16384 16386
= 453 193
refl 16361
law 16389
subst 16388 55 1 9019 16390
subst 16370 193 15345 16387 16391
subst 16370 15345 219 16372 16392
subst 16369 16361 219 16393 16390
subst 16365 15345 219 16372 16387
subst 16365 219 16361 16394 16395
mp 16364 16368 16396
mp 16354 16363 16397
= 1070 1921
imp 16399 89
all 16400
imp 16401 89
= 16346 148
imp 16403 89
all 16404
imp 16405 89
= 9365 146
imp 16407 89
all 16408
imp 16409 89
imp 13846 16358
imp 16410 16411
= 9379 17
imp 16413 89
all 16414
imp 16415 89
imp 108 9383
imp 16416 16417
all 16418
spec 125 16361 3125
spec 16419 70 16420
spec 16412 3123 16421
= 9365 395
imp 16423 89
all 16424
imp 16425 89
imp 108 16426
imp 301 16427
imp 2004 16428
= 9365 6155
imp 16430 89
all 16431
imp 16432 89
imp 108 16433
imp 301 16434
imp 2243 16435
all 16436
spec 9477 17 9478
spec 16437 1 16438
spec 16429 1 16439
mp 1949 16440 3125
mp 223 16441 16341
mp 92 16442 16344
mp 16406 16422 16443
= 70 3123
spec 15212 3123 15213
spec 14052 1 14053
mp 16445 16446 16447
mp 16402 16444 16448
mp 16350 16398 16449
mp 16230 16345 16450
intro 16451
intro 16452
gen 16453
gen 16454
gen 16455
mp 2081 16226 16456
intro 16457
imp 11037 2085
imp 2243 16459
spec 15533 112 15534
spec 16460 51 16461
mp 2004 16462 3125
mp 2008 16463 3125
mp 2412 15528 16464
intro 16465
dne 16466
intro 16467
mp 2009 3125 16468
= 113 0
imp 16470 89
all 16471
imp 16472 89
imp 848 223
imp 610 16474
spec 9548 17 9549
spec 16475 0 16476
mp 274 16477 3125
imp 1766 848
spec 110 17 3125
spec 16479 0 16480
mp 268 16481 3125
mp 16473 16478 16482
mp 2134 15555 16483
intro 16484
dne 16485
intro 16486
mp 270 3125 16487
spec 2034 1 3125
mp 552 3125 3125
mp 1973 16490 3125
intro 16491
mp 1976 16199 16492
intro 16493
mp 1979 16489 16494
intro 16495
intro 16496
intro 16497
mp 2038 16488 16498
intro 16499
mp 2041 16469 16500
intro 16501
intro 16502
intro 16503
intro 16504
intro 16505
intro 16506
gen 16507
gen 16508
gen 16509
gen 16510
mp 2053 16458 16511
intro 16512
mp 186 3125 13991
intro 16514
dne 16515
intro 16516
gen 16517
gen 16518
mp 2000 16513 16519
intro 16520
mp 1987 3125 3125
intro 16522
intro 16523
mp 1989 3125 16524
intro 16525
dne 16526
mp 1984 3125 3125
intro 16528
intro 16529
mp 1986 16527 16530
intro 16531
dne 16532
mp 1949 16533 3125
mp 301 16534 3125
intro 16535
intro 16536
intro 16537
gen 16538
gen 16539
gen 16540
mp 1996 16521 16541
intro 16542
imp 1106 509
imp 16544 89
imp 16545 89
imp 466 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
= 7 3132
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 223 16559
imp 16560 89
imp 16561 89
imp 16554 16562
imp 16563 89
spec 1932 51 3125
spec 520 5 3125
mp 16554 3125 16566
mp 223 3125 3125
= 1 3132
refl 452
law 16570
subst 16569 452 5 9395 16571
subst 186 5 452 16572 3125
mp 16558 16568 16573
intro 16574
mp 16561 16567 16575
intro 16576
mp 16564 16565 16577
intro 16578
intro 16579
intro 16580
mp 1936 15527 16581
intro 16582
mp 1939 15526 16583
intro 16584
intro 16585
gen 16586
gen 16587
mp 1945 16543 16588
intro 16589
imp 1864 1103
all 16591
all 16592
imp 16593 1883
imp 16594 89
imp 16595 89
imp 466 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
* 112 127
s 16605
+ 16606 1
= 16607 1869
imp 16608 89
all 16609
imp 16610 89
+ 1874 16605
= 17 16612
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16611 16617
imp 16618 89
imp 16619 89
imp 16593 16620
imp 16621 89
imp 16622 89
imp 466 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 1130 16631
spec 1042 1 3125
spec 1041 0 16633
spec 16632 51 16634
spec 520 1 3125
mp 520 16635 16636
subst 16604 55 1 9019 16637
gen 16638
mp 1895 16590 16639
intro 16640
+ 2805 1390
= 169 16642
imp 16643 89
all 16644
imp 16645 89
imp 16646 1410
all 16647
all 16648
+ 2815 1416
s 16650
* 16651 5
s 16652
= 380 16653
imp 16654 89
all 16655
imp 16656 89
* 1 16653
+ 16658 112
= 17 16659
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 16657 16664
imp 16665 89
imp 16666 89
imp 16649 16667
imp 16668 89
imp 16669 89
imp 466 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
+ 1416 750
spec 8163 16681 8164
= 254 1639
imp 16683 89
imp 253 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 301 16689
imp 16690 89
imp 297 16691
imp 16692 89
imp 16693 89
all 16694
= 254 2805
imp 16696 89
imp 253 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 301 16702
imp 16703 89
imp 297 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
spec 309 1648 3125
spec 16709 1 16710
= 750 112
+ 2844 1639
= 169 16713
imp 16714 89
all 16715
imp 16716 89
imp 16717 1410
all 16718
all 16719
+ 2852 1648
s 16721
* 16722 5
s 16723
= 380 16724
imp 16725 89
all 16726
imp 16727 89
* 1 16724
+ 16729 112
= 17 16730
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 16728 16735
imp 16736 89
imp 16737 89
imp 16720 16738
imp 16739 89
imp 16740 89
imp 466 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
spec 8163 1649 8164
= 757 127
= 254 2852
imp 16754 89
imp 253 16755
imp 16756 89
imp 16757 89
all 16758
imp 16759 89
imp 301 16760
imp 16761 89
imp 297 16762
imp 16763 89
imp 16764 89
all 16765
= 254 2965
imp 16767 89
imp 253 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 301 16773
imp 16774 89
imp 297 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
spec 309 1639 3125
spec 16780 1 16781
= 902 359
= 935 750
= 750 5
imp 1689 16785
= 7815 450
imp 16787 89
all 16788
imp 16789 89
+ 1700 757
= 16791 17
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 16790 16796
imp 16797 89
imp 1695 16798
imp 16799 89
imp 16786 16800
imp 16801 89
= 757 17
imp 1689 16803
= 1415 450
imp 16805 89
all 16806
imp 16807 89
+ 1700 902
= 16809 112
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 16808 16814
imp 16815 89
imp 1695 16816
imp 16817 89
imp 16804 16818
imp 16819 89
= 757 1
imp 6197 16821
imp 16820 16822
imp 3014 104
imp 2675 16824
all 16825
imp 268 2990
= 1051 359
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 952 16832
imp 16833 89
imp 274 16834
imp 16835 89
imp 16827 16836
imp 16837 89
imp 268 3441
= 314 359
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 253 16844
imp 16845 89
imp 274 16846
imp 16847 89
imp 16839 16848
imp 16849 89
imp 16850 104
imp 16838 16851
all 16852
all 16853
spec 1067 5 3125
spec 16854 450 16855
spec 16826 750 16856
spec 16823 1 16857
imp 1689 16821
= 16809 5
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16808 16864
imp 16865 89
imp 1695 16866
imp 16867 89
imp 16859 16868
imp 16869 89
+ 2936 2852
= 169 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 1410
all 16876
all 16877
s 16713
* 16879 5
s 16880
= 1589 16881
imp 16882 89
all 16883
imp 16884 89
* 1 16881
+ 16886 359
= 17 16887
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
imp 16885 16892
imp 16893 89
imp 16894 89
imp 16878 16895
imp 16896 89
imp 16897 89
imp 466 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
= 3997 2815
imp 16907 89
imp 3427 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 3423 16913
imp 16914 89
imp 3995 16915
imp 16916 89
= 3388 3319
imp 16918 89
all 16919
imp 16920 89
+ 3324 1469
= 17 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16921 16927
imp 16928 89
imp 16929 89
imp 3315 16930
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
= 1639 0
imp 16942 4953
= 219 2805
imp 16944 89
all 16945
imp 16946 89
= 7 2852
imp 16948 89
all 16949
imp 16950 89
* 2805 2815
+ 16952 1
= 16953 2965
imp 16954 89
imp 16951 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16947 16960
imp 16961 89
imp 16943 16962
imp 16963 89
= 2805 0
= 2815 0
imp 16965 16966
= 219 2852
imp 16968 89
all 16969
imp 16970 89
= 7 2965
imp 16972 89
all 16973
imp 16974 89
* 2852 1639
+ 16976 1
= 16977 2844
imp 16978 89
imp 16975 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16971 16984
imp 16985 89
imp 16967 16986
imp 16987 89
= 3491 3355
imp 16989 89
all 16990
imp 16991 89
+ 3360 1390
= 17 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
imp 17000 89
imp 3351 17001
imp 17002 89
imp 17003 89
imp 466 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
= 4168 1639
imp 17013 89
imp 3530 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 3526 17019
imp 17020 89
imp 4166 17021
imp 17022 89
+ 3696 2965
= 169 17024
imp 17025 89
all 17026
imp 17027 89
imp 17028 1410
all 17029
all 17030
+ 3549 2805
s 17032
* 17033 5
s 17034
= 1477 17035
imp 17036 89
all 17037
imp 17038 89
* 1 17035
+ 17040 750
= 17 17041
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 17039 17046
imp 17047 89
imp 17048 89
imp 17031 17049
imp 17050 89
imp 17051 89
imp 466 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
= 396 2844
imp 17061 89
imp 394 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 610 17067
imp 17068 89
imp 6120 17069
imp 17070 89
= 902 1
imp 17071 17072
imp 17060 17073
imp 17023 17074
imp 17012 17075
imp 16988 17076
imp 4644 17077
= 2852 0
imp 17079 16942
= 219 2965
imp 17081 89
all 17082
imp 17083 89
= 7 2844
imp 17085 89
all 17086
imp 17087 89
* 2965 2805
+ 17089 1
= 17090 3549
imp 17091 89
imp 17088 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17084 17097
imp 17098 89
imp 17080 17099
imp 17100 89
= 2814 2855
imp 17102 89
all 17103
imp 17104 89
+ 2860 1648
= 17 17106
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
imp 17105 17111
imp 17112 89
imp 17113 89
imp 2851 17114
imp 17115 89
imp 17116 89
imp 466 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
= 4359 2805
imp 17126 89
imp 4329 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 4325 17132
imp 17133 89
imp 4357 17134
imp 17135 89
+ 3935 2844
= 169 17137
imp 17138 89
all 17139
imp 17140 89
imp 17141 1410
all 17142
all 17143
s 16871
* 17145 5
s 17146
= 358 17147
imp 17148 89
all 17149
imp 17150 89
* 1 17147
+ 17152 127
= 17 17153
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
imp 17151 17158
imp 17159 89
imp 17160 89
imp 17144 17161
imp 17162 89
imp 17163 89
imp 466 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
= 254 3549
imp 17173 89
imp 253 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 301 17179
imp 17180 89
imp 297 17181
imp 17182 89
= 935 1
imp 17183 17184
imp 17172 17185
imp 17136 17186
imp 17125 17187
imp 17101 17188
imp 4853 17189
all 17190
= 2965 0
imp 17192 16965
= 219 2844
imp 17194 89
all 17195
imp 17196 89
= 7 3549
imp 17198 89
all 17199
imp 17200 89
* 2844 2852
+ 17202 1
= 17203 2936
imp 17204 89
imp 17201 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17197 17210
imp 17211 89
imp 17193 17212
imp 17213 89
= 3316 3560
imp 17215 89
all 17216
imp 17217 89
+ 3565 2815
= 17 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17218 17224
imp 17225 89
imp 17226 89
imp 3556 17227
imp 17228 89
imp 17229 89
imp 466 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 4538 268
* 1390 112
+ 17240 1
= 17241 2852
imp 17242 89
imp 4547 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 4543 17248
imp 17249 89
imp 17239 17250
imp 17251 89
+ 4092 3549
= 169 17253
imp 17254 89
all 17255
imp 17256 89
imp 17257 1410
all 17258
all 17259
s 17024
* 17261 5
s 17262
= 358 17263
imp 17264 89
all 17265
imp 17266 89
* 1 17263
+ 17268 127
= 17 17269
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17267 17274
imp 17275 89
imp 17276 89
imp 17260 17277
imp 17278 89
imp 17279 89
imp 466 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
= 254 2936
imp 17289 89
imp 253 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 301 17295
imp 17296 89
imp 297 17297
imp 17298 89
imp 17299 402
imp 17288 17300
imp 17252 17301
imp 17238 17302
imp 17214 17303
imp 5050 17304
all 17305
all 17306
= 2844 0
imp 17308 17079
= 219 3549
imp 17310 89
all 17311
imp 17312 89
= 7 2936
imp 17314 89
all 17315
imp 17316 89
* 3549 2965
+ 17318 1
= 17319 3696
imp 17320 89
imp 17317 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17313 17326
imp 17327 89
imp 17309 17328
imp 17329 89
= 1507 2965
imp 17331 89
imp 394 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 610 17337
imp 17338 89
imp 1506 17339
imp 17340 89
+ 4274 2936
= 169 17342
imp 17343 89
all 17344
imp 17345 89
imp 17346 1410
all 17347
all 17348
s 17137
* 17350 5
s 17351
= 358 17352
imp 17353 89
all 17354
imp 17355 89
* 1 17352
+ 17357 127
= 17 17358
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 17356 17363
imp 17364 89
imp 17365 89
imp 17349 17366
imp 17367 89
imp 17368 89
imp 466 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
= 254 3696
imp 17378 89
imp 253 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 301 17384
imp 17385 89
imp 297 17386
imp 17387 89
imp 17388 402
imp 17377 17389
imp 17341 17390
imp 3663 17391
imp 17330 17392
imp 5221 17393
all 17394
all 17395
all 17396
= 3549 0
imp 17398 1446
= 219 2936
imp 17400 89
all 17401
imp 17402 89
= 7 3696
imp 17404 89
all 17405
imp 17406 89
* 2936 359
+ 17408 1
= 17409 3935
imp 17410 89
imp 17407 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17403 17416
imp 17417 89
imp 17399 17418
imp 17419 89
+ 4492 3696
= 169 17421
imp 17422 89
all 17423
imp 17424 89
imp 17425 1410
all 17426
all 17427
s 17253
* 17429 5
s 17430
= 358 17431
imp 17432 89
all 17433
imp 17434 89
* 1 17431
+ 17436 127
= 17 17437
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 17435 17442
imp 17443 89
imp 17444 89
imp 17428 17445
imp 17446 89
imp 17447 89
imp 466 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
= 254 3935
imp 17457 89
imp 253 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 301 17463
imp 17464 89
imp 297 17465
imp 17466 89
imp 17467 402
imp 17456 17468
imp 1518 17469
imp 3731 17470
imp 17420 17471
imp 5369 17472
all 17473
all 17474
all 17475
all 17476
= 1415 5060
imp 17478 89
all 17479
imp 17480 89
+ 5065 902
= 17 17482
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 17481 17487
imp 17488 89
imp 17489 89
imp 5057 17490
imp 17491 89
imp 17492 89
imp 466 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
= 1457 4092
imp 17502 89
imp 1455 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 1451 17508
imp 17509 89
imp 1447 17510
imp 17511 89
= 1477 4230
imp 17513 89
all 17514
imp 17515 89
+ 4235 750
= 17 17517
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
imp 17516 17522
imp 17523 89
imp 17524 89
imp 4227 17525
imp 17526 89
imp 17527 89
imp 466 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
+ 4698 3935
= 169 17537
imp 17538 89
all 17539
imp 17540 89
imp 17541 1410
all 17542
all 17543
s 17342
* 17545 5
s 17546
= 358 17547
imp 17548 89
all 17549
imp 17550 89
* 1 17547
+ 17552 127
= 17 17553
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
imp 17551 17558
imp 17559 89
imp 17560 89
imp 17544 17561
imp 17562 89
imp 17563 89
imp 466 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
= 254 4092
imp 17573 89
imp 253 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 301 17579
imp 17580 89
imp 297 17581
imp 17582 89
imp 17583 402
imp 17572 17584
imp 1518 17585
imp 17536 17586
imp 17512 17587
imp 17501 17588
all 17589
all 17590
all 17591
all 17592
all 17593
= 1415 5231
imp 17595 89
all 17596
imp 17597 89
+ 5236 902
= 17 17599
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 17598 17604
imp 17605 89
imp 17606 89
imp 5228 17607
imp 17608 89
imp 17609 89
imp 466 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
= 1457 4274
imp 17619 89
imp 1455 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 1451 17625
imp 17626 89
imp 1447 17627
imp 17628 89
+ 4907 1469
= 169 17630
imp 17631 89
all 17632
imp 17633 89
imp 17634 1410
all 17635
all 17636
+ 4492 935
s 17638
* 17639 5
s 17640
= 358 17641
imp 17642 89
all 17643
imp 17644 89
* 1 17641
+ 17646 127
= 17 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17645 17652
imp 17653 89
imp 17654 89
imp 17637 17655
imp 17656 89
imp 17657 89
imp 466 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
= 254 4274
imp 17667 89
imp 253 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 301 17673
imp 17674 89
imp 297 17675
imp 17676 89
imp 17677 402
imp 17666 17678
imp 1518 17679
imp 1505 17680
imp 17629 17681
imp 17618 17682
all 17683
all 17684
all 17685
all 17686
all 17687
all 17688
= 1457 4492
imp 17690 89
imp 1455 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 1451 17696
imp 17697 89
imp 1447 17698
imp 17699 89
= 254 4492
imp 17701 89
imp 253 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 301 17707
imp 17708 89
imp 297 17709
imp 17710 89
imp 17711 402
imp 1555 17712
imp 1518 17713
imp 1505 17714
imp 17700 17715
imp 1444 17716
all 17717
all 17718
all 17719
all 17720
all 17721
all 17722
all 17723
spec 1580 2852 3125
spec 17724 2805 17725
spec 17689 1390 17726
spec 17594 1639 17727
spec 17477 1648 17728
spec 17397 902 17729
spec 17307 757 17730
spec 17191 17 17731
spec 17078 5 17732
mp 4438 17733 3125
mp 16964 17734 3125
mp 16941 17735 3125
mp 16917 17736 3125
mp 16906 17737 3125
mp 3927 17738 3125
subst 16870 757 5 17739 3125
mp 16802 16858 17740
mp 1765 17741 3125
refl 750
law 17743
subst 2689 750 1 17742 17744
= 1457 2844
imp 17746 89
imp 1455 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 1451 17752
imp 17753 89
imp 1447 17754
imp 17755 89
= 1415 16881
imp 17757 89
all 17758
imp 17759 89
+ 16886 902
= 17 17761
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
imp 17760 17766
imp 17767 89
imp 17768 89
imp 16878 17769
imp 17770 89
imp 17771 89
imp 466 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
= 2899 17035
imp 17781 89
all 17782
imp 17783 89
+ 17040 935
= 17 17785
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 17784 17790
imp 17791 89
imp 17792 89
imp 17031 17793
imp 17794 89
imp 17795 89
imp 466 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
= 1507 2844
imp 17805 89
imp 394 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 610 17811
imp 17812 89
imp 1506 17813
imp 17814 89
imp 6197 8285
imp 17815 17816
imp 17060 17817
imp 6238 17818
imp 6546 17819
imp 17804 17820
= 3280 17147
imp 17822 89
all 17823
imp 17824 89
+ 17152 1416
= 17 17826
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
imp 17825 17831
imp 17832 89
imp 17833 89
imp 17144 17834
imp 17835 89
imp 17836 89
imp 466 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
= 3780 2936
imp 17846 89
imp 3259 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 3255 17852
imp 17853 89
imp 3778 17854
imp 17855 89
= 7815 17147
imp 17857 89
all 17858
imp 17859 89
+ 17152 757
= 17 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
imp 17868 89
imp 17144 17869
imp 17870 89
imp 17871 89
imp 466 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
= 7855 3549
imp 17881 89
imp 6154 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 2230 17887
imp 17888 89
imp 7853 17889
imp 17890 89
imp 1765 6761
imp 17891 17892
imp 17880 17893
imp 3777 17894
imp 17856 17895
imp 17845 17896
all 17897
= 3388 17263
imp 17899 89
all 17900
imp 17901 89
+ 17268 1469
= 17 17903
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 17902 17908
imp 17909 89
imp 17910 89
imp 17260 17911
imp 17912 89
imp 17913 89
imp 466 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
= 3997 3696
imp 17923 89
imp 3427 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 3423 17929
imp 17930 89
imp 3995 17931
imp 17932 89
= 750 757
imp 1689 17934
= 16791 902
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 16790 17940
imp 17941 89
imp 1695 17942
imp 17943 89
imp 17935 17944
imp 17945 89
= 1589 17263
imp 17947 89
all 17948
imp 17949 89
+ 17268 359
= 17 17951
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 17950 17956
imp 17957 89
imp 17958 89
imp 17260 17959
imp 17960 89
imp 17961 89
imp 466 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 1765 3236
imp 4484 17971
imp 17970 17972
imp 17946 17973
imp 17933 17974
imp 17922 17975
all 17976
all 17977
= 3491 17352
imp 17979 89
all 17980
imp 17981 89
+ 17357 1390
= 17 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 17982 17988
imp 17989 89
imp 17990 89
imp 17349 17991
imp 17992 89
imp 17993 89
imp 466 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
= 4168 3935
imp 18003 89
imp 3530 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 3526 18009
imp 18010 89
imp 4166 18011
imp 18012 89
= 112 902
imp 1689 18014
= 1701 935
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
imp 1699 18020
imp 18021 89
imp 1695 18022
imp 18023 89
imp 18015 18024
imp 18025 89
= 1589 17352
imp 18027 89
all 18028
imp 18029 89
+ 17357 359
= 17 18031
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
imp 18030 18036
imp 18037 89
imp 18038 89
imp 17349 18039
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
imp 4690 1767
imp 18050 18051
imp 18026 18052
imp 18013 18053
imp 18002 18054
all 18055
all 18056
all 18057
= 2814 17431
imp 18059 89
all 18060
imp 18061 89
+ 17436 1648
= 17 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 18062 18068
imp 18069 89
imp 18070 89
imp 17428 18071
imp 18072 89
imp 18073 89
imp 466 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
= 4331 4092
imp 18083 89
imp 4329 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 4325 18089
imp 18090 89
imp 4321 18091
imp 18092 89
= 1589 17431
imp 18094 89
all 18095
imp 18096 89
+ 17436 359
= 17 18098
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18097 18103
imp 18104 89
imp 18105 89
imp 17428 18106
imp 18107 89
imp 18108 89
imp 466 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 4899 1767
imp 18117 18118
imp 1712 18119
imp 18093 18120
imp 18082 18121
all 18122
all 18123
all 18124
all 18125
= 1415 17547
imp 18127 89
all 18128
imp 18129 89
+ 17552 902
= 17 18131
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
imp 18130 18136
imp 18137 89
imp 18138 89
imp 17544 18139
imp 18140 89
imp 18141 89
imp 466 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
= 1589 17547
imp 18151 89
all 18152
imp 18153 89
+ 17552 359
= 17 18155
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 18154 18160
imp 18161 89
imp 18162 89
imp 17544 18163
imp 18164 89
imp 18165 89
imp 466 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 5096 1767
imp 18174 18175
imp 1712 18176
imp 17629 18177
imp 18150 18178
all 18179
all 18180
all 18181
all 18182
all 18183
= 1415 17641
imp 18185 89
all 18186
imp 18187 89
+ 17646 902
= 17 18189
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
imp 18188 18194
imp 18195 89
imp 18196 89
imp 17637 18197
imp 18198 89
imp 18199 89
imp 466 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
= 1589 17641
imp 18209 89
all 18210
imp 18211 89
+ 17646 359
= 17 18213
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 18212 18218
imp 18219 89
imp 18220 89
imp 17637 18221
imp 18222 89
imp 18223 89
imp 466 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 5267 1767
imp 18232 18233
imp 1712 18234
imp 17700 18235
imp 18208 18236
all 18237
all 18238
all 18239
all 18240
all 18241
all 18242
spec 18243 1390 3125
spec 18184 359 18244
spec 18126 127 18245
spec 18058 112 18246
spec 17978 17 18247
spec 17898 5 18248
spec 17821 1 18249
mp 17780 18250 3125
mp 17756 18251 3125
mp 1712 18252 3125
mp 16906 18253 3125
mp 3927 18254 3125
mp 1765 18255 3125
subst 8285 1 750 17745 18256
= 935 127
imp 1689 18258
= 3280 450
imp 18260 89
all 18261
imp 18262 89
+ 1700 1416
= 18264 359
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18263 18269
imp 18270 89
imp 1695 18271
imp 18272 89
imp 18259 18273
imp 18274 89
= 1416 359
imp 1689 18276
= 3388 450
imp 18278 89
all 18279
imp 18280 89
+ 1700 1469
= 18282 750
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 18281 18287
imp 18288 89
imp 1695 18289
imp 18290 89
imp 18277 18291
imp 18292 89
imp 7053 5839
imp 18293 18294
imp 6300 104
imp 4383 18296
all 18297
imp 268 4589
= 1051 902
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 952 18304
imp 18305 89
imp 274 18306
imp 18307 89
imp 18299 18308
imp 18309 89
imp 10849 104
imp 18310 18311
all 18312
all 18313
spec 1067 127 3125
spec 18314 450 18315
spec 18298 935 18316
spec 18295 112 18317
imp 1689 5839
= 18282 5
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 18281 18324
imp 18325 89
imp 1695 18326
imp 18327 89
imp 18319 18328
imp 18329 89
= 7635 1639
imp 18331 89
imp 4547 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 4543 18337
imp 18338 89
imp 7633 18339
imp 18340 89
imp 16942 16966
* 2805 1639
+ 18343 1
= 18344 2844
imp 18345 89
imp 16951 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 16947 18351
imp 18352 89
imp 18342 18353
imp 18354 89
imp 16965 16942
* 2852 2805
+ 18357 1
= 18358 3549
imp 18359 89
imp 16975 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
imp 16971 18365
imp 18366 89
imp 18356 18367
imp 18368 89
imp 4744 4538
* 1648 1390
+ 18371 1
= 18372 2805
imp 18373 89
imp 4753 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 4749 18379
imp 18380 89
imp 18370 18381
imp 18382 89
= 3198 3549
imp 18384 89
imp 2933 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
imp 2929 18390
imp 18391 89
imp 3197 18392
imp 18393 89
= 1469 1
imp 18394 18395
imp 17804 18396
imp 18383 18397
imp 3380 18398
imp 18369 18399
imp 4644 18400
imp 17079 16965
* 2965 2852
+ 18403 1
= 18404 2936
imp 18405 89
imp 17088 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 17084 18411
imp 18412 89
imp 18402 18413
imp 18414 89
imp 4953 4744
* 2815 1648
+ 18417 1
= 18418 2852
imp 18419 89
imp 4962 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 4958 18425
imp 18426 89
imp 18416 18427
imp 18428 89
= 1390 1
imp 17299 18430
imp 17172 18431
imp 18429 18432
imp 3483 18433
imp 18415 18434
imp 4853 18435
all 18436
imp 17192 17079
* 2844 2965
+ 18439 1
= 18440 3696
imp 18441 89
imp 17201 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 17197 18447
imp 18448 89
imp 18438 18449
imp 18450 89
imp 16966 268
= 219 1639
imp 18453 89
all 18454
imp 18455 89
= 7 2805
imp 18457 89
all 18458
imp 18459 89
* 1639 112
+ 18461 1
= 18462 2965
imp 18463 89
imp 18460 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
imp 18456 18469
imp 18470 89
imp 18452 18471
imp 18472 89
imp 17288 17389
imp 18473 18474
imp 3585 18475
imp 18451 18476
imp 5050 18477
all 18478
all 18479
imp 17308 17192
* 3549 2844
+ 18482 1
= 18483 3935
imp 18484 89
imp 17317 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 17313 18490
imp 18491 89
imp 18481 18492
imp 18493 89
imp 17377 17468
imp 17815 18495
imp 3663 18496
imp 18494 18497
imp 5221 18498
all 18499
all 18500
all 18501
= 17409 4092
imp 18503 89
imp 17407 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 17403 18509
imp 18510 89
imp 17399 18511
imp 18512 89
imp 17456 17584
imp 1518 18514
imp 3731 18515
imp 18513 18516
imp 5369 18517
all 18518
all 18519
all 18520
all 18521
imp 17572 17678
imp 1518 18523
imp 17536 18524
imp 17629 18525
imp 17501 18526
all 18527
all 18528
all 18529
all 18530
all 18531
imp 17666 17712
imp 1518 18533
imp 1505 18534
imp 17700 18535
imp 17618 18536
all 18537
all 18538
all 18539
all 18540
all 18541
all 18542
= 1457 4698
imp 18544 89
imp 1455 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 1451 18550
imp 18551 89
imp 1447 18552
imp 18553 89
= 254 4698
imp 18555 89
imp 253 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 301 18561
imp 18562 89
imp 297 18563
imp 18564 89
imp 18565 402
imp 1555 18566
imp 1518 18567
imp 1505 18568
imp 18554 18569
imp 1444 18570
all 18571
all 18572
all 18573
all 18574
all 18575
all 18576
all 18577
spec 1580 2965 3125
spec 18578 2805 18579
spec 18543 1390 18580
spec 18532 1639 18581
spec 18522 2815 18582
spec 18502 1469 18583
spec 18480 1416 18584
spec 18437 359 18585
spec 18401 127 18586
mp 4438 18587 3125
mp 18355 18588 3125
mp 3344 18589 3125
mp 18341 18590 3125
mp 17780 18591 3125
mp 17756 18592 3125
subst 18330 1416 127 18593 3125
mp 18275 18318 18594
mp 1712 18595 3125
subst 5839 112 750 18257 18596
mp 16784 3125 18597
intro 18598
gen 18599
mp 3230 3232 18600
intro 18601
dne 18602
mp 16783 3125 18603
intro 18604
gen 18605
mp 16766 16782 18606
intro 18607
dne 18608
mp 16753 3125 18609
intro 18610
gen 18611
mp 16751 16752 18612
intro 18613
dne 18614
mp 16712 3125 18615
intro 18616
gen 18617
mp 3230 3232 18618
intro 18619
dne 18620
mp 3233 3125 18621
intro 18622
gen 18623
mp 16695 16711 18624
intro 18625
dne 18626
mp 3228 3125 18627
intro 18628
gen 18629
mp 16680 16682 18630
intro 18631
dne 18632
intro 18633
intro 18634
intro 18635
intro 18636
intro 18637
intro 18638
gen 18639
gen 18640
gen 18641
gen 18642
gen 18643
gen 18644
gen 18645
intro 18646
intro 18647
intro 18648
intro 18649
gen 18650
gen 18651
gen 18652
gen 18653
gen 18654
gen 18655
mp 1860 16641 18656
intro 18657
= 14061 935
imp 18659 89
imp 253 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 301 18665
imp 18666 89
imp 16232 18667
imp 18668 89
imp 268 1328
+ 16605 1
= 18671 1416
imp 18672 89
imp 278 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 274 18678
imp 18679 89
imp 18670 18680
imp 18681 89
= 1070 1416
imp 18683 89
imp 278 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 274 18689
imp 18690 89
imp 1069 18691
imp 18692 89
imp 18693 1766
imp 18682 18694
= 147 1469
imp 18696 89
imp 394 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 610 18702
imp 18703 89
imp 1329 18704
imp 18705 89
= 396 1469
imp 18707 89
imp 394 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 610 18713
imp 18714 89
imp 6120 18715
imp 18716 89
imp 18717 104
imp 18706 18718
all 18719
= 1070 1390
imp 18721 89
imp 278 18722
imp 18723 89
imp 18724 89
all 18725
imp 18726 89
imp 274 18727
imp 18728 89
imp 1069 18729
imp 18730 89
imp 18731 104
imp 1747 18732
all 18733
all 18734
spec 1086 902 3125
spec 18735 5 18736
spec 18720 17 18737
spec 18695 1 18738
imp 191 1328
= 15869 1416
imp 18741 89
imp 336 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 223 18747
imp 18748 89
imp 18740 18749
imp 18750 89
s 7029
+ 18752 1
= 18753 1530
imp 18754 89
all 18755
imp 18756 89
+ 1535 7029
= 17 18758
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 18757 18763
imp 18764 89
imp 18765 89
imp 1526 18766
imp 18767 89
imp 18768 89
imp 466 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
+ 1648 1390
= 169 18778
imp 18779 89
all 18780
imp 18781 89
imp 18782 1410
all 18783
all 18784
+ 1469 1416
s 18786
* 18787 5
s 18788
= 1589 18789
imp 18790 89
all 18791
imp 18792 89
* 1 18789
+ 18794 359
= 17 18795
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
imp 18793 18800
imp 18801 89
imp 18802 89
imp 18785 18803
imp 18804 89
imp 18805 89
imp 466 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
= 380 18789
imp 18815 89
all 18816
imp 18817 89
+ 18794 112
= 17 18819
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18818 18824
imp 18825 89
imp 18826 89
imp 18785 18827
imp 18828 89
imp 18829 89
imp 466 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 402
imp 18814 18839
+ 2815 1648
= 169 18841
imp 18842 89
all 18843
imp 18844 89
imp 18845 1410
all 18846
all 18847
s 1519
* 18849 5
s 18850
= 358 18851
imp 18852 89
all 18853
imp 18854 89
* 1 18851
+ 18856 127
= 17 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
imp 18855 18862
imp 18863 89
imp 18864 89
imp 18848 18865
imp 18866 89
imp 18867 89
imp 466 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
= 380 18851
imp 18877 89
all 18878
imp 18879 89
+ 18856 112
= 17 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18880 18886
imp 18887 89
imp 18888 89
imp 18848 18889
imp 18890 89
imp 18891 89
imp 466 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18900 104
imp 18876 18901
all 18902
+ 757 750
spec 6059 18904 6060
spec 18903 5 18905
spec 18840 1289 18906
mp 1555 18907 3125
= 8759 18789
imp 18909 89
all 18910
imp 18911 89
+ 18794 3982
= 17 18913
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
imp 18912 18918
imp 18919 89
imp 18920 89
imp 18785 18921
imp 18922 89
imp 18923 89
imp 466 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 5977 18932
* 1416 112
s 18934
+ 18935 1
= 18936 8802
imp 18937 89
all 18938
imp 18939 89
+ 8807 18934
= 17 18941
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 18940 18946
imp 18947 89
imp 18948 89
imp 8798 18949
imp 18950 89
imp 18951 89
imp 466 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 2431 18960
all 18961
+ 1639 750
= 169 18963
imp 18964 89
all 18965
imp 18966 89
imp 18967 1410
all 18968
all 18969
+ 1648 127
s 18971
* 18972 5
s 18973
= 1291 18974
imp 18975 89
all 18976
imp 18977 89
* 1 18974
+ 18979 1289
= 17 18980
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 18978 18985
imp 18986 89
imp 18987 89
imp 18970 18988
imp 18989 89
imp 18990 89
imp 466 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 2431 18999
all 19000
all 19001
imp 6027 19002
spec 8850 757 8851
spec 19003 359 19004
mp 1444 19005 3125
spec 18962 750 19006
spec 18933 112 19007
mp 1505 19008 3125
mp 18777 18908 19009
subst 331 5 1289 19010 10205
* 750 127
= 19012 0
imp 19013 191
= 219 2949
imp 19015 89
all 19016
imp 19017 89
= 7 7029
imp 19019 89
all 19020
imp 19021 89
* 2949 5
+ 19023 1
= 19024 1416
imp 19025 89
imp 19022 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19018 19031
imp 19032 89
imp 19014 19033
imp 19034 89
imp 10461 19035
imp 6249 19036
imp 2230 19037
imp 2929 19038
= 3794 1469
imp 19040 89
imp 3259 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 3255 19046
imp 19047 89
imp 3792 19048
imp 19049 89
= 8273 17
imp 19051 89
imp 1455 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 1451 19057
imp 19058 89
imp 8271 19059
imp 19060 89
= 2949 0
imp 19062 191
= 219 7029
imp 19064 89
all 19065
imp 19066 89
= 7 7484
imp 19068 89
all 19069
imp 19070 89
* 7029 5
+ 19072 1
= 19073 1469
imp 19074 89
imp 19071 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 19067 19080
imp 19081 89
imp 19063 19082
imp 19083 89
imp 19061 19084
imp 19050 19085
imp 1451 19086
imp 3255 19087
all 19088
= 6911 1390
imp 19090 89
imp 3427 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 3423 19096
imp 19097 89
imp 6909 19098
imp 19099 89
= 3793 0
imp 19101 191
= 219 3982
imp 19103 89
all 19104
imp 19105 89
= 7 4139
imp 19107 89
all 19108
imp 19109 89
* 3982 5
+ 19111 1
= 19112 1390
imp 19113 89
imp 19110 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19106 19119
imp 19120 89
imp 19102 19121
imp 19122 89
imp 1351 19123
imp 19100 19124
imp 274 19125
imp 3423 19126
all 19127
all 19128
= 147 1648
imp 19130 89
imp 394 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 610 19136
imp 19137 89
imp 1329 19138
imp 19139 89
= 1364 1648
imp 19141 89
imp 1362 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 1357 19147
imp 19148 89
imp 1353 19149
imp 19150 89
imp 1351 19151
imp 19140 19152
imp 274 19153
imp 610 19154
all 19155
all 19156
all 19157
spec 1383 902 3125
spec 19158 359 19159
spec 19129 112 19160
spec 19089 127 19161
spec 19039 17 19162
imp 6027 223
spec 8385 757 8387
spec 19164 359 19165
mp 1444 19166 3125
mp 1451 19163 19167
spec 8383 112 8388
mp 1505 19169 3125
mp 610 19168 19170
mp 1468 19171 3125
mp 1518 19172 3125
subst 18751 1289 5 19011 19173
mp 18669 18739 19174
mp 1566 19175 3125
intro 19176
intro 19177
intro 19178
intro 19179
intro 19180
intro 19181
gen 19182
gen 19183
gen 19184
gen 19185
gen 19186
gen 19187
gen 19188
gen 19189
gen 19190
mp 1581 18658 19191
intro 19192
imp 1158 223
all 19194
imp 1386 19195
all 19196
imp 1130 223
all 19198
ind 1386
imp 1920 1131
spec 1133 5 3125
spec 19201 1 19202
mp 1130 19203 3125
subst 1748 1 51 19204 3128
subst 223 51 1 19205 15339
intro 19206
gen 19207
mp 19199 19200 19208
imp 8677 1178
all 19210
all 19211
imp 19212 8697
imp 19213 89
imp 19214 89
imp 466 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
= 5 8892
imp 19224 89
imp 16243 19225
imp 19226 89
imp 19227 89
all 19228
imp 19229 89
imp 19223 19230
imp 1005 1266
all 19232
all 19233
imp 19234 1147
imp 19235 89
imp 19236 89
imp 466 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
= 5 8909
imp 19246 89
imp 13233 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19245 19252
all 19253
spec 1219 17 3125
spec 19254 5 19255
spec 19231 1 19256
mp 1158 19257 3125
mp 1210 3125 3125
intro 19259
intro 19260
mp 1212 3125 19261
intro 19262
dne 19263
subst 331 5 1209 19264 10205
spec 528 1 3125
spec 527 112 19266
imp 16243 223
spec 19268 1 3125
mp 1208 3125 3125
intro 19270
intro 19271
mp 1212 3125 19272
intro 19273
dne 19274
mp 1208 19269 19275
mp 223 19267 19276
mp 610 19277 3125
subst 223 1209 5 19265 19278
mp 301 3125 19279
intro 19280
gen 19281
mp 1215 19258 19282
intro 19283
dne 19284
intro 19285
gen 19286
intro 19287
gen 19288
mp 19197 19209 19289
intro 19290
gen 19291
mp 1389 19193 19292
intro 19293
mp 1337 3125 3125
intro 19295
intro 19296
mp 1339 3125 19297
intro 19298
dne 19299
mp 610 19300 3125
= 385 0
imp 19302 269
= 219 1358
imp 19304 89
all 19305
imp 19306 89
= 7 1456
imp 19308 89
all 19309
imp 19310 89
* 1358 17
+ 19312 1
= 19313 750
imp 19314 89
imp 19311 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19307 19320
imp 19321 89
imp 19303 19322
imp 19323 89
= 147 112
imp 19325 89
imp 394 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 610 19331
imp 19332 89
imp 1329 19333
mp 19332 3125 3125
intro 19335
intro 19336
mp 19334 3125 19337
intro 19338
dne 19339
mp 610 19340 3125
= 1358 0
imp 19342 268
= 219 1456
imp 19344 89
all 19345
imp 19346 89
= 7 2934
imp 19348 89
all 19349
imp 19350 89
* 1456 112
+ 19352 1
= 19353 757
imp 19354 89
imp 19351 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19347 19360
imp 19361 89
imp 19343 19362
imp 19363 89
+ 8272 17
s 19365
+ 19366 1
= 19367 1456
imp 19368 89
all 19369
imp 19370 89
+ 8908 5
+ 19312 19372
= 19373 750
imp 19374 89
imp 19371 19375
imp 19376 89
= 1456 0
imp 19378 1328
= 219 2934
imp 19380 89
all 19381
imp 19382 89
= 7 3779
imp 19384 89
all 19385
imp 19386 89
* 2934 127
+ 19388 1
= 19389 902
imp 19390 89
imp 19387 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19383 19396
imp 19397 89
imp 19379 19398
imp 19399 89
imp 19357 19400
* 2934 5
+ 19402 1
= 19403 902
imp 19404 89
imp 19387 19405
imp 19406 89
= 2934 0
imp 19408 269
= 219 3779
imp 19410 89
all 19411
imp 19412 89
= 7 3996
imp 19414 89
all 19415
imp 19416 89
* 3779 17
+ 19418 1
= 19419 935
imp 19420 89
imp 19417 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 19413 19426
imp 19427 89
imp 19409 19428
imp 19429 89
imp 19407 19430
all 19431
imp 1559 3148
all 19433
all 19434
spec 295 750 3125
spec 19435 1358 19436
spec 19432 17 19437
spec 19401 19372 19438
* 750 6
+ 19440 1
= 19441 1456
imp 19442 89
all 19443
imp 19444 89
= 19367 19440
imp 19446 89
all 19447
imp 19448 89
+ 8289 112
s 19450
+ 19451 1
* 757 168
= 19452 19453
imp 19454 89
all 19455
imp 19456 89
+ 19453 1
= 19458 5
imp 19459 89
all 19460
imp 19461 89
= 19452 5
imp 19463 89
all 19464
imp 19465 89
imp 19462 19466
imp 19457 19467
+ 8717 127
s 19469
+ 19470 1
= 19471 17
imp 19472 89
all 19473
imp 19474 89
= 19471 5
imp 19476 89
all 19477
imp 19478 89
imp 108 19479
imp 19475 19480
all 19481
* 359 193
s 19372
spec 125 19484 3125
spec 19482 19483 19485
spec 19468 1358 19486
+ 8272 168
+ 19488 1
= 19489 19440
imp 19490 89
all 19491
imp 19492 89
= 19367 19488
imp 19494 89
all 19495
imp 19496 89
+ 8289 231
= 19452 19498
imp 19499 89
all 19500
imp 19501 89
+ 19498 1
= 19503 5
imp 19504 89
all 19505
imp 19506 89
imp 19507 19466
imp 19502 19508
+ 8908 6
spec 19482 19510 19485
spec 19509 19483 19511
= 19484 19510
= 19366 1
imp 19514 19466
spec 110 19484 3125
spec 19515 19510 19516
+ 8909 5
+ 51 19518
= 1 19488
= 19488 1
+ 8909 8560
+ 1088 219
+ 51 14455
= 19523 19524
+ 14460 8
+ 5 14465
= 19526 19527
all 19528
spec 34 8909 3125
spec 19529 51 19530
spec 19525 5 19531
+ 8909 6
+ 1088 168
= 19534 14455
refl 19533
law 19536
subst 19535 6 8560 8638 19537
+ 1 168
= 19488 19539
* 1 750
= 8926 19541
spec 66 359 3125
spec 19542 1 19543
refl 19510
law 19545
subst 19540 8908 8909 19544 19546
subst 19521 19533 19522 19538 19547
subst 19521 19522 19519 19532 19548
subst 19520 19510 19519 19549 19546
+ 19518 51
+ 1088 17
+ 19552 51
= 19553 1
+ 8909 8615
+ 1088 8619
= 19556 14455
refl 19555
law 19558
subst 19557 8615 8560 8618 19559
+ 19552 1
+ 1088 25
= 19561 19562
+ 14460 5
+ 19564 1
= 19565 19526
all 19566
spec 23 8909 3125
spec 19567 5 19568
spec 19563 51 19569
subst 19554 19555 19522 19560 19570
subst 19554 19522 19519 19532 19571
s 19518
= 1 19553
+ 19518 0
s 19575
+ 19552 0
s 19577
= 19578 193
add0 19518
law 19580
refl 19576
law 19582
subst 19579 19575 19518 19581 19583
addS 19518 0
law 19585
subst 19554 19576 19573 19584 19586
refl 19551
law 19588
subst 19574 19551 19573 19587 19589
= 19366 193
= 19365 42
refl 19372
law 19593
subst 19592 8908 8909 19544 19594
refl 19484
law 19596
subst 19591 19372 19518 19595 19597
subst 19514 19573 19551 19590 19598
subst 19514 19551 19519 19572 19599
subst 19514 19519 19510 19550 19600
mp 19513 19517 19601
mp 19497 19512 19602
+ 8272 750
+ 19604 1
= 19605 19440
imp 19606 89
all 19607
imp 19608 89
= 19489 19604
imp 19610 89
all 19611
imp 19612 89
+ 8289 757
= 19503 19614
imp 19615 89
all 19616
imp 19617 89
+ 19614 1
= 19619 5
imp 19620 89
all 19621
imp 19622 89
imp 19623 19507
imp 19618 19624
+ 8717 357
+ 19626 1
= 19627 17
imp 19628 89
all 19629
imp 19630 89
= 19627 5
imp 19632 89
all 19633
imp 19634 89
imp 108 19635
imp 19631 19636
all 19637
+ 8908 359
spec 125 19510 3125
spec 19638 19639 19640
spec 19625 19483 19641
= 8273 8272
imp 19643 89
all 19644
imp 19645 89
= 8290 8289
imp 19647 89
all 19648
imp 19649 89
+ 8289 5
= 19503 19651
imp 19652 89
all 19653
imp 19654 89
imp 9351 19655
imp 19650 19656
+ 8717 1
= 19658 8717
imp 19659 89
all 19660
imp 19661 89
+ 8717 17
+ 19663 1
+ 8717 5
= 19664 19665
imp 19666 89
all 19667
imp 19668 89
imp 108 19669
imp 19662 19670
all 19671
* 935 127
+ 19673 1
= 19674 112
imp 19675 89
all 19676
imp 19677 89
+ 19673 17
+ 19679 1
= 19680 135
imp 19681 89
all 19682
imp 19683 89
imp 108 19684
imp 19678 19685
all 19686
all 19687
spec 144 8908 3125
spec 19688 8908 19689
spec 19672 6 19690
spec 19657 359 19691
spec 92 8908 3125
mp 19646 19692 19693
mp 895 19694 3125
mp 19613 19642 19695
= 19639 19483
= 19604 1
imp 19698 19623
spec 110 19639 3125
spec 19699 19483 19700
+ 8909 359
= 1 19440
= 19440 1
* 359 219
* 750 8560
= 19706 1
+ 359 8909
+ 1 750
= 8043 19709
spec 15 359 3125
spec 19710 8909 19711
+ 13068 8908
* 750 51
+ 19714 8272
= 19715 1
+ 359 8908
+ 750 8272
= 19718 8043
refl 19717
law 19720
subst 19719 8908 8909 19544 19721
+ 1 8272
= 19715 19723
spec 53 359 3125
refl 19713
law 19726
subst 19724 13068 359 19725 19727
subst 19716 19717 19708 19722 19728
* 750 219
+ 19714 8926
= 19730 19731
* 757 8
+ 2676 10177
= 19733 19734
all 19735
spec 74 359 3125
spec 19736 51 19737
spec 19732 1 19738
subst 19707 19713 19708 19729 19739
subst 19707 19708 19702 19712 19740
= 19440 8926
refl 19483
law 19743
subst 19742 193 219 16395 19744
subst 19704 19705 19702 19741 19745
subst 19703 19483 19702 19746 19744
= 19604 19709
refl 19639
law 19749
subst 19748 8908 8909 19544 19750
subst 19698 19702 19483 19747 19751
mp 19697 19701 19752
mp 19609 19696 19753
mp 19493 19603 19754
mp 19449 19487 19755
= 8043 750
imp 19757 89
all 19758
imp 19759 89
= 8048 757
imp 19761 89
all 19762
imp 19763 89
= 19458 2676
imp 19765 89
all 19766
imp 19767 89
imp 186 19768
imp 19764 19769
= 8605 902
imp 19771 89
all 19772
imp 19773 89
* 902 5
= 3794 19775
imp 19776 89
all 19777
imp 19778 89
imp 108 19779
imp 19774 19780
all 19781
= 13355 112
imp 19783 89
all 19784
imp 19785 89
= 6911 148
imp 19787 89
all 19788
imp 19789 89
imp 108 19790
imp 19786 19791
all 19792
all 19793
spec 157 359 3125
spec 19794 359 19795
spec 19782 193 19796
spec 19770 127 19797
spec 92 359 3125
mp 19760 19798 19799
mp 394 19800 3125
mp 19445 19756 19801
mp 19371 3125 19802
+ 19352 19365
= 19804 1
* 359 147
+ 19806 5
+ 1289 5
* 750 19808
+ 19809 17
= 19810 1
+ 8926 17
= 19810 19812
refl 19807
law 19814
subst 19813 147 112 3125 19815
subst 19811 19808 750 3125 19816
* 127 359
* 17 19818
+ 5 19819
+ 8909 19820
= 1 19810
+ 8909 19819
+ 19823 5
* 359 750
* 112 19825
+ 1088 19826
+ 19827 17
= 19828 1
+ 19819 5
+ 8909 19830
+ 19826 17
+ 1088 19832
= 19833 14455
+ 19826 1
+ 1 19826
= 19835 19836
spec 15 19819 3125
spec 19837 5 19838
refl 19831
law 19840
subst 19834 19830 19820 19839 19841
+ 19827 1
+ 1088 19835
= 19843 19844
spec 19567 19819 19568
spec 19845 5 19846
subst 19829 19831 19821 19842 19847
= 19810 42
= 19809 1
* 17 127
+ 1 19851
* 359 19852
+ 5 1009
* 750 19854
= 19855 1
* 359 19851
+ 8908 19857
* 750 1009
+ 8272 19859
= 19860 1
+ 8909 19857
+ 1088 19859
= 19863 14455
= 19859 1
* 17 1358
* 112 1456
= 19867 313
spec 19542 127 19543
refl 19866
law 19870
subst 19868 1358 19818 19869 19871
* 9328 127
* 9338 1
* 112 8926
= 19874 19875
* 395 1
* 127 59
= 19877 19878
all 19879
spec 86 17 3125
spec 19880 359 19881
spec 19876 127 19882
* 7854 127
* 9413 359
= 19885 8909
spec 19542 17 19543
refl 19884
law 19888
subst 19886 7854 9328 19887 19889
= 1 19885
* 9413 1
* 750 313
= 19892 19893
* 2676 1
* 757 59
= 19895 19896
all 19897
spec 86 359 3125
spec 19898 17 19899
spec 19894 127 19900
subst 19891 19884 19857 19901 19889
subst 19865 19884 19873 19890 19902
subst 19865 19873 19866 19883 19903
subst 19865 19866 19819 19872 19904
refl 19862
law 19906
subst 19864 19857 19819 19905 19907
+ 1 19859
= 19860 19909
refl 19858
law 19911
subst 19910 8908 8909 19544 19912
subst 19861 19862 19823 19908 19913
spec 19736 1 19737
spec 8928 19851 19915
subst 19856 19858 19823 19914 19916
= 19809 8926
= 19808 1
+ 19851 1
+ 1009 1
+ 1 1009
= 19921 19922
spec 15 19851 3125
spec 19923 1 19924
= 19808 13
spec 8910 17 8911
refl 147
law 19928
subst 19926 146 19851 19927 19929
subst 19919 19920 19852 19925 19930
refl 19806
law 19932
subst 19918 147 19852 19931 19933
subst 19850 19853 19823 19917 19934
subst 19849 19806 19823 19935 19815
subst 19811 19824 19821 19848 19936
subst 19822 19807 19821 19937 19815
+ 19819 19518
+ 19826 19552
= 19940 1
+ 19826 14455
= 19942 19844
* 750 757
* 127 19944
+ 19945 8
+ 19945 1
+ 5 19947
= 19946 19948
all 19949
spec 34 19819 3125
spec 19950 8909 19951
spec 19943 5 19952
subst 19941 19831 19821 19842 19953
+ 19819 19372
+ 19826 19365
= 19956 19835
refl 19955
law 19958
subst 19957 19372 19518 19595 19959
+ 1 19365
= 19804 19961
= 19352 1
* 19818 17
* 19825 112
= 19965 1
* 127 9328
* 359 9338
= 19968 1
* 19851 359
* 1009 1
* 112 8908
= 19971 19972
spec 19880 127 19881
spec 19973 359 19974
* 146 359
* 1289 750
= 19977 19541
refl 19976
law 19979
subst 19978 146 19851 19927 19980
= 1 19977
* 1289 1
* 359 313
= 19983 19984
* 8272 1
* 750 59
= 19986 19987
all 19988
spec 86 127 3125
spec 19989 17 19990
spec 19985 359 19991
subst 19982 19976 19967 19992 19980
subst 19969 19976 19970 19981 19993
subst 19969 19970 19819 19975 19994
* 127 7854
* 359 9413
= 19997 8908
refl 19996
law 19999
subst 19998 7854 9328 19887 20000
* 19825 1
* 359 8926
= 20002 20003
spec 19989 359 19990
spec 20004 17 20005
subst 19966 19996 19967 20001 20006
subst 19966 19967 19819 19995 20007
= 19352 1209
refl 19312
law 20010
subst 20009 1358 19818 19869 20011
subst 19963 19964 19819 20008 20012
refl 19373
law 20014
subst 19962 19312 19819 20013 20015
subst 19805 19955 19939 19960 20016
subst 19805 19939 19821 19954 20017
subst 19805 19821 19807 19938 20018
subst 19805 19807 750 19817 20019
mp 19374 19803 20020
intro 20021
mp 19377 19439 20022
intro 20023
mp 19325 3125 3125
intro 20025
intro 20026
mp 19327 3125 20027
intro 20028
dne 20029
mp 19325 20024 20030
intro 20031
mp 394 3125 3125
intro 20033
intro 20034
mp 19327 3125 20035
intro 20036
dne 20037
mp 394 20032 20038
intro 20039
mp 19328 20040 3125
mp 19364 3125 20041
intro 20042
gen 20043
mp 19330 19341 20044
intro 20045
dne 20046
intro 20047
mp 1330 3125 3125
intro 20049
intro 20050
mp 1332 3125 20051
intro 20052
dne 20053
mp 1330 20048 20054
intro 20055
mp 1332 3125 20035
intro 20057
dne 20058
mp 394 20056 20059
intro 20060
mp 1333 20061 3125
mp 19324 3125 20062
intro 20063
gen 20064
mp 1335 19301 20065
intro 20066
dne 20067
intro 20068
intro 20069
intro 20070
intro 20071
gen 20072
gen 20073
gen 20074
gen 20075
gen 20076
mp 1384 19294 20077
intro 20078
+ 902 1001
= 169 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 1266
all 20085
all 20086
+ 750 357
s 20088
* 20089 5
s 20090
= 1291 20091
imp 20092 89
all 20093
imp 20094 89
* 1 20091
+ 20096 1289
= 17 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20095 20102
imp 20103 89
imp 20104 89
imp 20087 20105
imp 20106 89
imp 20107 89
imp 466 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 19245 20116
all 20117
imp 1322 20118
all 20119
= 169 8578
imp 20121 89
all 20122
imp 20123 89
imp 20124 1178
all 20125
all 20126
s 385
+ 20128 1
s 11791
* 20130 5
s 20131
= 20129 20132
imp 20133 89
all 20134
imp 20135 89
* 1 20132
+ 20137 385
= 17 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 20136 20143
imp 20144 89
imp 20145 89
imp 20127 20146
imp 20147 89
imp 20148 89
imp 466 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 15486 20157
all 20158
ind 1322
+ 902 0
= 169 20161
imp 20162 89
all 20163
imp 20164 89
imp 20165 1266
all 20166
all 20167
* 8577 5
s 20169
= 380 20170
imp 20171 89
all 20172
imp 20173 89
* 1 20170
+ 20175 112
= 17 20176
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
imp 20174 20181
imp 20182 89
imp 20183 89
imp 20168 20184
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
= 1 69
= 70 17
imp 13464 1131
spec 1133 112 3125
spec 20198 1 20199
mp 15486 20200 3125
subst 1748 1 51 20201 3128
spec 53 5 3125
subst 20197 51 1 20202 20203
refl 59
law 20205
subst 20196 59 5 20204 20206
imp 749 1266
all 20208
all 20209
= 1589 6934
imp 20211 89
all 20212
imp 20213 89
+ 6939 359
= 17 20215
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
imp 20214 20220
imp 20221 89
imp 20222 89
imp 20210 20223
imp 20224 89
imp 20225 89
imp 466 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
all 20232
imp 20233 89
= 1 10975
refl 8624
law 20236
subst 20235 8624 17 10635 20237
subst 20234 17 8624 20238 3125
subst 20195 5 59 20207 20239
intro 20240
gen 20241
mp 20159 20160 20242
imp 8677 2265
all 20244
all 20245
imp 20246 8697
imp 20247 89
imp 20248 89
imp 466 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
= 5 19541
imp 20258 89
imp 14542 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20257 20264
imp 9866 1147
imp 20266 89
imp 20267 89
imp 466 20268
imp 20269 89
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
* 1 757
= 5 20277
imp 20278 89
imp 9771 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 20276 20284
all 20285
spec 1219 127 3125
spec 20286 5 20287
spec 20265 1 20288
mp 19245 20289 3125
+ 935 2601
= 169 20291
imp 20292 89
all 20293
imp 20294 89
imp 20295 2265
all 20296
all 20297
s 19012
+ 20299 1
+ 757 360
s 20301
* 20302 5
s 20303
= 20300 20304
imp 20305 89
all 20306
imp 20307 89
* 1 20304
+ 20309 19012
= 17 20310
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
imp 20308 20315
imp 20316 89
imp 20317 89
imp 20298 20318
imp 20319 89
imp 20320 89
imp 466 20321
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
+ 1416 1414
= 169 20330
imp 20331 89
all 20332
imp 20333 89
imp 20334 9526
all 20335
all 20336
s 20080
* 20338 5
s 20339
= 380 20340
imp 20341 89
all 20342
imp 20343 89
* 1 20340
+ 20345 112
= 17 20346
imp 20347 89
all 20348
imp 20349 89
imp 20350 89
imp 20344 20351
imp 20352 89
imp 20353 89
imp 20337 20354
imp 20355 89
imp 20356 89
imp 466 20357
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
all 20363
imp 20364 89
* 313 359
* 395 750
= 20367 1
* 112 8909
* 127 1088
= 20370 8900
subst 331 5 8909 3125 10205
refl 20369
law 20373
subst 20371 8909 5 20372 20374
* 1 1009
= 1 20370
= 20370 1
* 1209 359
* 1969 1
* 5 8900
= 20380 20381
spec 86 1 3125
spec 85 112 20383
spec 20382 359 20384
= 20367 19541
= 8900 8892
spec 66 112 3125
spec 20387 1 20388
refl 20366
law 20390
subst 20386 313 1209 20389 20391
= 1 20367
* 6155 1
* 359 59
= 20394 20395
all 20396
spec 86 112 3125
spec 20397 1 20398
spec 19879 359 20399
subst 20393 20366 20369 20400 20391
subst 20378 20366 20379 20392 20401
subst 20378 20379 20376 20385 20402
subst 20377 20369 20376 20403 20374
subst 20368 20379 20376 20385 20392
subst 20368 20376 20369 20404 20405
subst 20368 20369 148 20375 20406
imp 749 9526
all 20408
all 20409
* 2963 935
s 20411
+ 20412 1
= 20413 6934
imp 20414 89
all 20415
imp 20416 89
+ 6939 20411
= 17 20418
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
imp 20417 20423
imp 20424 89
imp 20425 89
imp 20410 20426
imp 20427 89
imp 20428 89
imp 466 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
+ 127 168
= 14234 1
+ 17 127
+ 51 20440
+ 359 231
= 1 20442
= 20442 1
+ 127 8599
+ 359 10964
= 20446 1
+ 51 133
+ 51 14233
= 20449 219
= 2244 10063
spec 15 127 3125
spec 20451 17 20452
refl 20448
law 20454
subst 20450 133 20440 20453 20455
+ 359 219
+ 51 2244
= 20457 20458
+ 750 8
+ 5 8043
= 20460 20461
all 20462
spec 34 127 3125
spec 20463 51 20464
spec 20459 17 20465
subst 20447 20448 20441 20456 20466
= 20442 2244
= 231 1
spec 14162 51 14163
= 1 10967
= 10967 1
= 10976 193
refl 8625
law 20474
subst 20473 8624 17 10635 20475
addS 17 0
law 20477
subst 20472 8625 168 20476 20478
refl 8619
law 20480
subst 20471 8619 168 20479 20481
subst 20469 8619 8599 20470 20482
refl 20438
law 20484
subst 20468 168 8599 20483 20485
subst 20444 20445 20441 20467 20486
subst 20443 20438 20441 20487 20485
+ 20440 51
+ 112 359
+ 20490 51
= 20491 1
+ 51 127
+ 17 20493
+ 112 219
+ 51 113
= 20495 20496
+ 127 8
+ 5 128
= 20498 20499
all 20500
spec 34 17 3125
spec 20501 51 20502
spec 20497 127 20503
+ 17 10972
+ 359 51
+ 112 20506
= 20507 113
spec 20451 51 20452
refl 20505
law 20510
subst 20508 10972 20493 20509 20511
+ 20490 1
+ 112 2244
= 20513 20514
+ 14124 1
= 20516 20498
all 20517
spec 23 17 3125
spec 20518 127 20519
spec 20515 51 20520
subst 20492 20505 20494 20512 20521
subst 20492 20494 20441 20504 20522
s 20440
= 1 20491
+ 20440 0
s 20526
+ 20490 0
s 20528
= 20529 193
add0 20440
law 20531
refl 20527
law 20533
subst 20530 20526 20440 20532 20534
addS 20440 0
law 20536
subst 20492 20527 20524 20535 20537
refl 20489
law 20539
subst 20525 20489 20524 20538 20540
= 14234 193
refl 2351
law 20543
subst 20542 133 20440 20453 20544
subst 20439 20524 20489 20541 20545
subst 20439 20489 20441 20523 20546
subst 20439 20441 20438 20488 20547
+ 935 757
= 169 20549
imp 20550 89
all 20551
imp 20552 89
imp 20553 2265
all 20554
all 20555
+ 757 359
s 20557
* 20558 5
s 20559
= 14824 20560
imp 20561 89
all 20562
imp 20563 89
* 1 20560
+ 20565 9413
= 17 20566
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
imp 20564 20571
imp 20572 89
imp 20573 89
imp 20556 20574
imp 20575 89
imp 20576 89
imp 466 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
+ 1416 902
= 169 20586
imp 20587 89
all 20588
imp 20589 89
imp 20590 9526
all 20591
all 20592
s 1281
* 20594 5
s 20595
= 380 20596
imp 20597 89
all 20598
imp 20599 89
* 1 20596
+ 20601 112
= 17 20602
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
imp 20600 20607
imp 20608 89
imp 20609 89
imp 20593 20610
imp 20611 89
imp 20612 89
imp 466 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
s 20586
= 169 20622
imp 20623 89
all 20624
imp 20625 89
imp 20626 9526
all 20627
all 20628
s 20594
* 20630 5
s 20631
= 9869 20632
imp 20633 89
all 20634
imp 20635 89
* 1 20632
+ 20637 9867
= 17 20638
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 20636 20643
imp 20644 89
imp 20645 89
imp 20629 20646
imp 20647 89
imp 20648 89
imp 466 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
all 20655
imp 20656 89
imp 20621 20657
spec 14658 133 14659
spec 20658 313 20659
= 14961 20596
imp 20661 89
all 20662
imp 20663 89
+ 20601 6251
= 17 20665
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
imp 20664 20670
imp 20671 89
imp 20672 89
imp 20593 20673
imp 20674 89
imp 20675 89
imp 466 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 14542 20684
spec 20685 1 3125
mp 13233 20686 3125
mp 20585 20660 20687
subst 20437 2351 20438 20548 20688
subst 20365 20366 148 20407 20689
intro 20690
mp 19246 3125 3125
intro 20692
intro 20693
mp 19248 3125 20694
intro 20695
dne 20696
mp 19246 20691 20697
intro 20698
mp 13233 3125 3125
intro 20700
intro 20701
mp 19248 3125 20702
intro 20703
dne 20704
mp 13233 20699 20705
intro 20706
mp 19249 20707 3125
mp 20329 3125 20708
intro 20709
gen 20710
mp 19251 20290 20711
intro 20712
dne 20713
intro 20714
gen 20715
intro 20716
gen 20717
mp 20120 20243 20718
intro 20719
gen 20720
gen 20721
gen 20722
mp 1327 20079 20723
intro 20724
= 358 8683
imp 20726 89
all 20727
imp 20728 89
+ 8688 127
= 17 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
imp 20737 89
imp 19212 20738
imp 20739 89
imp 20740 89
imp 466 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
all 20747
imp 20748 89
imp 19223 104
imp 20749 20750
all 20751
all 20752
imp 1248 20753
all 20754
= 358 453
imp 20756 89
all 20757
imp 20758 89
+ 458 127
= 17 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20759 20765
imp 20766 89
imp 20767 89
imp 1909 20768
imp 20769 89
imp 20770 89
imp 466 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 1920 104
imp 20779 20780
all 20781
all 20782
ind 1248
imp 15486 1131
spec 1133 17 3125
spec 20785 1 20786
mp 1920 20787 3125
subst 1748 1 51 20788 3128
spec 20785 5 20786
mp 20779 20790 3125
subst 402 51 1 20789 20791
intro 20792
intro 20793
gen 20794
gen 20795
mp 20783 20784 20796
= 17 8892
imp 20798 89
imp 16243 20799
imp 20800 89
imp 20801 89
all 20802
imp 9579 15836
imp 20804 89
imp 20805 89
imp 466 20806
imp 20807 89
imp 20808 89
all 20809
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
imp 9509 19247
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20814 20819
imp 15998 1147
imp 20821 89
imp 20822 89
imp 466 20823
imp 20824 89
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
imp 15939 20259
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 20831 20836
all 20837
spec 1219 112 3125
spec 20838 17 20839
spec 20820 5 20840
mp 20749 20841 3125
= 17 8909
imp 20843 89
imp 9509 20844
imp 20845 89
imp 20846 89
all 20847
= 358 9585
imp 20849 89
all 20850
imp 20851 89
+ 9590 127
= 17 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 20852 20858
imp 20859 89
imp 20860 89
imp 9579 20861
imp 20862 89
imp 20863 89
imp 466 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 9617 12813
imp 20873 89
imp 20874 89
imp 466 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 14722 9202
imp 20884 89
imp 20885 89
imp 466 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 20259
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20883 20899
spec 20286 112 20287
spec 20900 5 20901
mp 20872 20902 3125
* 17 750
= 20904 1
mp 20843 3125 3125
intro 20906
intro 20907
mp 20845 3125 20908
intro 20909
dne 20910
subst 311 17 8909 20911 3753
= 20904 19541
imp 9485 13678
imp 20914 89
imp 20915 89
imp 466 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 20921 89
all 20922
imp 20923 89
= 1589 2568
imp 20925 89
all 20926
imp 20927 89
+ 2573 359
= 17 20929
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
imp 20928 20934
imp 20935 89
imp 20936 89
imp 14722 20937
imp 20938 89
imp 20939 89
imp 466 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20894 402
imp 20948 20949
imp 15052 104
imp 14755 20951
all 20952
spec 20953 5 3125
spec 20950 1 20954
= 112 486
imp 20956 89
imp 20924 20957
mp 20924 3125 3125
intro 20959
intro 20960
mp 20958 3125 20961
intro 20962
dne 20963
mp 20924 20955 20964
mp 9509 3125 3125
intro 20966
intro 20967
mp 20845 3125 20968
intro 20969
dne 20970
mp 9509 20965 20971
refl 486
law 20973
subst 20913 5 1 20972 20974
subst 20905 8909 17 20912 20975
mp 20956 3125 3125
intro 20977
intro 20978
mp 20958 3125 20979
intro 20980
dne 20981
subst 8285 486 17 20976 20982
mp 10771 3125 20983
intro 20984
gen 20985
mp 20848 20903 20986
intro 20987
dne 20988
mp 37 3125 20989
intro 20990
gen 20991
mp 20803 20842 20992
intro 20993
dne 20994
intro 20995
intro 20996
gen 20997
gen 20998
intro 20999
gen 21000
mp 20755 20797 21001
gen 21002
mp 1250 20725 21003
intro 21004
imp 20803 89
= 112 8909
imp 21007 89
imp 9509 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
* 360 17
s 21014
= 7 21015
imp 21016 89
all 21017
imp 21018 89
* 1 21015
+ 21020 5
= 112 21021
imp 21022 89
all 21023
imp 21024 89
imp 21025 89
imp 21019 21026
imp 21027 89
imp 21028 89
all 21029
= 359 478
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
imp 476 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
all 21040
spec 589 5 3125
spec 21041 1 21042
spec 587 112 21043
= 127 19541
imp 21045 89
imp 20894 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
spec 21049 1 3125
= 127 459
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 457 21057
imp 21058 89
= 750 478
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
imp 476 21064
imp 21065 89
= 750 1258
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 1257 21071
imp 21072 89
imp 21066 21073
imp 1585 21074
all 21075
all 21076
= 169 1591
imp 21078 89
all 21079
imp 21080 89
+ 1596 17
= 127 21082
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 21081 21087
imp 21088 89
imp 21089 89
imp 21077 21090
imp 21091 89
imp 21092 89
imp 21059 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
spec 9507 17 3125
= 451 9364
imp 21100 89
all 21101
imp 21102 89
* 1 9364
+ 21104 51
= 112 21105
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
imp 21103 21110
imp 21111 89
* 489 127
s 21113
= 1165 21114
imp 21115 89
all 21116
imp 21117 89
* 1 21114
+ 21119 1163
= 359 21120
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 21118 21125
imp 21126 89
imp 959 21127
imp 1162 21128
all 21129
all 21130
imp 21131 21029
imp 21132 89
imp 21133 89
imp 21112 21134
imp 21135 89
spec 21096 5 3125
mp 21112 3125 3125
= 380 1414
imp 21139 89
all 21140
imp 21141 89
= 7 630
imp 21143 89
all 21144
imp 21145 89
* 1 630
+ 21147 5
= 750 21148
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
imp 21146 21153
imp 21154 89
* 2096 359
s 21156
= 1253 21157
imp 21158 89
all 21159
imp 21160 89
* 1 21157
+ 21162 1251
= 750 21163
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
imp 21161 21168
imp 21169 89
imp 21155 21170
imp 21142 21171
* 489 750
s 21173
= 2252 21174
imp 21175 89
all 21176
imp 21177 89
* 1 21174
+ 21179 2250
= 757 21180
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 21178 21185
imp 21186 89
imp 766 21187
imp 9614 21188
all 21189
spec 21190 5 3125
spec 21172 1 21191
= 8048 2601
imp 21193 89
all 21194
imp 21195 89
= 380 902
imp 21197 89
all 21198
imp 21199 89
= 8605 5
imp 21201 89
all 21202
imp 21203 89
imp 21204 9351
imp 21200 21205
spec 9360 750 9361
spec 21206 1001 21207
mp 1162 21208 3125
spec 102 750 3125
mp 21196 21209 21210
mp 8677 21192 21211
mp 959 21212 3125
intro 21213
intro 21214
gen 21215
gen 21216
mp 21131 3125 21217
mp 21028 21218 3125
intro 21219
mp 21133 21138 21220
intro 21221
mp 21136 21137 21222
intro 21223
mp 21098 21099 21224
intro 21225
mp 9509 3125 21226
* 8681 17
s 21228
= 1090 21229
imp 21230 89
all 21231
imp 21232 89
* 1 21229
+ 21234 1088
= 112 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21233 21240
imp 21241 89
= 358 21229
imp 21243 89
all 21244
imp 21245 89
+ 21234 127
= 112 21247
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
imp 21246 21252
imp 21253 89
* 9583 112
s 21255
= 1589 21256
imp 21257 89
all 21258
imp 21259 89
* 1 21256
+ 21261 359
= 127 21262
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
imp 21260 21267
imp 21268 89
= 7 21256
imp 21270 89
all 21271
imp 21272 89
+ 21261 5
= 127 21274
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 21273 21279
imp 21280 89
imp 21281 8285
imp 21269 21282
* 9621 127
s 21284
= 169 21285
imp 21286 89
all 21287
imp 21288 89
* 1 21285
+ 21290 17
= 359 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 21289 21296
imp 21297 89
= 7 21285
imp 21299 89
all 21300
imp 21301 89
+ 21290 5
= 359 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 21302 21308
imp 21309 89
imp 21310 104
imp 21298 21311
all 21312
= 169 630
imp 21314 89
all 21315
imp 21316 89
+ 21147 17
= 750 21318
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
imp 21317 21323
imp 21324 89
imp 21155 104
imp 21325 21326
all 21327
all 21328
= 757 704
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 702 21334
imp 21335 89
= 757 830
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
imp 829 21341
imp 21342 89
imp 21343 104
imp 21336 21344
all 21345
all 21346
all 21347
spec 843 17 3125
spec 21348 5 21349
spec 21329 357 21350
spec 21313 112 21351
spec 21283 8909 21352
mp 21254 21353 3125
= 1477 1001
imp 21355 89
all 21356
imp 21357 89
* 1001 112
s 21359
= 7 21360
imp 21361 89
all 21362
imp 21363 89
* 1 21360
+ 21365 5
= 127 21366
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 21364 21371
imp 21372 89
= 972 21256
imp 21374 89
all 21375
imp 21376 89
+ 21261 970
= 127 21378
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
imp 21377 21383
imp 21384 89
imp 21373 21385
imp 21358 21386
imp 8677 21128
all 21388
spec 21389 127 3125
spec 21387 1 21390
spec 92 357 3125
mp 12797 21391 21392
mp 21028 21393 3125
mp 21242 21354 21394
mp 21007 21227 21395
intro 21396
mp 21010 21052 21397
intro 21398
mp 21051 3125 21399
intro 21400
gen 21401
mp 21030 21044 21402
intro 21403
dne 21404
intro 21405
mp 1146 3125 3125
intro 21407
intro 21408
mp 1148 3125 21409
intro 21410
dne 21411
mp 1146 21406 21412
intro 21413
mp 1008 3125 3125
intro 21415
intro 21416
mp 1148 3125 21417
intro 21418
dne 21419
mp 1008 21414 21420
intro 21421
mp 1149 3125 3125
intro 21423
intro 21424
mp 1151 3125 21425
intro 21426
dne 21427
mp 1149 21422 21428
intro 21429
mp 466 3125 3125
intro 21431
intro 21432
mp 1151 3125 21433
intro 21434
dne 21435
mp 466 21430 21436
intro 21437
mp 1152 21438 3125
mp 21013 3125 21439
intro 21440
gen 21441
mp 1154 3125 21442
intro 21443
dne 21444
mp 21006 3125 21445
intro 21446
gen 21447
mp 1157 3125 21448
intro 21449
dne 21450
intro 21451
gen 21452
gen 21453
gen 21454
mp 1220 21005 21455
intro 21456
= 358 9364
imp 21458 89
all 21459
imp 21460 89
+ 21104 127
= 112 21462
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
imp 21461 21467
imp 21468 89
= 7 9364
imp 21470 89
all 21471
imp 21472 89
+ 21104 5
= 112 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21473 21479
imp 21480 89
imp 21481 1766
imp 21469 21482
= 169 9374
imp 21484 89
all 21485
imp 21486 89
* 1 9374
+ 21488 17
= 127 21489
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
imp 21487 21494
imp 21495 89
= 7 9374
imp 21497 89
all 21498
imp 21499 89
+ 21488 5
= 127 21501
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
imp 21500 21506
imp 21507 89
imp 21508 104
imp 21496 21509
all 21510
= 750 704
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 702 21516
imp 21517 89
= 750 830
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 829 21523
imp 21524 89
imp 21525 104
imp 21518 21526
all 21527
all 21528
all 21529
spec 843 5 3125
spec 21530 1 21531
spec 841 0 21532
spec 21511 17 21533
spec 21483 51 21534
mp 1118 21535 3125
mp 466 21536 3125
intro 21537
mp 1118 3125 3125
intro 21539
intro 21540
mp 1120 3125 21541
intro 21542
dne 21543
mp 1118 21538 21544
intro 21545
mp 1106 3125 3125
intro 21547
intro 21548
mp 1120 3125 21549
intro 21550
dne 21551
mp 1106 21546 21552
intro 21553
mp 1121 3125 3125
intro 21555
intro 21556
mp 1123 3125 21557
intro 21558
dne 21559
mp 1121 21554 21560
intro 21561
mp 1123 3125 21433
intro 21563
dne 21564
mp 466 21562 21565
intro 21566
mp 1124 21567 3125
mp 2541 3125 21568
intro 21569
gen 21570
mp 1126 3125 21571
intro 21572
dne 21573
mp 2537 3125 21574
intro 21575
gen 21576
mp 1129 3125 21577
intro 21578
dne 21579
intro 21580
gen 21581
gen 21582
mp 1134 21457 21583
intro 21584
mp 288 3125 3125
intro 21586
intro 21587
mp 290 3125 21588
intro 21589
dne 21590
mp 274 21591 10127
mp 610 19300 11068
imp 10771 187
+ 385 5
= 21595 359
imp 21596 89
imp 749 21597
imp 21598 89
= 380 750
imp 21600 89
all 21601
imp 21602 89
+ 1358 17
= 21604 750
imp 21605 89
imp 21603 21606
imp 21607 89
= 13849 750
imp 21609 89
imp 6154 21610
imp 21611 89
imp 10791 403
imp 21613 89
imp 21612 21614
imp 21608 21615
= 358 757
imp 21617 89
all 21618
imp 21619 89
+ 1456 112
= 21621 757
imp 21622 89
imp 21620 21623
imp 21624 89
= 359 5
imp 1766 89
imp 21626 21627
imp 21628 89
imp 8277 21629
imp 21625 21630
all 21631
+ 2934 17
= 21633 902
imp 21634 89
imp 21200 21635
imp 21636 89
imp 16785 403
imp 21638 89
imp 8305 21639
imp 21637 21640
all 21641
all 21642
= 380 935
imp 21644 89
all 21645
imp 21646 89
= 19663 935
imp 21648 89
imp 21647 21649
imp 21650 89
+ 19775 1
= 21652 935
imp 21653 89
imp 3259 21654
imp 21655 89
imp 21656 405
imp 21651 21657
all 21658
all 21659
all 21660
= 386 1416
imp 21662 89
imp 384 21663
imp 21664 89
imp 6124 405
imp 21665 21666
all 21667
all 21668
all 21669
all 21670
spec 412 359 3125
spec 21671 127 21672
spec 21661 112 21673
spec 21643 5 21674
spec 21632 17 21675
spec 21616 1 21676
mp 21599 21677 3125
mp 1333 21678 3125
mp 10771 3125 3125
intro 21680
intro 21681
mp 21594 21679 21682
intro 21683
dne 21684
intro 21685
mp 1330 21686 20054
intro 21687
mp 394 21688 20059
intro 21689
mp 1333 21690 3125
mp 10771 3125 21691
intro 21692
gen 21693
mp 1335 21593 21694
intro 21695
dne 21696
intro 21697
mp 281 3125 3125
intro 21699
intro 21700
mp 283 3125 21701
intro 21702
dne 21703
mp 281 21698 21704
intro 21705
mp 278 3125 3125
intro 21707
intro 21708
mp 283 3125 21709
intro 21710
dne 21711
mp 278 21706 21712
intro 21713
mp 284 21714 3125
mp 37 3125 21715
intro 21716
gen 21717
mp 286 21592 21718
intro 21719
dne 21720
mp 104 3125 21721
intro 21722
mp 1069 3125 3125
intro 21724
intro 21725
mp 1080 3125 21726
intro 21727
dne 21728
mp 268 21729 3125
subst 1748 1 0 21730 3128
mp 270 3125 3125
intro 21732
intro 21733
mp 290 3125 21734
intro 21735
dne 21736
mp 268 21737 3125
subst 402 0 1 21731 21738
mp 104 3125 21739
intro 21740
mp 10088 21723 21741
intro 21742
dne 21743
intro 21744
intro 21745
gen 21746
gen 21747
gen 21748
gen 21749
mp 1087 21585 21750
intro 21751
= 380 127
imp 21753 89
all 21754
imp 21755 89
imp 21756 1053
imp 21757 89
= 12439 359
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 12438 21763
imp 21764 89
imp 384 21760
imp 21766 89
imp 10771 89
imp 104 21768
= 358 359
imp 21770 89
all 21771
imp 21772 89
+ 395 112
= 21774 359
imp 21775 89
imp 21773 21776
imp 21777 89
+ 7854 127
= 21779 750
imp 21780 89
imp 2784 21781
imp 21782 89
imp 8285 89
imp 37 21784
imp 21785 89
imp 10454 21786
imp 21783 21787
+ 9413 359
= 21789 757
imp 21790 89
imp 8090 21791
imp 21792 89
imp 6761 89
imp 401 21794
imp 21795 89
imp 8277 21796
imp 21793 21797
all 21798
+ 2963 17
= 21800 902
imp 21801 89
imp 21200 21802
imp 21803 89
imp 3228 403
imp 21805 89
imp 8305 21806
imp 21804 21807
all 21808
all 21809
spec 21661 5 21673
spec 21810 112 21811
spec 21799 1 21812
spec 21788 17 21813
mp 21778 21814 3125
mp 21767 21815 3125
mp 21769 21816 21682
intro 21817
dne 21818
intro 21819
mp 384 3125 3125
mp 21759 21821 3125
intro 21822
mp 21767 21820 21823
mp 10771 3125 21824
intro 21825
gen 21826
mp 21761 3125 21827
intro 21828
dne 21829
intro 21830
mp 21762 3125 3125
intro 21832
intro 21833
mp 21764 3125 21834
intro 21835
dne 21836
mp 21762 21831 21837
intro 21838
mp 12438 3125 3125
intro 21840
intro 21841
mp 21764 3125 21842
intro 21843
dne 21844
mp 12438 21839 21845
intro 21846
imp 1328 2990
imp 610 21765
imp 21849 89
imp 21848 21850
mp 21849 3125 3125
intro 21852
intro 21853
mp 21851 3125 21854
intro 21855
dne 21856
mp 610 21857 11068
mp 21765 21847 21858
intro 21859
mp 21756 3125 3125
mp 1052 21861 3125
intro 21862
mp 21758 21860 21863
mp 37 3125 21864
intro 21865
gen 21866
mp 1054 3125 21867
intro 21868
dne 21869
intro 21870
mp 1055 3125 3125
intro 21872
intro 21873
mp 1057 3125 21874
intro 21875
dne 21876
mp 1055 21871 21877
intro 21878
mp 952 3125 3125
intro 21880
intro 21881
mp 1057 3125 21882
intro 21883
dne 21884
mp 952 21879 21885
intro 21886
mp 1059 3125 3125
intro 21888
intro 21889
mp 1061 3125 21890
intro 21891
dne 21892
mp 274 21893 10127
mp 1058 21887 21894
mp 104 3125 21895
intro 21896
mp 312 3125 3125
intro 21898
intro 21899
mp 324 3125 21900
intro 21901
dne 21902
mp 268 21903 3125
subst 1748 1 112 21904 3128
mp 1050 3125 3125
intro 21906
intro 21907
mp 1061 3125 21908
intro 21909
dne 21910
mp 268 21911 3125
subst 402 112 1 21905 21912
mp 104 3125 21913
intro 21914
mp 10088 21897 21915
intro 21916
dne 21917
intro 21918
intro 21919
gen 21920
gen 21921
gen 21922
gen 21923
mp 1068 21752 21924
intro 21925
imp 1158 89
all 21927
imp 21928 89
imp 1046 21929
all 21930
imp 1130 89
all 21932
imp 21933 89
ind 1046
spec 21932 51 3125
mp 520 21936 16636
intro 21937
mp 21934 21935 21938
imp 19223 89
all 21940
imp 21941 89
spec 21940 3123 3125
= 15898 8683
imp 21944 89
all 21945
imp 21946 89
+ 8688 9338
= 17 21948
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
imp 21947 21953
imp 21954 89
imp 21955 89
imp 19212 21956
imp 21957 89
imp 21958 89
imp 466 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 1208 21967
= 15970 1014
imp 21969 89
all 21970
imp 21971 89
+ 1019 15968
= 17 21973
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 21972 21978
imp 21979 89
imp 21980 89
imp 19234 21981
imp 21982 89
imp 21983 89
imp 466 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 1280 21992
all 21993
spec 1042 17 3125
spec 21994 5 21995
spec 21968 1 21996
mp 1000 21997 3125
mp 1039 21943 21998
intro 21999
mp 21942 3125 22000
intro 22001
gen 22002
mp 1045 3125 22003
intro 22004
dne 22005
intro 22006
gen 22007
mp 21931 21939 22008
gen 22009
mp 1048 21926 22010
intro 22011
* 127 750
s 22013
+ 22014 1
= 22015 8683
imp 22016 89
all 22017
imp 22018 89
+ 8688 22013
= 17 22020
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
imp 22019 22025
imp 22026 89
imp 22027 89
imp 19212 22028
imp 22029 89
imp 22030 89
imp 466 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
* 359 757
s 22040
+ 22041 1
= 22042 9585
imp 22043 89
all 22044
imp 22045 89
+ 9590 22040
= 17 22047
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
imp 22046 22052
imp 22053 89
imp 22054 89
imp 9579 22055
imp 22056 89
imp 22057 89
imp 466 22058
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
= 7 627
imp 22067 89
all 22068
imp 22069 89
* 1 627
+ 22071 5
= 750 22072
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
imp 22070 22077
imp 22078 89
imp 22079 485
imp 9576 22080
all 22081
all 22082
imp 22083 89
imp 22054 22084
imp 22085 89
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
all 22090
imp 766 485
imp 9614 22092
all 22093
all 22094
imp 22095 89
imp 12812 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
= 935 904
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 901 22109
imp 22110 89
imp 22111 485
imp 895 22112
all 22113
all 22114
imp 22115 89
imp 891 22116
imp 22117 89
imp 22118 89
all 22119
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
all 22124
all 22125
spec 927 5 3125
spec 22126 1 22127
spec 925 231 22128
spec 22104 19851 22129
* 750 902
s 22131
+ 22132 1
= 22133 9623
imp 22134 89
all 22135
imp 22136 89
+ 9628 22131
= 17 22138
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 22137 22143
imp 22144 89
imp 22145 89
imp 9617 22146
imp 22147 89
imp 22148 89
imp 466 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
* 757 935
s 22158
+ 22159 1
= 22160 9662
imp 22161 89
all 22162
imp 22163 89
+ 9667 22158
= 17 22165
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
imp 22164 22170
imp 22171 89
imp 22172 89
imp 9659 22173
imp 22174 89
imp 22175 89
imp 466 22176
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
= 112 459
imp 22185 89
all 22186
imp 22187 89
imp 22188 89
imp 457 22189
imp 22190 89
= 359 2257
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
imp 2256 22196
imp 22197 89
imp 21037 22198
imp 9614 22199
all 22200
all 22201
= 112 22138
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
imp 22137 22207
imp 22208 89
imp 22209 89
imp 22202 22210
imp 22211 89
imp 22212 89
imp 22191 22213
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
spec 22182 5 3125
spec 22216 1 3125
= 451 9374
imp 22221 89
all 22222
imp 22223 89
+ 21488 51
= 127 22225
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 22224 22230
imp 22231 89
= 219 1001
imp 22233 89
all 22234
imp 22235 89
= 219 2601
imp 22237 89
all 22238
imp 22239 89
= 7 9426
imp 22241 89
all 22242
imp 22243 89
* 1 9426
+ 22245 5
= 359 22246
imp 22247 89
all 22248
imp 22249 89
imp 22250 89
imp 22244 22251
imp 22252 89
imp 22253 21481
imp 22240 22254
spec 22082 0 3125
spec 22255 51 22256
spec 229 359 3125
mp 22236 22257 22258
mp 22232 22259 3125
mp 466 3125 22260
imp 4589 89
* 489 359
s 22263
= 1253 22264
imp 22265 89
all 22266
imp 22267 89
* 1 22264
+ 22269 1251
= 750 22270
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
imp 22268 22275
imp 22276 89
+ 489 1
= 22278 1414
imp 22279 89
all 22280
imp 22281 89
= 2097 1478
imp 22283 89
all 22284
imp 22285 89
* 2096 750
s 22287
= 7 22288
imp 22289 89
all 22290
imp 22291 89
* 1 22288
+ 22293 5
= 757 22294
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
imp 22292 22299
imp 22300 89
* 2096 127
s 22302
= 7 22303
imp 22304 89
all 22305
imp 22306 89
* 1 22303
+ 22308 5
= 359 22309
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
imp 22307 22314
imp 22315 89
imp 22301 22316
imp 22286 22317
* 1 902
imp 911 22079
imp 9656 22320
all 22321
spec 22322 6 3125
spec 22318 22319 22323
= 2097 6
imp 22325 89
all 22326
imp 22327 89
imp 9351 22328
spec 175 6 3125
spec 22329 757 22330
mp 1585 22331 3125
mp 22282 22324 22332
* 231 750
s 22334
= 7 22335
imp 22336 89
all 22337
imp 22338 89
* 1 22335
+ 22340 5
= 757 22341
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 22339 22346
imp 22347 89
= 2252 22288
imp 22349 89
all 22350
imp 22351 89
+ 22293 2250
= 757 22353
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
imp 22352 22358
imp 22359 89
imp 22348 22360
imp 21647 22361
* 489 757
s 22363
= 9513 22364
imp 22365 89
all 22366
imp 22367 89
* 1 22364
+ 22369 9511
= 902 22370
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
imp 22368 22375
imp 22376 89
imp 911 22377
imp 2563 22378
all 22379
spec 22380 5 3125
spec 22362 1 22381
mp 1585 22382 3125
all 22322
imp 9710 945
all 22385
all 22386
= 380 1478
imp 22388 89
all 22389
imp 22390 89
imp 837 22348
imp 22391 22392
imp 22387 22393
= 169 3389
imp 22395 89
all 22396
imp 22397 89
* 168 935
s 22399
= 7 22400
imp 22401 89
all 22402
imp 22403 89
* 1 22400
+ 22405 5
= 1416 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22404 22411
imp 22412 89
imp 22413 911
imp 22398 22414
all 22415
all 22416
imp 22079 911
imp 9656 22418
imp 22417 22419
all 22420
* 168 1416
s 22422
= 7 22423
imp 22424 89
all 22425
imp 22426 89
* 1 22423
+ 22428 5
= 1469 22429
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 22427 22434
imp 22435 89
imp 22436 944
imp 749 22437
all 22438
all 22439
imp 766 944
imp 952 22441
imp 22440 22442
all 22443
all 22444
* 168 1469
s 22446
= 7 22447
imp 22448 89
all 22449
imp 22450 89
* 1 22447
+ 22452 5
= 1390 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22451 22458
imp 22459 89
= 1416 759
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 756 22465
imp 22466 89
imp 22460 22467
imp 749 22468
all 22469
all 22470
= 902 856
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
imp 854 22476
imp 22477 89
imp 22478 22413
imp 952 22479
imp 22471 22480
all 22481
all 22482
all 22483
* 168 1390
s 22485
= 7 22486
imp 22487 89
all 22488
imp 22489 89
* 1 22486
+ 22491 5
= 1648 22492
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 22490 22497
imp 22498 89
imp 22499 766
imp 749 22500
all 22501
all 22502
imp 959 22436
imp 952 22504
imp 22503 22505
all 22506
all 22507
all 22508
all 22509
= 2815 937
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
imp 934 22515
imp 22516 89
imp 22517 766
imp 749 22518
all 22519
all 22520
= 1390 759
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 756 22526
imp 22527 89
imp 959 22528
imp 952 22529
imp 22521 22530
all 22531
all 22532
all 22533
all 22534
all 22535
spec 968 359 3125
spec 22536 127 22537
spec 22510 112 22538
spec 22484 17 22539
spec 22445 2601 22540
spec 22421 5 22541
spec 22394 1 22542
mp 22384 22543 3125
mp 9576 22544 3125
mp 485 22545 3125
mp 22079 22383 22546
mp 22277 22333 22547
intro 22548
= 25 902
imp 22550 89
all 22551
imp 22552 89
imp 403 9351
imp 121 22554
spec 210 5 3125
spec 22555 757 22556
spec 11944 757 11945
mp 9576 22558 3125
mp 22553 22557 22559
mp 22262 22560 3125
mp 1585 22549 22561
mp 1265 3125 22562
intro 22563
* 17 1416
s 22565
+ 22566 1
* 15579 127
s 22568
= 22567 22569
imp 22570 89
all 22571
imp 22572 89
* 1 22569
+ 22574 22565
= 359 22575
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 22573 22580
imp 22581 89
subst 331 5 757 3125 10205
* 9730 127
s 22584
= 2252 22585
imp 22586 89
all 22587
imp 22588 89
* 1 22585
+ 22590 2250
= 359 22591
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
imp 22589 22596
imp 22597 89
* 1414 112
s 22599
= 7 22600
imp 22601 89
all 22602
imp 22603 89
* 1 22600
+ 22605 5
= 127 22606
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 22604 22611
imp 22612 89
= 7815 22600
imp 22614 89
all 22615
imp 22616 89
+ 22605 757
= 127 22618
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
imp 22617 22623
imp 22624 89
* 1478 127
s 22626
= 1415 22627
imp 22628 89
all 22629
imp 22630 89
* 1 22627
+ 22632 902
= 359 22633
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
imp 22631 22638
imp 22639 89
= 7 22627
imp 22641 89
all 22642
imp 22643 89
+ 22632 5
= 359 22645
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
imp 22644 22650
imp 22651 89
imp 22652 16821
imp 22640 22653
* 1417 359
s 22655
= 169 22656
imp 22657 89
all 22658
imp 22659 89
* 1 22656
+ 22661 17
= 750 22662
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
imp 22660 22667
imp 22668 89
= 7 22656
imp 22670 89
all 22671
imp 22672 89
+ 22661 5
= 750 22674
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 22673 22679
imp 22680 89
imp 22681 104
imp 22669 22682
all 22683
= 169 22335
imp 22685 89
all 22686
imp 22687 89
+ 22340 17
= 757 22689
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
imp 22688 22694
imp 22695 89
imp 22348 104
imp 22696 22697
all 22698
all 22699
= 902 704
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 702 22705
imp 22706 89
= 902 830
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 829 22712
imp 22713 89
imp 22714 104
imp 22707 22715
all 22716
all 22717
all 22718
spec 843 112 3125
spec 22719 17 22720
spec 22700 757 22721
spec 22684 750 22722
spec 22654 1 22723
* 1414 359
s 22725
= 7815 22726
imp 22727 89
all 22728
imp 22729 89
* 1 22726
+ 22731 757
= 750 22732
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
imp 22730 22737
imp 22738 89
= 1415 1414
imp 22740 89
all 22741
imp 22742 89
= 2899 1478
imp 22744 89
all 22745
imp 22746 89
* 1478 750
s 22748
= 7 22749
imp 22750 89
all 22751
imp 22752 89
* 1 22749
+ 22754 5
= 757 22755
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
imp 22753 22760
imp 22761 89
imp 22762 22652
imp 22747 22763
spec 22322 757 3125
spec 22764 750 22765
spec 92 2601 3125
mp 22743 22766 22767
mp 22739 22768 3125
mp 22625 22724 22769
= 169 667
imp 22771 89
all 22772
imp 22773 89
* 1 667
+ 22775 17
= 359 22776
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
imp 22774 22781
imp 22782 89
subst 22783 5 757 3125 3125
mp 22613 22770 22784
subst 22598 750 1 22785 3125
subst 22582 757 5 22583 22786
mp 1265 3125 22787
intro 22788
mp 22262 22564 22789
intro 22790
dne 22791
intro 22792
intro 22793
gen 22794
gen 22795
mp 9579 3125 22796
mp 22054 22797 3125
intro 22798
mp 22057 22261 22799
intro 22800
mp 22060 22220 22801
intro 22802
mp 22218 22219 22803
intro 22804
intro 22805
mp 22083 3125 3125
intro 22807
intro 22808
mp 22085 3125 22809
intro 22810
dne 22811
mp 22083 22806 22812
intro 22813
mp 22054 3125 3125
intro 22815
intro 22816
mp 22085 3125 22817
intro 22818
dne 22819
mp 22054 22814 22820
intro 22821
mp 22086 22822 3125
mp 22184 3125 22823
intro 22824
gen 22825
mp 22088 3125 22826
intro 22827
dne 22828
mp 22157 3125 22829
intro 22830
gen 22831
mp 22091 22130 22832
intro 22833
dne 22834
intro 22835
mp 891 3125 3125
intro 22837
intro 22838
mp 990 3125 22839
intro 22840
dne 22841
mp 891 22836 22842
intro 22843
mp 988 3125 3125
intro 22845
intro 22846
mp 990 3125 22847
intro 22848
dne 22849
mp 988 22844 22850
intro 22851
mp 991 3125 3125
intro 22853
intro 22854
mp 993 3125 22855
intro 22856
dne 22857
mp 991 22852 22858
intro 22859
mp 993 3125 21433
intro 22861
dne 22862
mp 466 22860 22863
intro 22864
mp 994 22865 3125
mp 22066 3125 22866
intro 22867
gen 22868
mp 996 3125 22869
intro 22870
dne 22871
mp 22039 3125 22872
intro 22873
gen 22874
mp 999 3125 22875
intro 22876
dne 22877
intro 22878
gen 22879
gen 22880
gen 22881
mp 1043 22012 22882
intro 22883
* 231 757
s 22885
= 7 22886
imp 22887 89
all 22888
imp 22889 89
* 1 22886
+ 22891 5
= 902 22892
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
imp 22890 22897
imp 22898 89
imp 22899 89
all 22900
imp 944 89
all 22902
imp 22903 89
= 1416 478
imp 22905 89
all 22906
imp 22907 89
imp 22908 89
imp 476 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
all 22914
spec 589 750 3125
spec 22915 359 22916
spec 22904 5 22917
= 169 22886
imp 22919 89
all 22920
imp 22921 89
+ 22891 17
= 902 22923
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
imp 22922 22928
imp 22929 89
* 357 902
s 22931
= 7 22932
imp 22933 89
all 22934
imp 22935 89
* 1 22932
+ 22937 5
= 935 22938
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
imp 22936 22943
imp 22944 89
* 357 750
s 22946
= 169 22947
imp 22948 89
all 22949
imp 22950 89
* 1 22947
+ 22952 17
= 757 22953
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 22951 22958
imp 22959 89
= 7 22947
imp 22961 89
all 22962
imp 22963 89
+ 22952 5
= 757 22965
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
imp 22964 22970
imp 22971 89
imp 22972 104
imp 22960 22973
* 360 757
s 22975
= 169 22976
imp 22977 89
all 22978
imp 22979 89
* 1 22976
+ 22981 17
= 902 22982
imp 22983 89
all 22984
imp 22985 89
imp 22986 89
imp 22980 22987
imp 22988 89
= 7 22976
imp 22990 89
all 22991
imp 22992 89
+ 22981 5
= 902 22994
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 22993 22999
imp 23000 89
imp 23001 104
imp 22989 23002
all 23003
* 231 902
s 23005
= 169 23006
imp 23007 89
all 23008
imp 23009 89
* 1 23006
+ 23011 17
= 935 23012
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 23010 23017
imp 23018 89
= 7 23006
imp 23020 89
all 23021
imp 23022 89
+ 23011 5
= 935 23024
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
imp 23023 23029
imp 23030 89
imp 23031 104
imp 23019 23032
all 23033
all 23034
= 1416 704
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
imp 702 23040
imp 23041 89
= 1416 830
imp 23043 89
all 23044
imp 23045 89
imp 23046 89
imp 829 23047
imp 23048 89
imp 23049 104
imp 23042 23050
all 23051
all 23052
all 23053
spec 843 359 3125
spec 23054 127 23055
spec 23035 17 23056
spec 23004 1 23057
spec 22974 5 23058
imp 22945 22972
imp 21773 23060
imp 895 22414
all 23062
spec 23063 17 3125
spec 23061 1 23064
mp 21756 23065 3125
mp 22899 23066 3125
mp 21155 23059 23067
mp 21325 23068 3125
subst 22945 1 5 23069 3125
mp 22930 3125 23070
intro 23071
gen 23072
mp 22901 22918 23073
intro 23074
dne 23075
intro 23076
intro 23077
intro 23078
gen 23079
gen 23080
gen 23081
gen 23082
gen 23083
gen 23084
gen 23085
mp 969 22884 23086
intro 23087
imp 614 556
imp 223 23089
all 23090
+ 359 17
+ 23092 1
= 23093 5
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
imp 23091 23098
imp 23099 89
imp 23100 89
imp 223 23101
imp 23102 89
imp 23103 89
all 23104
+ 750 112
+ 23106 1
= 23107 5
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
imp 559 23112
imp 23113 89
imp 23114 89
imp 223 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
spec 569 113 3125
spec 23120 5 23121
imp 944 485
imp 1162 23123
all 23124
all 23125
imp 23126 89
imp 1232 23127
imp 23128 89
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
all 23133
imp 23134 89
imp 911 863
imp 895 23136
all 23137
all 23138
imp 23139 89
all 23140
imp 2296 556
imp 223 23142
all 23143
imp 944 863
imp 1162 23145
all 23146
all 23147
imp 23148 89
all 23149
imp 23150 89
imp 13102 23151
imp 23144 23152
imp 223 23153
imp 22413 863
imp 749 23155
all 23156
all 23157
imp 23158 89
all 23159
imp 23160 89
imp 8052 23161
imp 559 23162
imp 223 23163
all 23164
= 1469 759
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 756 23170
imp 23171 89
imp 23172 863
imp 749 23173
all 23174
all 23175
imp 23176 89
all 23177
imp 23178 89
imp 21204 23179
imp 559 23180
imp 223 23181
all 23182
all 23183
spec 876 127 3125
spec 23184 112 23185
spec 23165 17 23186
spec 23154 1 23187
mp 223 23188 3125
mp 23091 23189 3125
= 2244 23092
imp 23191 89
all 23192
imp 23193 89
= 8043 23106
imp 23195 89
all 23196
imp 23197 89
imp 23111 13102
imp 23198 23199
= 8048 17
imp 23201 89
all 23202
imp 23203 89
imp 108 8052
imp 23204 23205
all 23206
spec 125 127 3125
spec 23207 14124 23208
spec 23200 1 23209
= 14124 14124
spec 23192 5 3125
refl 14124
law 23213
mp 23211 23212 23214
intro 23215
mp 23194 23210 23216
mp 23097 23217 3125
mp 11037 23190 23218
imp 22413 485
imp 1585 23220
all 23221
all 23222
imp 23223 89
imp 1604 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
* 360 112
s 23233
= 358 23234
imp 23235 89
all 23236
imp 23237 89
* 1 23234
+ 23239 127
= 5 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 23238 23245
imp 23246 89
= 127 22072
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 22070 23252
imp 23253 89
= 112 22072
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
imp 22070 23259
imp 23260 89
imp 23254 23261
imp 1162 23262
all 23263
all 23264
imp 23265 89
imp 23247 23266
imp 23267 89
imp 23268 89
all 23269
imp 2296 662
imp 223 23271
all 23272
imp 8070 735
imp 223 23274
all 23275
* 1001 127
s 23277
= 169 23278
imp 23279 89
all 23280
imp 23281 89
* 1 23278
+ 23283 17
= 5 23284
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
imp 23282 23289
imp 23290 89
= 359 759
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
imp 756 23296
imp 23297 89
imp 23298 773
imp 1585 23299
all 23300
all 23301
imp 23302 89
imp 23291 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 552 23308
imp 23276 23309
imp 274 23310
imp 552 618
imp 223 23312
all 23313
= 5 21318
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
imp 21317 23319
imp 23320 89
= 750 904
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
imp 901 23326
imp 23327 89
= 112 904
imp 23329 89
all 23330
imp 23331 89
imp 23332 89
imp 901 23333
imp 23334 89
imp 23328 23335
imp 749 23336
all 23337
all 23338
imp 23339 89
imp 23321 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 614 23345
imp 23314 23346
imp 610 23347
all 23348
spec 789 1 3125
spec 788 5 23350
spec 23349 112 23351
spec 23311 17 23352
mp 301 23353 3125
mp 23273 23354 3125
= 23107 17
imp 23356 89
all 23357
imp 23358 89
= 113 23106
imp 23360 89
all 23361
imp 23362 89
+ 757 127
= 128 23364
imp 23365 89
all 23366
imp 23367 89
+ 23364 1
= 23369 5
imp 23370 89
all 23371
imp 23372 89
imp 23373 848
imp 23368 23374
spec 13111 23092 13112
spec 23375 5 23376
+ 17 359
= 23378 23092
spec 23361 359 3125
spec 14162 359 14163
mp 23379 23380 23381
intro 23382
mp 23363 23377 23383
mp 23359 23384 3125
mp 117 23355 23385
imp 22436 485
imp 2597 23387
all 23388
all 23389
imp 23390 89
imp 10537 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
spec 23397 1 3125
imp 944 23261
imp 1162 23401
all 23402
all 23403
imp 23404 89
imp 23247 23405
imp 23406 89
spec 23227 17 3125
mp 23247 3125 3125
= 359 22341
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
imp 22339 23414
imp 23415 89
= 127 22341
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 22339 23421
imp 23422 89
imp 23416 23423
imp 21200 23424
= 359 904
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
imp 901 23430
imp 23431 89
imp 23328 23432
imp 2597 23433
all 23434
spec 23435 5 3125
spec 23425 1 23436
mp 1162 23437 3125
* 231 935
s 23439
= 7 23440
imp 23441 89
all 23442
imp 23443 89
* 1 23440
+ 23445 5
= 1416 23446
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
imp 23444 23451
imp 23452 89
imp 23453 23416
imp 21200 23454
imp 22436 23328
imp 2597 23456
all 23457
spec 23458 5 3125
spec 23455 1 23459
mp 1162 23460 3125
mp 944 23461 3125
mp 23254 23438 23462
intro 23463
intro 23464
gen 23465
gen 23466
mp 23404 23409 23467
intro 23468
mp 23407 23408 23469
intro 23470
mp 23229 23400 23471
intro 23472
intro 23473
mp 23265 3125 3125
intro 23475
intro 23476
mp 23267 3125 23477
intro 23478
dne 23479
mp 23265 23474 23480
intro 23481
intro 23409
intro 23483
mp 23267 3125 23484
intro 23485
dne 23486
mp 23247 23482 23487
intro 23488
mp 23268 23489 3125
mp 23399 3125 23490
intro 23491
gen 23492
mp 23270 23386 23493
intro 23494
dne 23495
mp 23232 3125 23496
intro 23497
gen 23498
mp 23141 23219 23499
intro 23500
dne 23501
intro 23502
mp 23097 3125 3125
intro 23504
intro 23505
mp 23099 3125 23506
intro 23507
dne 23508
mp 23097 23503 23509
intro 23510
mp 23091 3125 3125
intro 23512
intro 23513
mp 23099 3125 23514
intro 23515
dne 23516
mp 23091 23511 23517
intro 23518
mp 23100 3125 3125
intro 23520
intro 23521
mp 23102 3125 23522
intro 23523
dne 23524
mp 23100 23519 23525
intro 23526
intro 16568
intro 23528
mp 23102 3125 23529
intro 23530
dne 23531
mp 223 23527 23532
intro 23533
mp 23103 23534 3125
mp 23135 3125 23535
intro 23536
gen 23537
mp 23105 23122 23538
intro 23539
dne 23540
gen 23541
gen 23542
gen 23543
gen 23544
mp 928 23088 23545
intro 23546
imp 911 23261
imp 12438 23548
all 23549
all 23550
imp 23551 89
all 23552
imp 23553 89
imp 552 23554
all 23555
spec 23555 5 3125
mp 9445 23557 9560
intro 23558
= 169 357
imp 23560 89
all 23561
imp 23562 89
imp 23563 23548
all 23564
all 23565
imp 23566 89
all 23567
imp 23568 89
imp 253 23569
imp 23555 23570
all 23571
= 2 17
imp 23573 89
all 23574
imp 23575 89
imp 470 864
all 23577
all 23578
imp 23579 89
all 23580
imp 23581 89
imp 23576 23582
ind 23555
= 0 478
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
imp 476 23589
imp 23590 89
imp 22079 23591
imp 470 23592
all 23593
all 23594
spec 23580 0 3125
= 169 17
imp 23597 89
all 23598
imp 23599 89
spec 181 5 3125
= 380 0
imp 23602 89
all 23603
imp 23604 89
imp 97 9351
imp 23605 23606
spec 9360 0 9361
spec 23607 5 23608
mp 470 23609 3125
spec 97 5 3125
mp 23576 23610 23611
mp 23600 23601 23612
intro 23613
dne 23614
intro 23615
intro 23616
gen 23617
gen 23618
mp 23595 23596 23619
intro 23620
intro 23621
mp 23583 23584 23622
= 169 360
imp 23624 89
all 23625
imp 23626 89
imp 944 773
imp 23627 23628
all 23629
all 23630
imp 23631 89
all 23632
imp 23633 89
imp 22348 89
all 23635
imp 911 89
all 23637
imp 23638 89
= 935 478
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
imp 476 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
all 23649
spec 589 359 3125
spec 23650 127 23651
spec 23639 5 23652
imp 22413 23335
imp 1005 23654
all 23655
all 23656
imp 23657 89
all 23658
imp 23659 89
* 357 359
s 23661
= 169 23662
imp 23663 89
all 23664
imp 23665 89
* 1 23662
+ 23667 17
= 5 23668
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
imp 23666 23673
imp 23674 89
imp 23432 23335
imp 895 23676
all 23677
all 23678
imp 23679 89
imp 23675 23680
imp 23681 89
imp 23682 89
all 23683
= 59 750
imp 23685 89
all 23686
imp 23687 89
imp 2296 23688
imp 223 23689
all 23690
* 360 750
s 23692
= 169 23693
imp 23694 89
all 23695
imp 23696 89
* 1 23693
+ 23698 17
= 5 23699
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
imp 23697 23704
imp 23705 89
= 750 937
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
imp 934 23711
imp 23712 89
= 112 937
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 934 23718
imp 23719 89
imp 23713 23720
imp 1162 23721
all 23722
all 23723
imp 23724 89
imp 23706 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 2296 23730
imp 23691 23731
imp 2230 23732
= 59 757
imp 23734 89
all 23735
imp 23736 89
imp 552 23737
imp 223 23738
all 23739
= 5 22923
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
imp 22922 23745
imp 23746 89
= 757 22406
imp 23748 89
all 23749
imp 23750 89
imp 23751 89
imp 22404 23752
imp 23753 89
= 112 22406
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 22404 23759
imp 23760 89
imp 23754 23761
imp 749 23762
all 23763
all 23764
imp 23765 89
imp 23747 23766
imp 23767 89
imp 23768 89
all 23769
imp 23770 89
imp 8070 23771
imp 23740 23772
imp 1451 23773
all 23774
= 902 759
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
imp 756 23780
imp 23781 89
imp 23782 773
imp 749 23783
all 23784
all 23785
imp 23786 89
imp 745 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 552 23792
imp 738 23793
imp 274 23794
all 23795
all 23796
spec 789 5 3125
spec 23797 112 23798
spec 23775 17 23799
spec 23733 1 23800
mp 610 23801 3125
imp 12543 23688
imp 223 23803
spec 23804 1 3125
mp 223 23805 3125
imp 11037 108
imp 13282 23807
spec 124 112 16159
spec 23808 359 23809
mp 614 23810 3125
mp 13098 23811 3125
mp 8070 23806 23812
intro 23813
intro 23814
gen 23815
mp 621 23802 23816
= 8048 127
imp 23818 89
all 23819
imp 23820 89
imp 21204 108
imp 22553 23822
spec 124 750 16159
spec 23823 112 23824
* 357 757
s 23826
= 7 23827
imp 23828 89
all 23829
imp 23830 89
* 1 23827
+ 23832 5
= 902 23833
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
imp 23831 23838
imp 23839 89
imp 23840 12833
imp 944 12876
all 23842
= 8 1416
imp 23844 89
all 23845
imp 23846 89
imp 22911 23847
all 23848
all 23849
spec 794 750 3125
spec 23850 359 23851
spec 23843 17 23852
spec 23841 1 23853
mp 22348 23854 3125
mp 12543 23825 23855
mp 23821 23856 3125
mp 614 23817 23857
imp 22436 23720
imp 8677 23859
all 23860
all 23861
imp 23862 89
all 23863
imp 23864 89
spec 23863 1 3125
imp 4180 89
= 380 757
imp 23868 89
all 23869
imp 23870 89
= 750 23024
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 23023 23876
imp 23877 89
= 127 23024
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
imp 23023 23883
imp 23884 89
imp 23878 23885
imp 23871 23886
= 359 22406
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
imp 22404 23892
imp 23893 89
imp 23754 23894
imp 1585 23895
all 23896
spec 23897 5 3125
spec 23887 1 23898
mp 895 23899 3125
* 231 1416
s 23901
= 7 23902
imp 23903 89
all 23904
imp 23905 89
* 1 23902
+ 23907 5
= 1469 23908
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
imp 23906 23913
imp 23914 89
imp 23915 23878
imp 23871 23916
imp 22460 23754
imp 1585 23918
all 23919
spec 23920 5 3125
spec 23917 1 23921
mp 895 23922 3125
mp 22413 23923 3125
mp 23432 23900 23924
intro 23925
spec 22555 359 22556
spec 11944 359 11945
mp 1005 23928 3125
mp 13122 23927 23929
mp 23867 23930 3125
mp 895 23926 23931
mp 23335 3125 23932
intro 23933
* 6 902
s 23935
= 169 23936
imp 23937 89
all 23938
imp 23939 89
* 1 23936
+ 23941 17
= 127 23942
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 23940 23947
imp 23948 89
subst 331 5 359 3125 10205
* 1001 935
s 23951
= 7 23952
imp 23953 89
all 23954
imp 23955 89
* 1 23952
+ 23957 5
= 1416 23958
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
imp 23956 23963
imp 23964 89
* 2601 902
s 23966
= 7 23967
imp 23968 89
all 23969
imp 23970 89
* 1 23967
+ 23972 5
= 127 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
imp 23971 23978
imp 23979 89
= 358 23952
imp 23981 89
all 23982
imp 23983 89
+ 23957 127
= 1416 23985
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
imp 23984 23990
imp 23991 89
* 2601 1416
s 23993
= 1589 23994
imp 23995 89
all 23996
imp 23997 89
* 1 23994
+ 23999 359
= 1469 24000
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
imp 23998 24005
imp 24006 89
= 7 23994
imp 24008 89
all 24009
imp 24010 89
+ 23999 5
= 1469 24012
imp 24013 89
all 24014
imp 24015 89
imp 24016 89
imp 24011 24017
imp 24018 89
imp 24019 8285
imp 24007 24020
* 1414 1469
s 24022
= 169 24023
imp 24024 89
all 24025
imp 24026 89
* 1 24023
+ 24028 17
= 1390 24029
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 24027 24034
imp 24035 89
= 7 24023
imp 24037 89
all 24038
imp 24039 89
+ 24028 5
= 1390 24041
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
imp 24040 24046
imp 24047 89
imp 24048 104
imp 24036 24049
all 24050
* 231 1390
s 24052
= 169 24053
imp 24054 89
all 24055
imp 24056 89
* 1 24053
+ 24058 17
= 1648 24059
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
imp 24057 24064
imp 24065 89
= 7 24053
imp 24067 89
all 24068
imp 24069 89
+ 24058 5
= 1648 24071
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 24070 24076
imp 24077 89
imp 24078 104
imp 24066 24079
all 24080
all 24081
= 2815 704
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
imp 702 24087
imp 24088 89
= 2815 830
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 829 24094
imp 24095 89
imp 24096 104
imp 24089 24097
all 24098
all 24099
all 24100
spec 843 935 3125
spec 24101 902 24102
spec 24082 359 24103
spec 24051 112 24104
spec 24021 1 24105
mp 23992 24106 3125
mp 23965 24107 3125
subst 23980 112 1 24108 3125
intro 24109
* 6 1416
s 24111
= 169 24112
imp 24113 89
all 24114
imp 24115 89
* 1 24112
+ 24117 17
= 1469 24118
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
imp 24116 24123
imp 24124 89
subst 2694 359 5 23950 8077
subst 24125 5 359 24126 3125
mp 23965 24110 24127
subst 23949 359 5 23950 24128
mp 23335 3125 24129
intro 24130
mp 23867 23934 24131
intro 24132
dne 24133
intro 24134
intro 24135
gen 24136
gen 24137
mp 23657 23866 24138
intro 24139
intro 24140
mp 23679 3125 3125
intro 24142
intro 24143
mp 23681 3125 24144
intro 24145
dne 24146
mp 23679 24141 24147
intro 24148
mp 23675 3125 3125
intro 24150
intro 24151
mp 23681 3125 24152
intro 24153
dne 24154
mp 23675 24149 24155
intro 24156
mp 23682 24157 3125
mp 23865 3125 24158
intro 24159
gen 24160
mp 23684 23858 24161
intro 24162
dne 24163
mp 23660 3125 24164
intro 24165
gen 24166
mp 23636 23653 24167
intro 24168
dne 24169
mp 23634 3125 24170
intro 24171
gen 24172
mp 23553 16490 24173
intro 24174
dne 24175
intro 24176
= 25 168
imp 24178 89
all 24179
imp 24180 89
imp 186 108
imp 24181 24182
spec 124 193 16159
spec 24183 17 24184
spec 102 1 3125
mp 102 24185 24186
mp 253 24187 3125
mp 552 24177 24188
intro 24189
intro 24190
gen 24191
mp 23572 23623 24192
mp 23556 23559 24193
intro 24194
intro 24195
intro 24196
gen 24197
gen 24198
gen 24199
gen 24200
mp 877 23547 24201
intro 24202
+ 712 5
= 24204 359
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
imp 829 24209
imp 24210 89
+ 712 17
= 24212 359
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
imp 702 24217
imp 24218 89
= 380 23662
imp 24220 89
all 24221
imp 24222 89
* 23662 1
+ 24224 112
= 24225 750
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
imp 24223 24230
imp 24231 89
= 7 23662
imp 24233 89
all 24234
imp 24235 89
+ 24224 5
= 24237 750
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
imp 24236 24242
imp 24243 89
imp 24244 402
imp 24232 24245
* 23693 1
+ 24247 17
= 24248 757
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 23697 24253
imp 24254 89
= 7 23693
imp 24256 89
all 24257
imp 24258 89
+ 24247 5
= 24260 757
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 24259 24265
imp 24266 89
imp 24267 104
imp 24255 24268
all 24269
= 800 902
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
imp 799 24275
imp 24276 89
= 237 902
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 235 24282
imp 24283 89
imp 24284 104
imp 24277 24285
all 24286
all 24287
spec 819 127 3125
spec 24288 471 24289
spec 24270 5 24290
spec 24246 1 24291
+ 23667 5
= 750 24293
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
imp 24236 24298
imp 24299 89
imp 24300 24244
* 752 1
+ 24302 5
= 24303 757
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 756 24308
imp 24309 89
imp 766 24310
all 24311
= 902 478
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
imp 476 24317
imp 24318 89
= 572 902
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
imp 476 24324
imp 24325 89
imp 24319 24326
all 24327
all 24328
spec 824 127 3125
spec 24329 112 24330
spec 24312 17 24331
spec 24301 5 24332
mp 711 24333 3125
mp 24219 24292 24334
spec 24301 1 24332
mp 837 24336 3125
mp 24211 24335 24337
intro 24338
intro 24339
gen 24340
gen 24341
gen 24342
gen 24343
gen 24344
mp 844 24203 24345
intro 24346
mp 476 3125 3125
intro 24348
intro 24349
mp 484 3125 24350
intro 24351
dne 24352
mp 476 3125 24353
mp 482 3125 3125
intro 24355
intro 24356
mp 484 3125 24357
intro 24358
dne 24359
spec 24214 1 3125
* 670 5
+ 24362 17
= 24363 1
subst 2699 127 478 3125 13169
= 24363 42
= 712 703
spec 66 472 3125
spec 24367 1 24368
refl 572
law 24370
subst 24366 571 477 24369 24371
subst 24364 478 127 24365 24372
mp 573 24361 24373
intro 24374
mp 24216 3125 24375
intro 24376
gen 24377
mp 481 24360 24378
intro 24379
dne 24380
mp 576 24354 24381
intro 24382
intro 24383
gen 24384
gen 24385
gen 24386
gen 24387
mp 825 24347 24388
intro 24389
imp 370 89
all 24391
+ 365 17
= 366 24393
= 10968 14161
imp 24395 10791
= 10063 13
imp 24397 21626
all 24398
spec 46 112 3125
spec 24399 17 24400
spec 24396 365 24401
+ 21014 127
= 24403 1
* 360 1
+ 24405 112
+ 21014 112
= 24406 24407
spec 12636 1 12637
= 380 360
imp 24410 89
all 24411
imp 24412 89
= 358 1001
imp 24414 89
all 24415
imp 24416 89
+ 1182 112
= 24418 750
+ 24405 127
= 24420 750
imp 24421 204
imp 24419 24422
imp 24417 24423
= 1589 2601
imp 24425 89
all 24426
imp 24427 89
+ 1590 127
= 24429 757
* 1001 1
+ 24431 359
= 24432 757
imp 24433 204
imp 24430 24434
imp 24428 24435
all 24436
= 1477 1414
imp 24438 89
all 24439
imp 24440 89
+ 2602 359
= 24442 902
* 2601 1
+ 24444 17
= 24445 902
imp 24446 204
imp 24443 24447
imp 24441 24448
all 24449
all 24450
= 358 1478
imp 24452 89
all 24453
imp 24454 89
+ 2567 112
= 24456 935
* 1414 1
+ 24458 17
= 24459 935
imp 24460 204
imp 24457 24461
imp 24455 24462
all 24463
all 24464
all 24465
= 366 1416
= 369 1416
imp 24468 204
imp 24467 24469
imp 364 24470
all 24471
all 24472
all 24473
all 24474
spec 378 359 3125
spec 24475 127 24476
spec 24466 17 24477
spec 24451 112 24478
spec 24437 1 24479
spec 24424 5 24480
mp 24413 24481 3125
mp 370 24482 3125
mp 367 24483 3125
mp 108 24409 24484
= 1589 1001
imp 24486 89
all 24487
imp 24488 89
= 24403 750
= 24406 750
imp 24491 552
imp 24490 24492
imp 24489 24493
= 1477 2601
imp 24495 89
all 24496
imp 24497 89
+ 1590 359
= 24499 757
+ 24431 127
= 24501 757
imp 24502 204
imp 24500 24503
imp 24498 24504
all 24505
= 7815 1414
imp 24507 89
all 24508
imp 24509 89
+ 2602 750
= 24511 902
imp 24512 24447
imp 24510 24513
all 24514
all 24515
spec 24466 112 24477
spec 24516 17 24517
spec 24506 5 24518
spec 24494 1 24519
mp 364 24520 3125
mp 367 24521 3125
mp 370 24522 3125
mp 204 24485 24523
subst 331 5 1 24524 10205
subst 1748 1 5 24525 3128
refl 24393
law 24527
subst 24408 5 1 24526 24528
= 1 24418
refl 369
law 24531
subst 24530 369 359 3125 24532
subst 3236 369 24393 24529 24533
subst 24404 359 24393 24534 3125
mp 24394 24402 24535
mp 10771 3125 24536
intro 24537
gen 24538
mp 24392 3125 24539
intro 24540
dne 24541
mp 37 3125 24542
intro 24543
gen 24544
mp 803 3125 24545
intro 24546
dne 24547
intro 24548
mp 811 3125 3125
intro 24550
intro 24551
mp 813 3125 24552
intro 24553
dne 24554
mp 811 24549 24555
intro 24556
mp 235 3125 3125
intro 24558
intro 24559
mp 813 3125 24560
intro 24561
dne 24562
mp 235 24557 24563
intro 24564
mp 814 24565 3125
intro 24566
mp 804 3125 3125
intro 24568
intro 24569
mp 806 3125 24570
intro 24571
dne 24572
mp 804 24567 24573
intro 24574
mp 799 3125 3125
intro 24576
intro 24577
mp 806 3125 24578
intro 24579
dne 24580
mp 799 24575 24581
intro 24582
mp 807 24583 3125
intro 24584
intro 24585
gen 24586
gen 24587
gen 24588
gen 24589
mp 820 24390 24590
intro 24591
+ 5 477
= 24593 127
spec 13280 477 3125
* 5 670
+ 17 24596
= 24597 1
spec 8616 477 8617
subst 24598 478 127 24365 24599
mp 24594 24595 24600
intro 24601
mp 13282 3125 24602
intro 24603
gen 24604
mp 481 24360 24605
intro 24606
dne 24607
intro 24608
gen 24609
gen 24610
gen 24611
gen 24612
mp 795 24592 24613
intro 24614
* 6 359
s 24616
* 24617 1
* 23662 17
s 24619
= 24618 24620
imp 24621 89
all 24622
imp 24623 89
imp 278 24624
all 24625
imp 24626 89
all 24627
imp 204 618
imp 223 24629
all 24630
* 6 750
s 24632
* 24633 1
* 22335 17
s 24635
= 24634 24636
imp 24637 89
all 24638
imp 24639 89
imp 253 24640
all 24641
imp 24642 89
all 24643
imp 24644 89
imp 24631 24645
imp 610 24646
spec 684 17 3125
spec 24647 5 24648
mp 274 24649 3125
mp 738 24650 3125
+ 23667 112
= 5 24652
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 24223 24657
imp 24658 89
imp 911 23335
imp 895 24660
all 24661
all 24662
imp 24663 89
imp 24659 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
s 24362
* 669 359
+ 24671 17
* 24670 24672
+ 359 24673
= 24674 704
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
imp 702 24679
imp 24680 89
* 23693 112
s 24682
* 23692 757
+ 24684 127
* 24683 24685
+ 757 24686
= 24687 759
imp 24688 89
all 24689
imp 24690 89
imp 24691 89
imp 756 24692
imp 24693 89
imp 766 24694
imp 749 24695
all 24696
all 24697
imp 24698 89
imp 24681 24699
imp 24700 89
s 571
* 471 127
+ 24703 5
* 24702 24704
+ 127 24705
spec 24667 24706 3125
= 25 669
imp 24708 89
all 24709
imp 24710 89
imp 121 11943
spec 175 5 3125
spec 24712 471 24713
= 128 669
imp 24715 89
all 24716
imp 24717 89
= 25 127
imp 24719 89
all 24720
imp 24721 89
imp 11037 121
imp 13053 24723
spec 13622 112 13623
spec 24724 471 24725
mp 24722 24726 3125
+ 9425 1
= 24728 669
imp 24729 89
all 24730
imp 24731 89
= 128 9425
imp 24733 89
all 24734
imp 24735 89
= 2244 10944
imp 24737 89
all 24738
imp 24739 89
= 11491 5
imp 24741 89
all 24742
imp 24743 89
imp 24744 11037
imp 24740 24745
= 8043 17
imp 24747 89
all 24748
imp 24749 89
imp 108 13102
imp 24750 24751
all 24752
spec 125 112 3125
spec 24753 3130 24754
spec 24746 471 24755
= 112 3130
imp 8285 11037
spec 110 112 3125
spec 24758 3130 24759
= 1 9425
refl 3130
law 24762
subst 24761 3130 112 10992 24763
mp 24757 24760 24764
mp 24736 24756 24765
= 219 357
imp 24767 89
all 24768
imp 24769 89
= 11491 365
imp 24771 89
all 24772
imp 24773 89
imp 11037 24774
imp 24770 24775
= 219 360
imp 24777 89
all 24778
imp 24779 89
= 11578 1182
imp 24781 89
all 24782
imp 24783 89
imp 108 24784
imp 24780 24785
all 24786
= 11578 148
imp 24788 89
all 24789
imp 24790 89
imp 108 24791
imp 274 24792
all 24793
all 24794
spec 157 51 3125
spec 24795 168 24796
spec 24787 112 24797
spec 24776 112 24798
spec 229 17 3125
mp 15713 24799 24800
mp 11033 24801 11070
mp 24732 24766 24802
mp 24718 24727 24803
mp 24711 24714 24804
mp 702 3125 24805
* 1 24704
+ 24807 127
* 24808 472
+ 24809 5
= 24706 24810
spec 24676 24808 3125
s 712
* 24813 24672
+ 359 24814
* 1 24672
+ 24816 359
* 24817 670
+ 24818 17
= 24815 24819
s 24224
* 23661 750
+ 24822 5
* 24821 24823
+ 750 24824
* 1 24823
+ 24826 750
* 24827 23662
+ 24828 5
= 24825 24829
all 24830
s 24247
* 23692 17
+ 24833 5
* 24832 24834
+ 17 24835
* 1 24834
+ 24837 17
* 24838 23693
+ 24839 5
= 24836 24840
all 24841
all 24842
spec 697 471 3125
spec 24843 127 24844
spec 24831 5 24845
spec 24820 1 24846
mp 24811 24812 24847
intro 24848
mp 24678 24806 24849
intro 24850
mp 24681 3125 24851
= 24302 24686
imp 24853 89
all 24854
imp 24855 89
* 22886 1
= 24857 5
imp 24858 89
all 24859
imp 24860 89
+ 902 5
= 24862 22923
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
imp 22922 24867
imp 24868 89
imp 24861 24869
imp 22930 24870
+ 24822 112
* 24620 24872
= 169 22932
imp 24874 89
all 24875
imp 24876 89
+ 22937 17
= 935 24878
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
imp 24877 24883
imp 24884 89
* 22932 1
= 24886 5
imp 24887 89
all 24888
imp 24889 89
+ 935 5
= 24891 24878
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
imp 24877 24896
imp 24897 89
imp 24890 24898
imp 24885 24899
all 24900
= 169 23440
imp 24902 89
all 24903
imp 24904 89
+ 23445 17
= 1416 24906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 24905 24911
imp 24912 89
* 23440 1
= 24914 5
imp 24915 89
all 24916
imp 24917 89
+ 1416 5
= 24919 24906
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
imp 24905 24924
imp 24925 89
imp 24918 24926
imp 24913 24927
all 24928
all 24929
= 1469 704
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
imp 702 24935
imp 24936 89
+ 1469 5
= 24938 704
imp 24939 89
all 24940
imp 24941 89
imp 24942 89
imp 702 24943
imp 24944 89
imp 716 24945
imp 24937 24946
all 24947
all 24948
all 24949
spec 730 750 3125
spec 24950 359 24951
spec 24930 5 24952
spec 24901 1 24953
spec 24871 24873 24954
mp 766 24955 3125
= 24302 24683
imp 24957 89
all 24958
imp 24959 89
* 1001 757
s 24961
* 24962 127
s 24963
= 24857 24964
imp 24965 89
all 24966
imp 24967 89
* 24964 5
= 24857 24969
imp 24970 89
all 24971
imp 24972 89
imp 24968 24973
= 24886 17
imp 24975 89
all 24976
imp 24977 89
= 24886 69
imp 24979 89
all 24980
imp 24981 89
imp 24978 24982
all 24983
spec 540 24617 3125
spec 24984 24620 24985
spec 24974 24872 24986
* 6 757
s 24988
* 24989 1
= 24990 24964
imp 24991 89
all 24992
imp 24993 89
imp 6154 24994
spec 24995 5 3125
mp 749 24996 3125
mp 24960 24987 24997
mp 24856 24956 24998
intro 24999
intro 25000
gen 25001
gen 25002
mp 24698 24852 25003
intro 25004
mp 24701 24707 25005
intro 25006
mp 24669 3125 25007
intro 25008
gen 25009
mp 24628 24651 25010
intro 25011
dne 25012
intro 25013
intro 25014
intro 25015
gen 25016
gen 25017
gen 25018
gen 25019
mp 790 24615 25020
intro 25021
mp 702 3125 3125
intro 25023
intro 25024
mp 710 3125 25025
intro 25026
dne 25027
mp 702 3125 25028
mp 708 3125 3125
intro 25030
intro 25031
mp 710 3125 25032
intro 25033
dne 25034
+ 750 17
= 25036 24652
imp 25037 89
all 25038
imp 25039 89
= 24224 17
imp 25041 89
all 25042
+ 757 112
+ 23698 127
= 25044 25045
imp 25046 89
all 25047
imp 25048 89
* 8 23662
+ 25050 112
= 25036 25051
spec 25047 8 3125
* 18 23693
+ 25054 127
= 14161 25055
* 5 23662
+ 25057 112
subst 2689 750 25058 3125 17744
* 17 23693
+ 25060 127
+ 25061 1
= 25062 25055
* 23693 5
= 1 25064
refl 24224
law 25066
subst 25065 24224 17 3125 25067
subst 311 17 24224 25068 3753
+ 25061 25064
= 25070 1
* 1 19818
* 5 19818
+ 486 112
+ 25073 25074
+ 5 25075
+ 8909 25076
+ 25072 25077
+ 1 25078
= 1 25055
= 25055 1
+ 25073 486
+ 5 25082
+ 8909 25083
+ 25072 25084
+ 1 25085
+ 25086 112
* 5 19825
* 17 19825
+ 25089 20904
+ 17 25090
+ 1088 25091
+ 25088 25092
+ 5 25093
+ 25094 127
= 25095 1
+ 25085 112
+ 1 25097
+ 25093 127
+ 5 25099
= 25100 8
= 25099 1
+ 25084 112
+ 25072 25103
+ 25092 127
+ 25088 25105
+ 25088 1
= 25106 25107
= 25105 1
+ 25083 112
+ 8909 25110
+ 25091 127
+ 1088 25112
= 25113 14455
= 25112 1
+ 25082 112
+ 5 25116
+ 25090 127
+ 17 25118
= 25119 25
+ 25090 1
+ 20904 1
+ 25089 25122
= 25121 25123
* 112 19944
+ 25125 5
+ 25126 1
+ 25125 8
= 25127 25128
all 25129
spec 23 25073 3125
spec 25130 486 25131
spec 25124 112 25132
refl 25117
law 25134
subst 25120 25116 25075 25133 25135
+ 25091 1
+ 17 25121
= 25137 25138
+ 112 8
= 159 25140
all 25141
spec 23 5 3125
spec 25142 25082 25143
spec 25139 112 25144
subst 25115 25117 25076 25136 25145
refl 25111
law 25147
subst 25114 25110 25076 25146 25148
+ 25092 1
+ 1088 25137
= 25150 25151
spec 19567 25083 19568
spec 25152 112 25153
subst 25109 25111 25077 25149 25154
refl 25104
law 25156
subst 25108 25103 25077 25155 25157
+ 25093 1
+ 25088 25150
= 25159 25160
* 17 19944
+ 25162 5
+ 25163 1
+ 25162 8
= 25164 25165
all 25166
spec 23 25072 3125
spec 25167 25084 25168
spec 25161 112 25169
subst 25102 25104 25078 25158 25170
refl 25098
law 25172
subst 25101 25097 25078 25171 25173
+ 25094 1
+ 5 25159
= 25175 25176
spec 23 1 3125
spec 22 25085 25178
spec 25177 112 25179
subst 25096 25098 25079 25174 25180
= 25055 10968
= 25054 1
+ 19818 359
+ 51 25184
* 13 25185
+ 5 17
+ 19825 750
+ 51 25188
* 25187 25189
= 25190 1
+ 25072 8909
+ 1 25192
+ 25193 25083
+ 25088 1088
+ 5 25195
+ 25196 25091
= 25197 1
+ 25192 25083
+ 1 25199
+ 25195 25091
+ 5 25201
= 25202 8
+ 25195 1
+ 25088 14455
= 25204 25205
spec 25167 8909 25168
spec 25206 25083 25207
refl 25200
law 25209
subst 25203 25199 25085 25208 25210
+ 25196 1
+ 5 25204
= 25212 25213
spec 22 25192 25178
spec 25214 25083 25215
subst 25198 25200 25086 25211 25216
* 1 25185
* 5 25185
+ 25218 25219
* 5 25189
* 17 25189
+ 25221 25222
= 25223 1
+ 25193 25219
+ 25196 25222
= 25226 25212
= 25222 1
* 5 25184
+ 8941 25229
* 17 25188
+ 10485 25231
= 25232 1
+ 5 25229
+ 17 25231
= 25235 25
+ 19825 1
* 17 25237
+ 25089 70
= 25238 25239
* 112 8
+ 148 313
= 25241 25242
all 25243
spec 74 5 3125
spec 25244 19818 25245
spec 25240 359 25246
refl 25234
law 25248
subst 25236 25229 25082 25247 25249
+ 1 25231
= 25232 25251
refl 25230
law 25253
subst 25252 8941 5 20203 25254
subst 25233 25234 25083 25250 25255
* 17 219
+ 10485 70
= 25257 25258
spec 25244 51 25245
spec 25259 25184 25260
subst 25228 25230 25083 25256 25261
refl 25225
law 25263
subst 25227 25219 25083 25262 25264
+ 1 25222
= 25223 25266
= 25221 1
* 1 25184
+ 52 25269
* 5 25188
+ 8941 25271
= 25272 1
+ 1 25269
+ 5 25271
= 25275 8
* 5 25237
+ 25088 59
= 25277 25278
spec 73 19818 8960
spec 25279 359 25280
refl 25274
law 25282
subst 25276 25269 25192 25281 25283
+ 1 25271
= 25272 25285
refl 25270
law 25287
subst 25286 52 1 8947 25288
subst 25273 25274 25193 25284 25289
spec 8959 25184 8961
subst 25268 25270 25193 25290 25291
refl 25220
law 25293
subst 25267 25218 25193 25292 25294
subst 25224 25225 25194 25265 25295
* 25187 1
+ 59 70
= 25297 25298
spec 80 1 3125
spec 79 5 25300
spec 25299 25185 25301
subst 25191 25220 25194 25296 25302
subst 25191 25194 25086 25217 25303
* 13 23662
* 25187 23693
= 25306 25297
= 23693 1
+ 25184 51
+ 25188 51
= 25310 1
+ 51 359
+ 19818 25312
+ 19825 219
+ 51 25237
= 25314 25315
+ 19944 8
+ 19944 1
+ 5 25318
= 25317 25319
all 25320
spec 34 19818 3125
spec 25321 51 25322
spec 25316 359 25323
+ 19818 20506
+ 19825 8571
= 25326 25237
spec 19710 51 19711
refl 25325
law 25329
subst 25327 20506 25312 25328 25330
+ 25188 1
+ 19825 8043
= 25332 25333
+ 19944 5
+ 25335 1
= 25336 25317
all 25337
spec 23 19818 3125
spec 25338 359 25339
spec 25334 51 25340
subst 25311 25325 25313 25331 25341
subst 25311 25313 25185 25324 25342
s 25184
= 1 25310
+ 25184 0
s 25346
+ 25188 0
s 25348
= 25349 193
add0 25184
law 25351
refl 25347
law 25353
subst 25350 25346 25184 25352 25354
addS 25184 0
law 25356
subst 25311 25347 25344 25355 25357
refl 25309
law 25359
subst 25345 25309 25344 25358 25360
= 23693 193
= 23692 1
* 20493 359
* 25312 750
= 25365 1
+ 359 19818
spec 19710 19818 19711
+ 10944 19818
+ 11013 19825
+ 1 19825
= 25370 25371
refl 25369
law 25373
subst 25372 10944 359 11795 25374
* 25312 1
+ 55 8908
= 25376 25377
spec 9033 127 9034
spec 25378 359 25379
subst 25366 25369 25367 25375 25380
subst 25366 25367 25184 25368 25381
= 23692 19541
= 360 1
= 1 20506
= 20506 1
= 20130 193
refl 10978
law 25388
subst 25387 10977 127 11823 25389
addS 127 0
law 25391
subst 25386 10978 357 25390 25392
refl 10972
law 25394
subst 25385 10972 357 25393 25395
subst 25384 10972 20493 20509 25396
refl 23661
law 25398
subst 25383 357 20493 25397 25399
subst 25363 25364 25184 25382 25400
refl 23662
law 25402
subst 25362 23661 25184 25401 25403
subst 25308 25344 25309 25361 25404
subst 25308 25309 25185 25343 25405
refl 25305
law 25407
subst 25307 23662 25185 25406 25408
= 25054 23698
spec 8616 1 8617
refl 25050
law 25412
subst 25410 8 13 25411 25413
subst 25183 25305 25186 25409 25414
subst 25183 25186 25086 25304 25415
refl 25051
law 25417
subst 25182 25050 25086 25416 25418
subst 25081 25087 25079 25181 25419
subst 25080 25051 25079 25420 25418
+ 25076 25193
+ 20904 127
+ 25089 25423
+ 17 25424
+ 25425 25196
= 25426 1
+ 8909 25075
+ 25072 25428
+ 1 25429
+ 5 25430
+ 1088 25424
+ 25088 25432
+ 5 25433
+ 17 25434
= 25435 1
+ 5 25429
+ 1 25437
+ 17 25433
+ 5 25439
= 25440 8
= 25439 1
+ 5 25428
+ 25072 25443
+ 17 25432
+ 25088 25445
= 25446 25107
+ 17 14455
= 25448 19562
+ 5 113
= 25140 25450
all 25451
spec 34 5 3125
spec 25452 8909 25453
spec 25449 25075 25454
refl 25444
law 25456
subst 25447 25443 25077 25455 25457
+ 17 25107
+ 25088 25
= 25459 25460
spec 25452 25072 25453
spec 25461 25428 25462
subst 25442 25444 25078 25458 25463
refl 25438
law 25465
subst 25441 25437 25078 25464 25466
spec 25452 1 25453
spec 32 25429 25468
subst 25436 25438 25079 25467 25469
+ 25075 25193
+ 5 25471
+ 25424 25196
+ 17 25473
= 25474 25
= 25473 1
+ 8909 25074
+ 25072 25477
+ 1 25478
+ 25073 25479
+ 1088 25423
+ 25088 25481
+ 5 25482
+ 25089 25483
= 25484 1
+ 25073 25478
+ 1 25486
+ 25089 25482
+ 5 25488
= 25489 8
= 25488 1
+ 25073 25477
+ 25072 25492
+ 25089 25481
+ 25088 25494
= 25495 25107
+ 25089 14455
+ 25089 1
+ 1088 25498
= 25497 25499
+ 25125 1
+ 5 25501
= 25128 25502
all 25503
spec 34 25073 3125
spec 25504 8909 25505
spec 25500 25074 25506
refl 25493
law 25508
subst 25496 25492 25428 25507 25509
+ 25089 25107
+ 25088 25498
= 25511 25512
spec 25504 25072 25505
spec 25513 25477 25514
subst 25491 25493 25429 25510 25515
refl 25487
law 25517
subst 25490 25486 25429 25516 25518
+ 25089 8
+ 5 25498
= 25520 25521
spec 25504 1 25505
spec 25522 25478 25523
subst 25485 25487 25430 25519 25524
+ 25074 25193
+ 25073 25526
+ 25423 25196
+ 25089 25528
= 25529 25498
= 25528 1
+ 8909 112
+ 25072 25532
+ 1 25533
+ 486 25534
+ 1088 127
+ 25088 25536
+ 5 25537
+ 20904 25538
= 25539 1
+ 486 25533
+ 1 25541
+ 20904 25537
+ 5 25543
= 25544 8
= 25543 1
+ 486 25532
+ 25072 25547
+ 20904 25536
+ 25088 25549
= 25550 25107
+ 20904 14455
+ 1088 25122
= 25552 25553
+ 15968 8
+ 15968 1
+ 5 25556
= 25555 25557
all 25558
spec 34 486 3125
spec 25559 8909 25560
spec 25554 112 25561
refl 25548
law 25563
subst 25551 25547 25477 25562 25564
+ 20904 25107
+ 25088 25122
= 25566 25567
spec 25559 25072 25560
spec 25568 25532 25569
subst 25546 25548 25478 25565 25570
refl 25542
law 25572
subst 25545 25541 25478 25571 25573
+ 20904 8
+ 5 25122
= 25575 25576
spec 25559 1 25560
spec 25577 25533 25578
subst 25540 25542 25479 25574 25579
+ 112 25193
+ 486 25581
+ 127 25196
+ 20904 25583
= 25584 25122
= 25583 1
+ 112 25192
+ 1 25587
+ 127 25195
+ 5 25589
= 25590 8
= 25589 1
+ 112 8909
+ 25072 25593
+ 127 1088
+ 25088 25595
= 25596 25107
spec 10969 8909 10970
refl 25594
law 25599
subst 25597 25593 25532 25598 25600
+ 127 25107
+ 25088 128
= 25602 25603
+ 359 8
+ 5 2244
= 25605 25606
all 25607
spec 34 112 3125
spec 25608 25072 25609
spec 25604 8909 25610
subst 25592 25594 25533 25601 25611
refl 25588
law 25613
subst 25591 25587 25533 25612 25614
spec 25608 1 25609
spec 20500 25192 25616
subst 25586 25588 25534 25615 25617
refl 25582
law 25619
subst 25585 25581 25534 25618 25620
+ 25423 1
+ 20904 128
= 25622 25623
+ 15968 5
+ 25625 1
= 25626 25555
all 25627
spec 23 486 3125
spec 25628 112 25629
spec 25624 25193 25630
subst 25531 25582 25535 25621 25631
subst 25531 25535 25479 25580 25632
refl 25527
law 25634
subst 25530 25526 25479 25633 25635
+ 25424 1
+ 25089 25622
= 25637 25638
spec 25130 25074 25131
spec 25639 25193 25640
subst 25476 25527 25480 25636 25641
subst 25476 25480 25430 25525 25642
refl 25472
law 25644
subst 25475 25471 25430 25643 25645
+ 25425 1
+ 17 25637
= 25647 25648
spec 25142 25075 25143
spec 25649 25193 25650
subst 25427 25472 25431 25646 25651
subst 25427 25431 25079 25470 25652
+ 25076 24224
+ 25425 25064
= 25655 25647
= 25064 1
* 25185 1
* 25189 5
= 25659 1
* 25184 1
+ 55 25661
* 25188 5
+ 452 25663
= 25664 1
+ 1 25661
+ 5 25663
= 25667 8
= 25663 1
* 19818 1
+ 25670 8908
* 19825 5
+ 25672 8272
= 25673 1
+ 25072 8908
+ 25088 8272
= 25676 25107
refl 25675
law 25678
subst 25677 8908 8909 19544 25679
= 25673 19723
= 25672 1
* 127 8909
* 359 1088
= 25684 1
* 8892 359
* 486 1
* 5 8908
= 25687 25688
spec 85 127 20383
spec 25689 359 25690
* 8900 359
* 6155 750
= 25693 19541
refl 25692
law 25695
subst 25694 8900 8892 8912 25696
= 1 25693
spec 19989 1 19990
spec 20396 359 25699
subst 25698 25692 25683 25700 25696
subst 25685 25692 25686 25697 25701
subst 25685 25686 25072 25691 25702
* 127 8908
* 359 8272
= 25705 8908
refl 25704
law 25707
subst 25706 8908 8909 19544 25708
spec 20004 1 20005
subst 25682 25704 25683 25709 25710
subst 25682 25683 25072 25703 25711
refl 25671
law 25713
subst 25681 25670 25072 25712 25714
subst 25674 25675 25192 25680 25715
* 25188 1
+ 20002 8926
= 25717 25718
* 25335 1
* 19944 1
+ 25721 59
= 25720 25722
all 25723
spec 80 19818 3125
spec 25724 359 25725
spec 25719 1 25726
subst 25669 25671 25192 25716 25727
refl 25666
law 25729
subst 25668 25661 25192 25728 25730
+ 1 25663
= 25664 25732
refl 25662
law 25734
subst 25733 55 1 9019 25735
subst 25665 25666 25193 25731 25736
* 25189 1
+ 55 25717
= 25738 25739
spec 9033 25184 9034
spec 25740 1 25741
subst 25660 25662 25193 25737 25742
= 25064 64
subst 25744 23662 25185 25406 25067
subst 25657 25658 25193 25743 25745
refl 25654
law 25747
subst 25656 24224 25193 25746 25748
+ 1 25064
= 25070 25750
= 25061 1
= 25061 10968
= 25060 1
= 25060 70
refl 25057
law 25756
subst 25755 23662 25185 25406 25757
subst 25754 25219 25083 25262 25758
refl 25058
law 25760
subst 25753 25057 25083 25759 25761
subst 25752 25110 25076 25146 25762
+ 25058 24224
refl 25764
law 25765
subst 25751 25058 25076 25763 25766
subst 25071 25654 25422 25749 25767
subst 25071 25422 25079 25653 25768
subst 25071 25079 25051 25421 25769
subst 25063 24224 17 25069 25770
subst 25056 25058 750 25059 25771
mp 25052 25053 25772
intro 25773
mp 25049 3125 25774
intro 25775
gen 25776
mp 25043 3125 25777
intro 25778
dne 25779
mp 25040 3125 25780
intro 25781
gen 25782
mp 707 25035 25783
intro 25784
dne 25785
mp 721 25029 25786
intro 25787
intro 25788
intro 25789
gen 25790
gen 25791
gen 25792
gen 25793
gen 25794
mp 731 25022 25795
intro 25796
* 878 386
+ 112 25798
= 25799 1
* 1 1921
* 1 14060
* 112 112
* 17 25803
* 1 25804
+ 17 14060
+ 5 25806
+ 25805 25807
+ 25802 25808
+ 25801 25809
+ 64 25810
* 5 386
+ 25812 112
* 25813 357
+ 25814 17
= 1 25815
= 25815 1
+ 25805 25806
+ 25802 25818
+ 25801 25819
+ 64 25820
+ 25821 5
* 5 19851
* 5 16605
* 127 127
* 112 25825
* 5 25826
+ 112 16605
+ 25827 25828
+ 25824 25829
+ 25823 25830
+ 2139 25831
+ 25832 17
= 25833 1
+ 25820 5
+ 64 25835
+ 25831 17
+ 2139 25837
= 25838 14059
= 25837 1
+ 25819 5
+ 25801 25841
+ 25830 17
+ 25823 25843
+ 25823 1
= 25844 25845
= 25843 1
+ 25818 5
+ 25802 25848
+ 25829 17
+ 25824 25850
+ 25824 1
= 25851 25852
= 25850 1
+ 25806 5
+ 25805 25855
+ 25828 17
+ 25827 25857
+ 25827 1
= 25858 25859
= 25857 1
+ 5 14060
+ 17 25862
+ 112 25
+ 17 113
= 25864 25865
spec 20501 5 20502
spec 25866 14060 25867
+ 14060 5
+ 17 25869
+ 16605 17
+ 112 25871
= 25872 113
+ 1 16605
= 18671 25874
spec 15 14060 3125
spec 25875 5 25876
refl 25870
law 25878
subst 25873 25869 25862 25877 25879
+ 25828 1
+ 112 18671
= 25881 25882
spec 20518 14060 20519
spec 25883 5 25884
subst 25861 25870 25863 25880 25885
subst 25861 25863 25807 25868 25886
refl 25856
law 25888
subst 25860 25855 25807 25887 25889
+ 25829 1
+ 25827 25881
= 25891 25892
* 359 359
* 127 25894
* 17 25895
+ 25896 5
+ 25897 1
+ 25896 8
= 25898 25899
all 25900
spec 23 25805 3125
spec 25901 25806 25902
spec 25893 5 25903
subst 25854 25856 25808 25890 25904
refl 25849
law 25906
subst 25853 25848 25808 25905 25907
+ 25830 1
+ 25824 25891
= 25909 25910
+ 19830 1
+ 19819 8
= 25912 25913
all 25914
spec 23 25802 3125
spec 25915 25818 25916
spec 25911 5 25917
subst 25847 25849 25809 25908 25918
refl 25842
law 25920
subst 25846 25841 25809 25919 25921
+ 25831 1
+ 25823 25909
= 25923 25924
* 17 1009
+ 25926 5
+ 25927 1
+ 25926 8
= 25928 25929
all 25930
spec 23 25801 3125
spec 25931 25819 25932
spec 25925 5 25933
subst 25840 25842 25810 25922 25934
refl 25836
law 25936
subst 25839 25835 25810 25935 25937
+ 25832 1
+ 2139 25923
= 25939 25940
+ 25869 1
+ 14060 8
= 25942 25943
all 25944
spec 23 64 3125
spec 25945 25820 25946
spec 25941 5 25947
subst 25834 25836 25811 25938 25948
= 25815 42
= 25814 1
+ 25802 17
+ 64 25952
* 25953 10964
+ 25824 112
+ 2139 25955
* 25956 20493
= 25957 1
+ 64 25801
+ 25959 25819
+ 2139 25823
+ 25961 1
+ 2139 25845
= 25962 25963
spec 25945 25801 25946
spec 25964 25819 25965
* 64 10964
* 25952 10964
+ 25967 25968
* 2139 20493
* 25955 20493
+ 25970 25971
= 25972 1
+ 25959 25968
+ 25961 25971
= 25975 25962
= 25971 1
+ 25802 25805
+ 25978 25806
+ 25824 25827
+ 25980 1
+ 25824 25859
= 25981 25982
spec 25915 25805 25916
spec 25983 25806 25984
* 25802 10964
* 17 10964
+ 25986 25987
* 25824 20493
* 112 20493
+ 25989 25990
= 25991 1
+ 25978 25987
+ 25980 25990
= 25994 25981
= 25990 1
+ 10485 14060
+ 10429 16605
= 25998 25874
refl 25997
law 26000
subst 25999 10485 17 10637 26001
spec 12703 112 12709
subst 25996 25997 25806 26002 26003
refl 25993
law 26005
subst 25995 25987 25806 26004 26006
+ 1 25990
= 25991 26008
= 25989 1
* 25802 51
* 25802 112
+ 26011 26012
* 25824 51
* 25824 127
+ 26014 26015
= 26016 1
+ 25802 26012
+ 25824 26015
= 26019 25852
= 26015 1
* 14060 112
* 1 26022
* 16605 127
* 5 26024
= 26025 59
* 16605 1
* 112 8900
= 26027 26028
spec 19880 112 19881
spec 26029 112 26030
refl 26023
law 26032
subst 26026 26022 25804 26031 26033
* 25824 1
* 5 26027
= 26035 26036
spec 85 14060 20383
spec 26037 112 26038
subst 26021 26023 25805 26034 26039
refl 26018
law 26041
subst 26020 26012 25805 26040 26042
+ 1 26015
= 26016 26044
spec 53 25802 3125
refl 26013
law 26047
subst 26045 26011 25802 26046 26048
subst 26017 26018 25978 26043 26049
* 25824 219
+ 26014 26035
= 26051 26052
* 19819 8
* 19819 5
* 19819 1
+ 26055 26056
= 26054 26057
all 26058
spec 74 25802 3125
spec 26059 51 26060
spec 26053 112 26061
subst 26010 26013 25978 26050 26062
refl 25988
law 26064
subst 26009 25986 25978 26063 26065
subst 25992 25993 25979 26007 26066
* 25955 1
+ 26035 313
= 26068 26069
* 19830 1
+ 26056 59
= 26071 26072
all 26073
spec 80 25802 3125
spec 26074 17 26075
spec 26070 10964 26076
subst 25977 25988 25979 26067 26077
subst 25977 25979 25819 25985 26078
refl 25974
law 26080
subst 25976 25968 25819 26079 26081
+ 1 25971
= 25972 26083
= 25970 1
* 64 51
* 64 112
+ 26086 26087
* 2139 51
* 2139 127
+ 26089 26090
= 26091 1
+ 64 26087
+ 2139 26090
= 26094 14059
* 2139 1
* 5 70
= 26096 26097
spec 85 5 20383
spec 26098 112 26099
refl 26093
law 26101
subst 26095 26087 25801 26100 26102
+ 1 26090
= 26091 26104
spec 53 64 3125
refl 26088
law 26107
subst 26105 26086 64 26106 26108
subst 26092 26093 25959 26103 26109
* 2139 219
+ 26089 26096
= 26111 26112
* 14060 8
* 14060 5
* 14060 1
+ 26115 26116
= 26114 26117
all 26118
spec 74 64 3125
spec 26119 51 26120
spec 26113 112 26121
subst 26085 26088 25959 26110 26122
refl 25969
law 26124
subst 26084 25967 25959 26123 26125
subst 25973 25974 25960 26082 26126
* 25956 1
+ 26096 26068
= 26128 26129
* 25869 1
+ 26116 59
= 26131 26132
all 26133
spec 80 64 3125
spec 26134 25952 26135
spec 26130 10964 26136
subst 25958 25969 25960 26127 26137
subst 25958 25960 25821 25966 26138
* 25953 231
* 25956 357
= 26141 26128
refl 26140
law 26143
subst 26142 231 10964 10999 26144
* 1 357
= 25814 26146
= 25813 1
+ 64 25802
+ 26149 17
+ 2139 25824
+ 26151 1
+ 2139 25852
= 26152 26153
spec 25945 25802 25946
spec 26154 17 26155
= 25813 14161
= 25812 1
* 1 25862
* 5 25
+ 2139 59
= 26160 26161
spec 73 5 8960
spec 26162 14060 26163
= 25812 59
= 386 1
= 386 42
spec 20387 17 20388
refl 687
law 26169
subst 26167 279 14060 26168 26170
subst 26166 25869 25862 25877 26171
refl 690
law 26173
subst 26165 687 25862 26172 26174
subst 26158 26159 26149 26164 26175
refl 691
law 26177
subst 26157 690 26149 26176 26178
subst 26148 26150 25953 26156 26179
refl 692
law 26181
subst 26147 691 25953 26180 26182
subst 25951 26140 25954 26145 26183
subst 25951 25954 25821 26139 26184
refl 693
law 26186
subst 25950 692 25821 26185 26187
subst 25817 25822 25811 25949 26188
subst 25816 693 25811 26189 26187
+ 25805 25862
+ 25802 26191
+ 25801 26192
+ 64 26193
+ 17 26194
+ 17 16605
+ 25827 26196
+ 25824 26197
+ 25823 26198
+ 2139 26199
+ 112 26200
= 26201 1
+ 17 26193
+ 64 26203
+ 112 26199
+ 2139 26205
= 26206 14059
= 26205 1
+ 17 26192
+ 25801 26209
+ 112 26198
+ 25823 26211
= 26212 25845
= 26211 1
+ 17 26191
+ 25802 26215
+ 112 26197
+ 25824 26217
= 26218 25852
= 26217 1
+ 25805 25863
+ 112 26196
+ 25827 26222
= 26223 25859
refl 26221
law 26225
subst 26224 25863 25807 25868 26226
+ 112 25859
+ 25827 113
= 26228 26229
spec 20501 25805 20502
spec 26230 25862 26231
subst 26220 26221 25808 26227 26232
refl 26216
law 26234
subst 26219 26215 25808 26233 26235
+ 112 25852
+ 25824 113
= 26237 26238
spec 20501 25802 20502
spec 26239 26191 26240
subst 26214 26216 25809 26236 26241
refl 26210
law 26243
subst 26213 26209 25809 26242 26244
+ 112 25845
+ 25823 113
= 26246 26247
spec 20501 25801 20502
spec 26248 26192 26249
subst 26208 26210 25810 26245 26250
refl 26204
law 26252
subst 26207 26203 25810 26251 26253
+ 112 14059
+ 2139 113
= 26255 26256
spec 20501 64 20502
spec 26257 26193 26258
subst 26202 26204 25811 26254 26259
= 25799 113
= 25798 1
+ 1 1209
+ 51 26263
* 26264 25862
+ 5 1969
+ 51 26266
* 26267 26196
= 26268 1
+ 25801 25978
+ 64 26270
+ 25862 26271
+ 25823 25980
+ 2139 26273
+ 26196 26274
= 26275 1
+ 25805 14060
+ 25802 26277
+ 25801 26278
+ 64 26279
+ 5 26280
+ 25827 16605
+ 25824 26282
+ 25823 26283
+ 2139 26284
+ 17 26285
= 26286 1
+ 5 26279
+ 64 26288
+ 17 26284
+ 2139 26290
= 26291 14059
= 26290 1
+ 5 26278
+ 25801 26294
+ 17 26283
+ 25823 26296
= 26297 25845
= 26296 1
+ 5 26277
+ 25802 26300
+ 17 26282
+ 25824 26302
= 26303 25852
+ 17 25859
+ 25827 25
= 26305 26306
spec 25452 25805 25453
spec 26307 14060 26308
refl 26301
law 26310
subst 26304 26300 26191 26309 26311
+ 17 25852
+ 25824 25
= 26313 26314
spec 25452 25802 25453
spec 26315 26277 26316
subst 26299 26301 26192 26312 26317
refl 26295
law 26319
subst 26298 26294 26192 26318 26320
+ 17 25845
+ 25823 25
= 26322 26323
spec 25452 25801 25453
spec 26324 26278 26325
subst 26293 26295 26193 26321 26326
refl 26289
law 26328
subst 26292 26288 26193 26327 26329
+ 17 14059
+ 2139 25
= 26331 26332
spec 25452 64 25453
spec 26333 26279 26334
subst 26287 26289 26194 26330 26335
+ 14060 26271
+ 5 26337
+ 16605 26274
+ 17 26339
= 26340 25
= 26339 1
+ 14060 26270
+ 64 26343
+ 16605 26273
+ 2139 26345
= 26346 14059
= 26345 1
+ 14060 25978
+ 25801 26349
+ 16605 25980
+ 25823 26351
= 26352 25845
= 26351 1
+ 14060 25805
+ 25802 26355
+ 16605 25827
+ 25824 26357
= 26358 25852
spec 25875 25805 25876
refl 26356
law 26361
subst 26359 26355 26277 26360 26362
+ 16605 25852
+ 25824 18671
= 26364 26365
+ 19818 8
+ 19818 1
+ 5 26368
= 26367 26369
all 26370
spec 34 14060 3125
spec 26371 25802 26372
spec 26366 25805 26373
subst 26354 26356 26278 26363 26374
refl 26350
law 26376
subst 26353 26349 26278 26375 26377
+ 16605 25845
+ 25823 18671
= 26379 26380
spec 26371 25801 26372
spec 26381 25978 26382
subst 26348 26350 26279 26378 26383
refl 26344
law 26385
subst 26347 26343 26279 26384 26386
+ 16605 14059
+ 2139 18671
= 26388 26389
spec 26371 64 26372
spec 26390 26270 26391
subst 26342 26344 26280 26387 26392
refl 26338
law 26394
subst 26341 26337 26280 26393 26395
+ 26196 1
+ 17 18671
= 26397 26398
spec 25142 14060 25143
spec 26399 26271 26400
subst 26276 26338 26281 26396 26401
subst 26276 26281 26194 26336 26402
* 51 25862
* 26263 25862
+ 26404 26405
* 51 26196
* 26266 26196
+ 26407 26408
= 26409 1
+ 25862 26405
+ 26196 26408
= 26412 26397
= 26408 1
+ 25801 25805
+ 26149 26415
+ 25823 25827
+ 26151 26417
= 26418 1
+ 25802 26415
+ 64 26420
+ 25824 26417
+ 2139 26422
= 26423 14059
+ 25824 25845
+ 25823 25852
= 26425 26426
+ 19819 1
+ 5 26428
= 25913 26429
all 26430
spec 34 25802 3125
spec 26431 25801 26432
spec 26427 25805 26433
refl 26421
law 26435
subst 26424 26420 26270 26434 26436
spec 26154 26415 26155
subst 26419 26421 26271 26437 26438
* 1209 25862
+ 26159 26440
* 5 26196
* 1969 26196
+ 26442 26443
= 26444 1
+ 26149 26440
+ 26151 26443
= 26447 26152
= 26443 1
* 1209 5
* 1209 14060
+ 26450 26451
* 1969 17
* 1969 16605
+ 26453 26454
= 26455 1
+ 25801 26451
+ 25823 26454
= 26458 25845
= 26454 1
* 112 14060
* 1 26461
* 127 16605
* 5 26463
= 26464 59
= 26463 1
* 279 112
* 385 127
= 26468 8892
refl 26467
law 26470
subst 26469 279 14060 26168 26471
= 1 26468
* 385 1
* 127 313
= 26474 26475
spec 20397 17 20398
spec 26476 112 26477
subst 26473 26467 26461 26478 26471
subst 26466 26467 26022 26472 26479
subst 26466 26022 25804 26031 26480
refl 26462
law 26482
subst 26465 26461 25804 26481 26483
spec 20382 14060 20384
subst 26460 26462 25805 26484 26485
refl 26457
law 26487
subst 26459 26451 25805 26486 26488
+ 1 26454
= 26455 26490
= 26453 1
* 1 148
* 5 146
= 26494 59
spec 20387 5 20388
refl 26493
law 26497
subst 26495 148 1921 26496 26498
spec 20382 5 20384
subst 26492 26493 25801 26499 26500
refl 26452
law 26502
subst 26491 26450 25801 26501 26503
subst 26456 26457 26415 26489 26504
* 1969 25
+ 26453 20380
= 26506 26507
* 9328 8
* 9328 5
* 9328 1
+ 26510 26511
= 26509 26512
all 26513
spec 74 1209 3125
spec 26514 5 26515
spec 26508 14060 26516
subst 26449 26452 26415 26505 26517
refl 26446
law 26519
subst 26448 26440 26415 26518 26520
+ 1 26443
= 26444 26522
refl 26441
law 26524
subst 26523 26159 26149 26164 26525
subst 26445 26446 26416 26521 26526
* 26266 1
+ 59 20380
= 26528 26529
spec 79 1209 25300
spec 26530 25862 26531
subst 26414 26441 26416 26527 26532
subst 26414 26416 26271 26439 26533
refl 26411
law 26535
subst 26413 26405 26271 26534 26536
+ 1 26408
= 26409 26538
= 26407 1
* 51 14060
+ 452 26541
* 51 16605
+ 3132 26543
= 26544 1
+ 5 26541
+ 17 26543
= 26547 25
spec 56 14060 3125
refl 26546
law 26550
subst 26548 26541 14060 26549 26551
+ 1 26543
= 26544 26553
refl 26542
law 26555
subst 26554 452 5 9395 26556
subst 26545 26546 25862 26552 26557
* 51 25
+ 3132 55
= 26559 26560
* 51 8
+ 452 55
= 26562 26563
all 26564
spec 74 51 3125
spec 26565 5 26566
spec 26561 14060 26567
subst 26540 26542 25862 26558 26568
refl 26406
law 26570
subst 26539 26404 25862 26569 26571
subst 26410 26411 26272 26537 26572
* 26267 1
+ 55 26528
= 26574 26575
spec 9033 26263 9034
spec 26576 25862 26577
subst 26269 26406 26272 26573 26578
subst 26269 26272 26194 26403 26579
* 26264 687
* 26267 386
= 26582 26574
refl 26581
law 26584
subst 26583 687 25862 26172 26585
* 1 386
= 25798 26587
= 878 1
+ 26263 51
+ 26266 51
= 26591 1
+ 51 1209
+ 1 26593
+ 5 219
= 26595 8562
spec 34 1 3125
spec 33 51 26597
spec 26596 1209 26598
+ 1209 51
+ 1 26600
+ 1969 51
+ 5 26602
= 26603 8
+ 1 1969
= 15869 26605
spec 15 1209 3125
spec 26606 51 26607
refl 26601
law 26609
subst 26604 26600 26593 26608 26610
+ 26266 1
+ 5 15869
= 26612 26613
spec 22 1209 25178
spec 26614 51 26615
subst 26592 26601 26594 26611 26616
subst 26592 26594 26264 26599 26617
s 26263
= 1 26591
+ 26263 0
s 26621
+ 26266 0
s 26623
= 26624 193
add0 26263
law 26626
refl 26622
law 26628
subst 26625 26621 26263 26627 26629
addS 26263 0
law 26631
subst 26592 26622 26619 26630 26632
refl 26590
law 26634
subst 26620 26590 26619 26633 26635
= 878 193
= 365 1
* 10964 1
* 20493 5
= 26640 1
+ 55 313
+ 452 395
= 26643 1
+ 1 313
+ 5 395
= 26646 8
refl 26645
law 26648
subst 26647 313 1209 20389 26649
+ 1 395
= 26643 26651
refl 26642
law 26653
subst 26652 55 1 9019 26654
subst 26644 26645 26263 26650 26655
* 20493 1
+ 55 8900
= 26657 26658
spec 9033 112 9034
spec 26659 1 26660
subst 26641 26642 26263 26656 26661
= 365 64
refl 236
law 26664
subst 26663 231 10964 10999 26665
subst 26638 26639 26263 26662 26666
refl 686
law 26668
subst 26637 236 26263 26667 26669
subst 26589 26619 26590 26636 26670
subst 26589 26590 26264 26618 26671
refl 688
law 26673
subst 26588 686 26264 26672 26674
subst 26262 26581 26265 26586 26675
subst 26262 26265 26194 26580 26676
refl 689
law 26678
subst 26261 688 26194 26677 26679
subst 25800 26195 25811 26260 26680
subst 25800 25811 693 26190 26681
gen 26682
gen 26683
gen 26684
gen 26685
mp 698 25797 26686
intro 26687
imp 253 24624
all 26689
imp 26690 89
all 26691
imp 26692 89
imp 204 26693
all 26694
spec 26694 1 3125
mp 92 26696 16344
intro 26697
imp 235 24624
all 26699
imp 26700 89
all 26701
imp 26702 89
imp 336 26703
imp 26694 26704
all 26705
imp 10721 676
all 26707
imp 26708 89
all 26709
imp 26710 89
imp 97 26711
ind 26694
* 6 112
s 26714
* 26715 1
* 472 0
s 26717
= 26716 26718
imp 26719 89
all 26720
imp 26721 89
imp 10721 26722
all 26723
spec 26709 0 3125
mp 26724 26725 10740
intro 26726
intro 26727
mp 26712 26713 26728
spec 24183 5 24184
mp 102 26730 24186
mp 336 26731 3125
mp 204 3125 26732
= 7 357
imp 26734 89
all 26735
imp 26736 89
* 23693 17
s 26738
= 24634 26739
imp 26740 89
all 26741
imp 26742 89
imp 26737 26743
all 26744
imp 26745 89
all 26746
imp 26747 89
* 630 5
= 26749 24821
imp 26750 89
all 26751
imp 26752 89
imp 26753 89
all 26754
* 752 5
= 26756 24832
imp 26757 89
all 26758
imp 26759 89
imp 26760 89
all 26761
imp 26762 89
imp 278 26763
imp 11033 26764
imp 23691 26765
imp 2230 26766
imp 8070 23737
imp 223 26768
all 26769
* 897 5
s 24857
= 26771 26772
imp 26773 89
all 26774
imp 26775 89
imp 26776 89
all 26777
imp 26778 89
imp 336 26779
imp 13282 26780
imp 26770 26781
imp 1451 26782
all 26783
= 59 902
imp 26785 89
all 26786
imp 26787 89
imp 614 26788
imp 223 26789
all 26790
* 930 5
* 23006 1
s 26793
= 26792 26794
imp 26795 89
all 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 336 26801
imp 625 26802
imp 26791 26803
imp 2929 26804
all 26805
all 26806
spec 646 112 3125
spec 26807 17 26808
spec 26784 17 26809
spec 26767 5 26810
mp 610 26811 3125
mp 621 26812 3125
mp 13867 26813 13893
mp 952 26814 3125
= 7 360
imp 26816 89
all 26817
imp 26818 89
* 24962 17
s 26820
= 24990 26821
imp 26822 89
all 26823
imp 26824 89
imp 26819 26825
all 26826
imp 26827 89
all 26828
imp 26829 89
= 7 1001
imp 26831 89
all 26832
imp 26833 89
* 23936 1
* 23967 17
s 26836
= 26835 26837
imp 26838 89
all 26839
imp 26840 89
imp 26834 26841
all 26842
imp 26843 89
all 26844
imp 26845 89
* 127 26821
+ 26847 17
* 24962 26848
s 26849
= 24990 26850
imp 26851 89
all 26852
imp 26853 89
imp 26819 26854
all 26855
* 17 24821
+ 26857 1
spec 26844 26858 3125
* 930 1
= 26860 5
imp 26861 89
all 26862
imp 26863 89
s 25064
* 24683 26865
* 112 26865
+ 26867 5
* 23693 26868
s 26869
= 1 26850
* 24962 1
s 26872
* 127 26873
+ 26874 1
* 24962 26875
s 26876
* 24964 26873
= 26877 26878
* 23967 1
s 26880
* 5 26881
+ 26882 1
* 23967 26883
s 26884
* 23967 5
s 26886
* 26887 26881
= 26885 26888
all 26889
spec 657 23693 3125
spec 26890 112 26891
spec 26879 5 26892
refl 26870
law 26894
subst 26871 26870 26866 26893 26895
imp 3441 89
* 24964 26821
= 24990 26898
imp 26899 89
all 26900
imp 26901 89
* 23967 359
s 26903
= 26860 26904
imp 26905 89
all 26906
imp 26907 89
* 26904 5
= 26860 26909
imp 26910 89
all 26911
imp 26912 89
imp 26908 26913
= 24914 17
imp 26915 89
all 26916
imp 26917 89
= 24914 69
imp 26919 89
all 26920
imp 26921 89
imp 26918 26922
all 26923
* 193 750
s 26925
spec 540 26926 3125
spec 26924 24683 26927
spec 26914 26865 26928
= 26835 26904
imp 26930 89
all 26931
imp 26932 89
imp 6154 26933
spec 26934 1 3125
spec 210 1 3125
spec 209 127 26936
spec 217 1 3125
spec 216 127 26938
mp 26819 26939 3125
mp 2296 26937 26940
mp 26897 26941 3125
mp 394 26935 26942
mp 24994 26929 26943
mp 26902 3125 26944
intro 26945
* 23967 112
s 26947
* 26904 26948
= 26835 26949
imp 26950 89
all 26951
imp 26952 89
subst 1748 1 127 3125 3128
* 1001 902
s 26955
* 26956 1
= 26957 5
imp 26958 89
all 26959
imp 26960 89
* 26865 24683
= 1 26898
* 24964 1
* 1 24964
= 26964 26965
spec 66 24683 3125
spec 26966 26865 26967
refl 26866
law 26969
subst 26963 26866 26962 26968 26970
* 22976 1
= 26972 26821
imp 26973 89
all 26974
imp 26975 89
= 26957 26948
imp 26977 89
all 26978
imp 26979 89
* 26948 5
= 26957 26981
imp 26982 89
all 26983
imp 26984 89
imp 26980 26985
* 2601 935
s 26987
* 26988 1
= 26989 17
imp 26990 89
all 26991
imp 26992 89
= 26989 69
imp 26994 89
all 26995
imp 26996 89
imp 26993 26997
all 26998
spec 540 22947 3125
spec 26999 26865 27000
spec 26986 24683 27001
* 22947 17
= 27003 26865
spec 26974 17 3125
mp 27004 27005 3125
intro 27006
mp 26976 27002 27007
subst 26961 26962 26866 26971 27008
subst 26953 127 1 26954 27009
mp 26902 3125 27010
intro 27011
mp 26897 26946 27012
intro 27013
dne 27014
subst 26864 26866 26870 26896 27015
intro 27016
gen 27017
mp 26856 26859 27018
intro 27019
mp 26846 3125 27020
intro 27021
gen 27022
mp 26752 3125 27023
intro 27024
dne 27025
mp 26830 3125 27026
intro 27027
gen 27028
mp 26755 26815 27029
intro 27030
dne 27031
mp 26748 3125 27032
intro 27033
gen 27034
mp 26692 26733 27035
intro 27036
dne 27037
intro 27038
intro 27039
gen 27040
mp 26706 26729 27041
mp 26695 26698 27042
intro 27043
intro 27044
gen 27045
gen 27046
mp 685 26688 27047
intro 27048
s 148
* 17 27050
+ 27051 5
* 112 27052
s 27053
= 27054 1
* 17 17
* 5 27056
* 1 27057
+ 3123 2139
+ 27058 27059
+ 51 27060
s 279
* 27062 27050
= 1 27063
= 27063 1
+ 51 2139
+ 51 3123
* 27066 27067
+ 51 14060
+ 51 1921
* 27069 27070
= 27071 1
+ 27058 2139
+ 27067 27073
* 5 25804
+ 27075 14060
+ 27070 27076
= 27077 1
+ 3123 27073
+ 51 27079
+ 1921 27076
+ 51 27081
= 27082 219
+ 27075 1
+ 1921 27084
+ 27075 5918
= 27085 27086
+ 19851 8
+ 5 19920
= 27088 27089
all 27090
spec 34 3123 3125
spec 27091 27058 27092
spec 27087 2139 27093
refl 27080
law 27095
subst 27083 27079 27060 27094 27096
+ 27070 1
+ 51 5918
= 27098 27099
spec 8564 3123 8565
spec 27100 27073 27101
subst 27078 27080 27061 27097 27102
* 51 27067
* 2139 27067
+ 27104 27105
* 51 27070
* 14060 27070
+ 27107 27108
= 27109 1
+ 27067 27105
+ 27070 27108
= 27112 27098
= 27108 1
+ 2139 27058
spec 14063 27058 14064
* 2139 3123
+ 26089 27117
* 14060 51
* 14060 1921
+ 27119 27120
= 27121 1
+ 2139 27117
+ 14060 27120
= 27124 14061
= 27120 1
* 1 27056
* 5 27127
* 5 25803
* 17 27129
= 27130 1
* 64 27056
spec 26098 27056 26099
* 59 27056
* 69 25803
* 1 25803
= 27135 27136
spec 66 5 3125
spec 16445 1 27138
refl 27134
law 27140
subst 27137 59 64 27139 27141
= 1 27135
* 148 1
* 112 59
= 27144 27145
all 27146
spec 86 5 3125
spec 27147 1 27148
spec 84 27056 27149
subst 27143 27134 27128 27150 27141
subst 27131 27134 27132 27142 27151
subst 27131 27132 27058 27133 27152
* 17 3123
* 5 27154
* 112 1921
* 17 27156
= 27157 70
= 27156 1
* 3123 17
* 1921 1
* 5 313
= 27161 27162
spec 85 17 20383
spec 27163 17 27164
* 70 17
* 148 112
= 27167 1209
refl 27166
law 27169
subst 27168 70 3123 16447 27170
= 1 27167
spec 19880 1 19881
spec 27146 17 27173
subst 27172 27166 27154 27174 27170
subst 27159 27166 27160 27171 27175
subst 27159 27160 27127 27165 27176
refl 27155
law 27178
subst 27158 27154 27127 27177 27179
* 17 313
= 26116 27181
spec 27147 17 27148
spec 27182 3123 27183
subst 27126 27155 27128 27180 27184
subst 27126 27128 27058 27153 27185
refl 27123
law 27187
subst 27125 27117 27058 27186 27188
+ 1 27120
= 27121 27190
spec 53 2139 3125
refl 27118
law 27193
subst 27191 26089 2139 27192 27194
subst 27122 27123 27115 27189 27195
* 14060 219
+ 27119 26116
= 27197 27198
* 16605 8
* 16605 5
+ 27201 26027
= 27200 27202
all 27203
spec 74 2139 3125
spec 27204 51 27205
spec 27199 3123 27206
subst 27114 27118 27115 27196 27207
subst 27114 27115 27073 27116 27208
refl 27111
law 27210
subst 27113 27105 27073 27209 27211
+ 1 27108
= 27109 27213
= 27107 1
* 51 51
* 51 3123
+ 27216 27217
* 51 1921
+ 27216 27219
= 27220 1
+ 51 27217
+ 51 27219
= 27223 219
spec 56 3123 3125
refl 27222
law 27226
subst 27224 27217 3123 27225 27227
+ 1 27219
= 27220 27229
spec 56 51 3125
refl 27218
law 27232
subst 27230 27216 51 27231 27233
subst 27221 27222 27067 27228 27234
* 51 219
+ 27216 55
= 27236 27237
spec 26565 51 26566
spec 27238 3123 27239
subst 27215 27218 27067 27235 27240
refl 27106
law 27242
subst 27214 27104 27067 27241 27243
subst 27110 27111 27074 27212 27244
* 27069 1
+ 55 26116
= 27246 27247
spec 9033 2139 9034
spec 27248 27067 27249
subst 27072 27106 27074 27245 27250
subst 27072 27074 27061 27103 27251
* 27066 648
* 27069 27050
= 27254 27246
= 27050 1
+ 3123 51
+ 1 1921
= 5918 27258
spec 15 3123 3125
spec 27259 51 27260
s 3123
+ 1921 51
= 1 27263
= 27263 1
+ 3123 0
s 27266
+ 1921 0
s 27268
= 27269 193
add0 3123
law 27271
refl 27267
law 27273
subst 27270 27266 3123 27272 27274
addS 3123 0
law 27276
subst 27265 27267 27262 27275 27277
refl 27257
law 27279
subst 27264 27257 27262 27278 27280
= 27050 193
refl 648
law 27283
subst 27282 70 3123 16447 27284
subst 27256 27262 27257 27281 27285
subst 27256 27257 27067 27261 27286
refl 27253
law 27288
subst 27255 648 27067 27287 27289
* 1 27050
= 27063 27291
= 27062 1
+ 2139 51
spec 14063 51 14064
s 2139
+ 14060 51
= 1 27297
= 27297 1
+ 2139 0
s 27300
+ 14060 0
s 27302
= 27303 193
add0 2139
law 27305
refl 27301
law 27307
subst 27304 27300 2139 27306 27308
addS 2139 0
law 27310
subst 27299 27301 27296 27309 27311
refl 27294
law 27313
subst 27298 27294 27296 27312 27314
= 27062 193
refl 653
law 27317
subst 27316 69 2139 14054 27318
subst 27293 27296 27294 27315 27319
subst 27293 27294 27066 27295 27320
refl 654
law 27322
subst 27292 653 27066 27321 27323
subst 27065 27253 27068 27290 27324
subst 27065 27068 27061 27252 27325
subst 27064 654 27061 27326 27323
+ 27060 51
+ 1921 14060
+ 27075 27329
+ 27330 51
= 27331 1
+ 51 27059
+ 27058 27333
+ 27075 219
+ 51 27084
= 27335 27336
* 17 25826
+ 27338 8
+ 27338 1
+ 5 27340
= 27339 27341
all 27342
spec 34 27058 3125
spec 27343 51 27344
spec 27337 27059 27345
+ 27059 51
+ 27058 27347
+ 27329 51
+ 27075 27349
= 27350 27084
= 27349 1
+ 3123 27066
+ 1921 219
= 27354 27099
spec 27091 51 27092
spec 27355 2139 27356
+ 3123 27294
+ 1921 27297
= 27359 5918
refl 27358
law 27361
subst 27360 27294 27066 27295 27362
+ 27329 1
+ 1921 14061
= 27364 27365
+ 19851 5
+ 27367 1
= 27368 27088
all 27369
spec 23 3123 3125
spec 27370 2139 27371
spec 27366 51 27372
subst 27352 27358 27353 27363 27373
subst 27352 27353 27333 27357 27374
refl 27348
law 27376
subst 27351 27347 27333 27375 27377
+ 27330 1
+ 27075 27364
= 27379 27380
+ 27338 5
+ 27382 1
= 27383 27339
all 27384
spec 23 27058 3125
spec 27385 27059 27386
spec 27381 51 27387
subst 27332 27348 27334 27378 27388
subst 27332 27334 27061 27346 27389
s 27060
= 1 27331
+ 27060 0
s 27393
+ 27330 0
s 27395
= 27396 193
add0 27060
law 27398
refl 27394
law 27400
subst 27397 27393 27060 27399 27401
addS 27060 0
law 27403
subst 27332 27394 27391 27402 27404
refl 27328
law 27406
subst 27392 27328 27391 27405 27407
= 27054 193
= 27053 1
* 1 2139
+ 27411 5
+ 1 27412
* 17 27413
* 5 14060
+ 27415 17
+ 5 27416
* 112 27417
= 27418 1
* 17 27412
+ 70 27420
* 112 27416
+ 148 27422
= 27423 1
+ 3123 27420
+ 1921 27422
= 27426 5918
= 27422 1
* 17 27411
+ 27429 69
* 112 27415
+ 27431 279
= 27432 1
+ 27058 69
+ 27075 279
= 27435 27084
refl 27434
law 27437
subst 27436 69 2139 14054 27438
= 27432 14172
= 27431 1
* 17 2139
* 1 27442
* 5 26461
= 27444 59
= 26461 1
* 2139 17
spec 27182 17 27183
* 69 17
= 26467 1209
refl 27449
law 27451
subst 27450 69 2139 14054 27452
= 1 26467
* 279 1
* 112 70
= 27455 27456
spec 19880 5 19881
spec 27457 17 27458
subst 27454 27449 27442 27459 27452
subst 27446 27449 27447 27453 27460
subst 27446 27447 27057 27448 27461
refl 27443
law 27463
subst 27445 27442 27057 27462 27464
* 3123 2139
spec 27163 2139 27164
* 70 2139
* 148 14060
= 27469 25802
refl 27468
law 27471
subst 27470 70 3123 16447 27472
= 1 27469
spec 27146 2139 27173
subst 27474 27468 27429 27475 27472
subst 27441 27468 27466 27473 27476
subst 27441 27466 27443 27467 27477
subst 27441 27443 27058 27465 27478
refl 27430
law 27480
subst 27440 27429 27058 27479 27481
subst 27433 27434 27073 27439 27482
+ 27415 1
* 112 27484
+ 27431 313
= 27485 27486
spec 12707 27411 12708
spec 27487 5 27488
subst 27428 27430 27073 27483 27489
refl 27425
law 27491
subst 27427 27420 27073 27490 27492
+ 1 27422
= 27423 27494
refl 27421
law 27496
subst 27495 70 3123 16447 27497
subst 27424 27425 27079 27493 27498
spec 12707 1 12708
spec 25243 27412 27500
subst 27419 27421 27079 27499 27501
subst 27419 27079 27060 27094 27502
= 27053 313
= 27052 1
+ 27412 1
+ 27416 5
= 27507 1
+ 27411 13
+ 27415 8
+ 5 27484
= 27510 27511
* 17 16605
+ 27513 8
+ 27513 1
+ 5 27515
= 27514 27516
all 27517
spec 34 27411 3125
spec 27518 1 27519
spec 27512 5 27520
+ 27411 8
+ 27415 18
= 27523 27484
refl 27522
law 27525
subst 27524 8 13 25411 27526
+ 27416 1
+ 27415 25
= 27528 27529
+ 27513 5
+ 27531 1
= 27532 27514
all 27533
spec 23 27411 3125
spec 27534 5 27535
spec 27530 1 27536
subst 27508 27522 27509 27527 27537
subst 27508 27509 27413 27521 27538
= 27052 13
= 27051 1
* 5 27067
* 17 27070
= 27543 1
+ 5 27411
spec 8616 27411 8617
* 5 3123
+ 8941 27547
* 17 1921
+ 10485 27549
= 27550 1
+ 5 27547
+ 17 27549
= 27553 25
= 27549 1
* 64 17
spec 26098 17 26099
* 59 17
* 69 112
= 27559 1209
refl 27558
law 27561
subst 27560 59 64 27139 27562
= 1 27559
spec 84 17 27149
subst 27564 27558 27547 27565 27562
subst 27555 27558 27556 27563 27566
subst 27555 27556 27411 27557 27567
refl 27552
law 27569
subst 27554 27547 27411 27568 27570
+ 1 27549
= 27550 27572
refl 27548
law 27574
subst 27573 8941 5 20203 27575
subst 27551 27552 27545 27571 27576
spec 25259 3123 25260
subst 27544 27548 27545 27577 27578
subst 27544 27545 27412 27546 27579
= 27051 70
refl 649
law 27582
subst 27581 648 27067 27287 27583
subst 27541 27542 27412 27580 27584
refl 650
law 27586
subst 27540 649 27412 27585 27587
subst 27505 27506 27413 27539 27588
refl 651
law 27590
subst 27504 650 27413 27589 27591
subst 27410 27414 27060 27503 27592
refl 652
law 27594
subst 27409 651 27060 27593 27595
subst 27055 27391 27328 27408 27596
subst 27055 27328 27061 27390 27597
subst 27055 27061 654 27327 27598
gen 27599
gen 27600
gen 27601
mp 658 27049 27602
intro 27603
* 22335 5
* 22947 1
s 27606
= 27605 27607
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
= 58 359
imp 27615 89
all 27616
spec 23690 193 3125
spec 229 1 3125
mp 229 27618 27619
imp 848 186
imp 12438 27621
spec 10730 17 10731
spec 27622 112 27623
+ 193 5
= 27625 17
spec 251 5 3125
+ 6 17
= 27628 1
+ 51 13
+ 168 5
= 1 27631
= 27631 1
+ 8599 5
= 27634 1
+ 51 18
= 27636 219
refl 8562
law 27638
subst 27637 8 13 25411 27639
+ 8599 1
+ 51 25
= 27641 27642
spec 8564 5 8565
spec 27643 1 27644
subst 27635 8562 27630 27640 27645
= 27631 13
refl 7
law 27648
subst 27647 6 8560 8638 27649
subst 27633 8561 27630 27646 27650
subst 27632 7 27630 27651 27649
+ 219 5
spec 8564 1 8565
spec 8563 5 27654
= 27628 42
refl 27625
law 27657
subst 27656 193 219 16395 27658
subst 27629 27653 27630 27655 27659
subst 27629 27630 7 27652 27660
subst 27629 7 17 3125 27661
mp 27626 27627 27662
intro 27663
mp 253 27624 27664
mp 13219 27665 3125
mp 278 27620 27666
* 23827 5
s 26972
= 27668 27669
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
all 27674
imp 27675 89
* 22335 1
* 22334 22334
* 22334 27678
s 27679
= 27677 27680
imp 27681 89
all 27682
= 219 22334
imp 27684 89
all 27685
imp 27686 89
spec 598 626 3125
= 219 365
imp 27689 89
all 27690
imp 27691 89
imp 223 27692
imp 24770 27693
spec 528 168 3125
spec 27694 359 27695
mp 15713 27696 24800
mp 1451 27697 3125
mp 27687 27688 27698
* 360 902
s 27700
* 27701 5
s 26957
= 27702 27703
imp 27704 89
all 27705
imp 27706 89
imp 27707 89
all 27708
imp 27709 89
* 357 17
* 357 23826
* 27711 27712
+ 27713 5
* 23827 27714
= 27715 27669
imp 27716 89
all 27717
imp 27718 89
* 231 22334
* 6933 27720
+ 27721 1
spec 27708 27722 3125
* 22335 27722
* 22947 27721
s 27725
= 27724 27726
spec 27717 27721 3125
= 27715 1
* 22335 27721
+ 27730 27677
* 23827 27713
+ 27732 27668
= 27733 1
+ 27730 27680
* 23826 23826
* 23826 27736
s 27737
+ 27732 27738
= 27739 1
* 751 27721
s 27741
+ 27730 27742
* 22885 27713
s 27744
+ 27732 27745
= 27746 1
+ 22335 751
* 27748 27721
s 27749
+ 23827 22885
* 27751 27713
s 27752
* 1 27713
s 27754
= 27753 27755
= 1 22976
= 22976 1
+ 231 168
* 27759 750
s 27760
+ 357 231
* 27762 757
s 27763
= 27764 1
+ 22334 751
s 27766
= 1 27751
+ 23827 1
+ 23826 1
s 27770
= 27769 27771
spec 11 22334 3125
spec 27772 751 27773
refl 27748
law 27775
subst 27768 27748 27767 27774 27776
= 27764 193
* 27762 1
+ 368 236
= 27779 27780
+ 360 5
* 27782 1
+ 24405 59
= 27783 27784
all 27785
spec 80 231 3125
spec 27786 168 27787
spec 27781 750 27788
refl 27761
law 27790
subst 27778 27760 27766 27789 27791
subst 27765 27767 27748 27777 27792
s 20277
= 22976 27794
+ 231 17
s 27796
= 1 27762
addS 231 17
law 27799
refl 27759
law 27801
subst 27798 27759 27797 27800 27802
= 360 193
+ 357 112
= 1 27805
refl 27796
law 27807
subst 27806 27796 127 3125 27808
refl 357
law 27810
subst 27804 127 27796 27809 27811
subst 25384 27797 27759 27803 27812
refl 22947
law 27814
subst 27795 357 27759 27813 27815
subst 27758 27761 27748 27793 27816
subst 27757 22947 27748 27817 27815
refl 27750
law 27819
subst 27756 27748 22947 27818 27820
+ 27730 27741
s 27822
+ 27732 27744
s 27824
= 27825 193
= 1 27752
* 27751 1
* 23827 1
* 22885 1
+ 27829 27830
= 27828 27831
+ 27701 5
* 27833 1
* 27701 1
+ 27835 59
= 27834 27836
all 27837
spec 80 22335 3125
spec 27838 751 27839
spec 27832 27721 27840
refl 27749
law 27842
subst 27827 27749 27822 27841 27843
refl 27823
law 27845
subst 27826 27822 27749 27844 27846
addS 27730 27741
law 27848
subst 27747 27823 27750 27847 27849
subst 27747 27750 27726 27821 27850
+ 27732 193
= 27739 27852
= 1 27744
= 27744 1
* 168 6933
* 750 27720
* 27856 27857
* 757 27712
* 1 27859
= 27860 27737
* 231 27711
= 1 27862
= 27862 1
* 168 5
* 231 27865
* 231 17
* 357 27867
= 27868 368
refl 27866
law 27870
subst 27869 27865 750 3125 27871
+ 27415 1921
+ 2139 27873
+ 5 27874
= 1 27868
= 27868 1
+ 5 2139
* 10964 27878
* 20493 25806
= 27880 1
+ 27878 27873
+ 25806 1
+ 17 14061
= 27883 27884
spec 25142 2139 25143
spec 27885 27873 27886
* 51 27878
* 112 27878
+ 27888 27889
* 51 25806
* 127 25806
+ 27891 27892
= 27893 1
+ 27878 27889
+ 25806 27892
= 27896 27883
= 27892 1
+ 1921 27415
= 19920 19852
spec 15 1921 3125
spec 27900 27415 27901
* 112 2139
+ 148 27903
* 127 14060
+ 146 27905
= 27906 1
+ 1921 27903
+ 19851 27905
= 27909 19920
= 27905 1
* 5 279
* 17 385
= 27913 70
refl 27912
law 27915
subst 27914 279 14060 26168 27916
* 1921 17
* 19851 1
* 17 8900
= 27919 27920
spec 27147 112 27148
spec 27921 17 27922
* 148 17
* 146 112
= 27925 1209
refl 27924
law 27927
subst 27926 148 1921 26496 27928
= 1 27925
* 146 1
* 127 70
= 27931 27932
spec 20397 5 20398
spec 27933 17 27934
subst 27930 27924 27903 27935 27928
subst 27911 27924 27918 27929 27936
subst 27911 27918 27912 27923 27937
subst 27911 27912 27415 27917 27938
refl 27908
law 27940
subst 27910 27903 27415 27939 27941
+ 1 27905
= 27906 27943
refl 27904
law 27945
subst 27944 148 1921 26496 27946
subst 27907 27908 27899 27942 27947
* 127 25
+ 146 8900
= 27949 27950
all 8924
spec 74 112 3125
spec 27952 5 27953
spec 27951 2139 27954
subst 27898 27904 27899 27948 27955
subst 27898 27899 27873 27902 27956
refl 27895
law 27958
subst 27897 27889 27873 27957 27959
+ 1 27892
= 27893 27961
= 27891 1
* 51 2139
+ 452 27964
+ 3132 26541
= 27966 1
+ 5 27964
+ 17 26541
= 27969 25
spec 56 2139 3125
refl 27968
law 27972
subst 27970 27964 2139 27971 27973
+ 1 26541
= 27966 27975
refl 27965
law 27977
subst 27976 452 5 9395 27978
subst 27967 27968 27878 27974 27979
spec 26561 2139 26567
subst 27963 27965 27878 27980 27981
refl 27890
law 27983
subst 27962 27888 27878 27982 27984
subst 27894 27895 27882 27960 27985
spec 26659 27878 26660
subst 27881 27890 27882 27986 27987
subst 27881 27882 27875 27887 27988
* 10964 27865
* 20493 27867
= 27991 26657
= 27867 1
* 8599 5
* 10964 17
= 27995 1
+ 452 69
+ 3132 279
= 27998 1
+ 5 69
+ 17 279
= 28001 25
refl 28000
law 28003
subst 28002 69 2139 14054 28004
= 27998 14172
refl 27997
law 28007
subst 28006 452 5 9395 28008
subst 27999 28000 27878 28005 28009
= 26639 26642
spec 9033 17 9034
spec 28011 5 28012
subst 27996 27997 27878 28010 28013
= 27867 3123
refl 27865
law 28016
subst 28015 168 8599 20483 28017
subst 27993 27994 27878 28014 28018
refl 27990
law 28020
subst 27992 27865 27878 28019 28021
* 1 27867
= 27868 28023
subst 28024 231 10964 10999 27871
subst 27877 27990 27879 28022 28025
subst 27877 27879 27875 27989 28026
subst 27876 27866 27875 28027 27871
+ 5 1921
* 8599 28029
+ 17 19851
* 10964 28031
= 28032 1
+ 2139 27415
+ 28029 28034
+ 14060 27513
+ 28031 28036
= 28037 1
+ 1921 28034
+ 5 28039
+ 19851 28036
+ 17 28041
= 28042 25
= 28041 1
+ 2139 27899
+ 19851 27513
+ 14060 28046
= 28047 14061
refl 28045
law 28049
subst 28048 27899 27873 27902 28050
+ 19851 14061
+ 14060 19920
= 28052 28053
+ 1009 8
+ 5 19921
= 28055 28056
all 28057
spec 34 1921 3125
spec 28058 2139 28059
spec 28054 27415 28060
subst 28044 28045 27874 28051 28061
refl 28040
law 28063
subst 28043 28039 27874 28062 28064
+ 28031 1
+ 17 19920
= 28066 28067
spec 25142 1921 25143
spec 28068 28034 28069
subst 28038 28040 27875 28065 28070
* 51 28029
* 17 28029
+ 28072 28073
* 51 28031
* 112 28031
+ 28075 28076
= 28077 1
+ 28029 28073
+ 28031 28076
= 28080 28066
= 28076 1
+ 69 27549
* 112 19851
+ 279 28084
= 28085 1
+ 2139 27549
+ 14060 28084
= 28088 14061
= 28084 1
* 2139 112
spec 27182 112 27183
* 279 127
= 28093 8892
refl 27559
law 28095
subst 28094 69 2139 14054 28096
= 1 28093
spec 27457 112 27458
subst 28098 27559 27549 28099 28096
subst 28090 27559 28091 28097 28100
subst 28090 28091 27415 28092 28101
refl 28087
law 28103
subst 28089 27549 27415 28102 28104
+ 1 28084
= 28085 28106
refl 28083
law 28108
subst 28107 69 2139 14054 28109
subst 28086 28087 28034 28105 28110
* 112 25
+ 279 313
= 28112 28113
spec 12707 5 12708
spec 28114 1921 28115
subst 28082 28083 28034 28111 28116
refl 28079
law 28118
subst 28081 28073 28034 28117 28119
+ 1 28076
= 28077 28121
= 28075 1
+ 452 27219
* 51 19851
+ 3132 28125
= 28126 1
+ 5 27219
+ 17 28125
= 28129 25
spec 56 1921 3125
refl 28128
law 28132
subst 28130 27219 1921 28131 28133
+ 1 28125
= 28126 28135
refl 28124
law 28137
subst 28136 452 5 9395 28138
subst 28127 28128 28029 28134 28139
spec 26561 1921 26567
subst 28123 28124 28029 28140 28141
refl 28074
law 28143
subst 28122 28072 28029 28142 28144
subst 28078 28079 28035 28120 28145
spec 28011 28029 28012
subst 28033 28074 28035 28146 28147
subst 28033 28035 27875 28071 28148
* 8599 6933
* 10964 27711
= 28151 26639
= 27711 1
* 10964 5
* 20493 17
= 28155 1
+ 452 148
+ 3132 146
= 28158 1
+ 5 148
+ 17 146
= 28161 25
refl 28160
law 28163
subst 28162 148 1921 26496 28164
+ 1 146
= 28158 28166
refl 28157
law 28168
subst 28167 452 5 9395 28169
subst 28159 28160 28029 28165 28170
spec 26659 5 26660
subst 28156 28157 28029 28171 28172
= 27711 3123
refl 6933
law 28175
subst 28174 231 10964 10999 28176
subst 28153 28154 28029 28173 28177
refl 28150
law 28179
subst 28152 6933 28029 28178 28180
* 1 27711
= 27862 28182
refl 27856
law 28184
subst 28183 168 8599 20483 28185
subst 27864 28150 28030 28181 28186
subst 27864 28030 27875 28149 28187
subst 27864 27875 27866 28028 28188
subst 27864 27866 22334 27872 28189
subst 27863 27856 22334 28190 28185
* 23826 1
= 28192 27737
= 1 27859
= 27859 1
* 750 231
* 28196 22334
* 757 357
* 28198 23826
* 1 23826
= 28199 28200
= 10177 20277
spec 66 750 3125
spec 28202 231 28203
refl 28197
law 28205
subst 28201 28196 22334 28204 28206
= 1 28199
* 28198 1
* 757 368
= 28209 28210
* 19775 1
* 902 59
= 28212 28213
all 28214
spec 86 750 3125
spec 28215 231 28216
spec 28211 22334 28217
subst 28208 28197 27857 28218 28206
subst 28195 28197 27678 28207 28219
refl 27857
law 28221
subst 28194 27857 27678 28220 28222
refl 27679
law 28224
subst 28193 27678 27857 28223 28225
subst 27861 22334 27856 28191 28226
* 27711 1
* 22885 28228
* 27862 10177
= 28229 28230
* 22931 59
* 365 10202
= 28232 28233
all 28234
* 21014 59
* 1182 70
= 28236 28237
all 28238
all 28239
spec 605 168 3125
spec 28240 750 28241
spec 28235 6933 28242
spec 28231 27720 28243
subst 27855 27858 27679 28227 28244
refl 27741
law 28246
subst 27854 27741 27679 28245 28247
refl 27735
law 28249
subst 27853 27679 27741 28248 28250
subst 27740 27743 27726 27851 28251
+ 27732 1
= 27733 28253
refl 27731
law 28255
subst 28254 27677 27680 3125 28256
subst 27734 27735 27726 28252 28257
+ 27713 1
* 23827 28259
+ 27732 27829
= 28260 28261
* 27701 8
+ 27702 27835
= 28263 28264
all 28265
spec 74 22335 3125
spec 28266 27721 28267
spec 28262 1 28268
subst 27729 27731 27726 28258 28269
mp 27727 27728 28270
intro 28271
mp 27719 27723 28272
intro 28273
mp 27710 3125 28274
intro 28275
gen 28276
mp 27683 27699 28277
intro 28278
dne 28279
mp 27676 3125 28280
intro 28281
gen 28282
mp 27617 27667 28283
intro 28284
dne 28285
mp 27614 3125 28286
intro 28287
gen 28288
mp 335 3125 28289
intro 28290
dne 28291
intro 28292
intro 28293
intro 28294
intro 28295
gen 28296
gen 28297
gen 28298
gen 28299
mp 647 27604 28300
intro 28301
* 385 69
= 28303 1
* 112 83
* 112 69
* 127 28306
= 28307 1
* 112 26097
* 146 148
= 1 28310
spec 27933 70 27934
refl 601
law 28313
subst 28311 601 28309 28312 28314
= 28307 8900
= 28306 1
* 17 148
= 1 28318
= 28318 1
= 28318 70
refl 26097
law 28322
subst 28321 70 3123 16447 28323
subst 28320 27547 27411 27568 28324
subst 28319 26097 27411 28325 28323
* 17 64
= 27903 1
* 1 69
= 27912 59
refl 28329
law 28331
subst 28330 69 2139 14054 28332
* 3123 5
spec 27163 5 27164
* 70 5
= 27924 3123
refl 28336
law 28338
subst 28337 70 3123 16447 28339
= 1 27924
spec 27146 5 27173
subst 28341 28336 28327 28342 28339
subst 28328 28336 28334 28340 28343
subst 28328 28334 28329 28335 28344
subst 28328 28329 27411 28333 28345
= 28306 313
refl 83
law 28348
subst 28347 59 64 27139 28349
subst 28317 28327 27411 28346 28350
subst 28317 27411 26097 28326 28351
refl 28305
law 28353
subst 28316 83 26097 28352 28354
subst 28308 28309 601 28315 28355
spec 26476 59 26477
subst 28304 28305 601 28356 28357
gen 28358
gen 28359
gen 28360
gen 28361
mp 606 28302 28362
intro 28363
spec 224 1 3125
mp 223 28365 3125
* 168 1
* 17 27056
s 28368
= 28367 28369
imp 28370 89
all 28371
imp 28372 89
s 59
* 6 28374
= 28375 593
spec 28371 28374 3125
s 64
* 193 28378
* 1 1
* 1 28380
s 28381
= 28379 28382
* 6 5
s 28384
* 15579 28385
= 28386 1
+ 28380 28381
+ 28380 28388
+ 28380 28389
+ 1 28390
+ 1 28391
+ 1 28392
+ 51 28393
+ 51 28394
* 193 193
* 193 28396
s 28397
* 6 6
* 6 28399
s 28400
= 1 28401
= 28401 1
+ 28394 51
+ 591 592
+ 591 28405
+ 591 28406
+ 5 28407
+ 5 28408
+ 5 28409
+ 51 28410
+ 28411 51
= 28412 1
+ 28393 51
+ 51 28414
+ 28410 51
+ 51 28416
= 28417 219
= 28416 1
+ 51 28392
+ 1 28420
spec 26596 28392 26598
+ 28392 51
+ 1 28423
+ 28409 51
+ 5 28425
= 28426 8
= 28425 1
+ 51 28391
+ 1 28429
spec 26596 28391 26598
+ 28391 51
+ 1 28432
+ 28408 51
+ 5 28434
= 28435 8
= 28434 1
+ 51 28390
+ 1 28438
spec 26596 28390 26598
+ 28390 51
+ 1 28441
+ 28407 51
+ 5 28443
= 28444 8
= 28443 1
+ 51 28389
+ 28380 28447
+ 591 219
+ 591 1
+ 51 28450
= 28449 28451
+ 27056 8
+ 27056 1
+ 5 28454
= 28453 28455
all 28456
spec 34 28380 3125
spec 28457 51 28458
spec 28452 28389 28459
+ 28389 51
+ 28380 28461
+ 28406 51
+ 591 28463
= 28464 28450
= 28463 1
+ 51 28388
+ 28380 28467
spec 28452 28388 28459
+ 28388 51
+ 28380 28470
+ 28405 51
+ 591 28472
= 28473 28450
= 28472 1
+ 51 28381
+ 28380 28476
spec 28452 28381 28459
+ 28381 51
+ 28380 28479
+ 592 51
+ 591 28481
= 28482 28450
+ 592 1
+ 1 592
= 28484 28485
spec 15 28381 3125
spec 28486 51 28487
refl 28480
law 28489
subst 28483 28479 28476 28488 28490
+ 28405 1
+ 591 28484
= 28492 28493
+ 27056 5
+ 28495 1
= 28496 28453
all 28497
spec 23 28380 3125
spec 28498 28381 28499
spec 28494 51 28500
subst 28475 28480 28477 28491 28501
subst 28475 28477 28467 28478 28502
refl 28471
law 28504
subst 28474 28470 28467 28503 28505
+ 28406 1
+ 591 28492
= 28507 28508
spec 28498 28388 28499
spec 28509 51 28510
subst 28466 28471 28468 28506 28511
subst 28466 28468 28447 28469 28512
refl 28462
law 28514
subst 28465 28461 28447 28513 28515
+ 28407 1
+ 591 28507
= 28517 28518
spec 28498 28389 28499
spec 28519 51 28520
subst 28446 28462 28448 28516 28521
subst 28446 28448 28438 28460 28522
refl 28442
law 28524
subst 28445 28441 28438 28523 28525
+ 28408 1
+ 5 28517
= 28527 28528
spec 22 28390 25178
spec 28529 51 28530
subst 28437 28442 28439 28526 28531
subst 28437 28439 28429 28440 28532
refl 28433
law 28534
subst 28436 28432 28429 28533 28535
+ 28409 1
+ 5 28527
= 28537 28538
spec 22 28391 25178
spec 28539 51 28540
subst 28428 28433 28430 28536 28541
subst 28428 28430 28420 28431 28542
refl 28424
law 28544
subst 28427 28423 28420 28543 28545
+ 28410 1
+ 5 28537
= 28547 28548
spec 22 28392 25178
spec 28549 51 28550
subst 28419 28424 28421 28546 28551
subst 28419 28421 28394 28422 28552
refl 28415
law 28554
subst 28418 28414 28394 28553 28555
+ 28411 1
+ 51 28547
= 28557 28558
spec 8564 28393 8565
spec 28559 51 28560
subst 28413 28415 28395 28556 28561
s 28394
= 1 28412
+ 28394 0
s 28565
+ 28411 0
s 28567
= 28568 193
add0 28394
law 28570
refl 28566
law 28572
subst 28569 28565 28394 28571 28573
addS 28394 0
law 28575
subst 28413 28566 28563 28574 28576
refl 28404
law 28578
subst 28564 28404 28563 28577 28579
= 28401 193
= 28400 1
+ 1 28380
+ 1 28583
+ 51 28584
* 219 28585
+ 5 591
+ 5 28587
+ 51 28588
* 8560 28589
= 28590 1
+ 1 28389
+ 28585 28592
+ 5 28406
+ 28589 28594
= 28595 1
+ 28584 28592
+ 51 28597
+ 28588 28594
+ 51 28599
= 28600 219
= 28599 1
+ 28583 28592
+ 1 28603
+ 28587 28594
+ 5 28605
= 28606 8
= 28605 1
+ 28380 28592
+ 1 28609
+ 591 28594
+ 5 28611
= 28612 8
+ 591 8
+ 5 28450
= 28614 28615
spec 28457 1 28458
spec 28616 28389 28617
refl 28610
law 28619
subst 28613 28609 28391 28618 28620
+ 28587 1
= 28622 28615
spec 22 28380 25178
spec 28623 28592 28624
subst 28608 28610 28392 28621 28625
refl 28604
law 28627
subst 28607 28603 28392 28626 28628
+ 28588 1
+ 5 28622
= 28630 28631
spec 22 28583 25178
spec 28632 28592 28633
subst 28602 28604 28393 28629 28634
refl 28598
law 28636
subst 28601 28597 28393 28635 28637
+ 28589 1
+ 51 28630
= 28639 28640
spec 8564 28584 8565
spec 28641 28592 28642
subst 28596 28598 28394 28638 28643
* 51 28585
* 1 28585
+ 28645 28646
* 51 28589
* 5 28589
+ 28648 28649
= 28650 1
+ 28585 28646
+ 28589 28649
= 28653 28639
= 28649 1
* 1 28584
+ 52 28656
* 5 28588
+ 8941 28658
= 28659 1
+ 1 28656
+ 5 28658
= 28662 8
= 28658 1
* 1 28583
+ 28380 28665
* 5 28587
+ 591 28667
= 28668 28450
* 5 8
+ 591 59
= 28670 28671
spec 73 1 8960
spec 28672 28380 28673
refl 28666
law 28675
subst 28669 28665 28388 28674 28676
spec 28672 28583 28673
subst 28664 28666 28389 28677 28678
refl 28661
law 28680
subst 28663 28656 28389 28679 28681
+ 1 28658
= 28659 28683
refl 28657
law 28685
subst 28684 52 1 8947 28686
subst 28660 28661 28592 28682 28687
spec 8959 28584 8961
subst 28655 28657 28592 28688 28689
refl 28652
law 28691
subst 28654 28646 28592 28690 28692
+ 1 28649
= 28650 28694
= 28648 1
* 51 28584
+ 27216 28697
* 51 28588
+ 27216 28699
= 28700 1
+ 51 28697
+ 51 28699
= 28703 219
= 28699 1
* 51 28583
+ 55 28706
* 51 28587
+ 452 28708
= 28709 1
+ 1 28706
+ 5 28708
= 28712 8
= 28708 1
* 51 28380
+ 55 28715
* 51 591
+ 452 28717
= 28718 1
+ 1 28715
+ 5 28717
= 28721 8
spec 56 28380 3125
refl 28720
law 28724
subst 28722 28715 28380 28723 28725
+ 1 28717
= 28718 28727
refl 28716
law 28729
subst 28728 55 1 9019 28730
subst 28719 28720 28583 28726 28731
spec 26565 1 26566
spec 26564 28380 28733
subst 28714 28716 28583 28732 28734
refl 28711
law 28736
subst 28713 28706 28583 28735 28737
+ 1 28708
= 28709 28739
refl 28707
law 28741
subst 28740 55 1 9019 28742
subst 28710 28711 28584 28738 28743
spec 26564 28583 28733
subst 28705 28707 28584 28744 28745
refl 28702
law 28747
subst 28704 28697 28584 28746 28748
+ 1 28699
= 28700 28750
refl 28698
law 28752
subst 28751 27216 51 27231 28753
subst 28701 28702 28585 28749 28754
spec 27238 28584 27239
subst 28696 28698 28585 28755 28756
refl 28647
law 28758
subst 28695 28645 28585 28757 28759
subst 28651 28652 28593 28693 28760
spec 9033 1 9034
spec 9032 28585 28762
subst 28591 28647 28593 28761 28763
subst 28591 28593 28394 28644 28764
* 219 28396
* 8560 28399
= 28767 9030
= 28399 1
* 219 219
* 8560 8560
= 28771 1
+ 219 28583
spec 8563 28583 27654
* 1 219
+ 27236 28775
* 51 8560
* 5 8560
+ 28777 28778
= 28779 1
+ 219 28775
+ 8560 28778
= 28782 8561
= 28778 1
+ 52 28380
+ 8941 591
+ 1 591
= 28786 28787
refl 28785
law 28789
subst 28788 52 1 8947 28790
spec 8959 1 8961
subst 28784 28785 28583 28791 28792
refl 28781
law 28794
subst 28783 28775 28583 28793 28795
+ 1 28778
= 28779 28797
= 28777 1
+ 27216 452
= 28800 1
+ 51 55
+ 51 452
= 28803 219
refl 28802
law 28805
subst 28804 55 1 9019 28806
= 28800 9023
refl 27237
law 28809
subst 28808 27216 51 27231 28810
subst 28801 28802 219 28807 28811
spec 27238 1 27239
subst 28799 27237 219 28812 28813
refl 28776
law 28815
subst 28798 27236 219 28814 28816
subst 28780 28781 28773 28796 28817
spec 9032 219 28762
subst 28772 28776 28773 28818 28819
subst 28772 28773 28585 28774 28820
* 219 193
* 8560 6
= 28823 9030
refl 28822
law 28825
subst 28824 193 219 16395 28826
* 1 6
= 28399 28828
refl 28396
law 28830
subst 28829 193 219 16395 28831
subst 28769 28822 28770 28827 28832
subst 28769 28770 28585 28821 28833
refl 28766
law 28835
subst 28768 28396 28585 28834 28836
* 1 28399
= 28400 28838
refl 28397
law 28840
subst 28839 193 219 16395 28841
subst 28582 28766 28586 28837 28842
subst 28582 28586 28394 28765 28843
refl 28398
law 28845
subst 28581 28397 28394 28844 28846
subst 28403 28563 28404 28580 28847
subst 28403 28404 28395 28562 28848
subst 28402 28398 28395 28849 28846
+ 51 219
+ 51 28583
* 28851 28852
+ 51 8560
+ 51 28587
* 28854 28855
= 28856 1
+ 1 28592
+ 51 28858
+ 28852 28859
+ 5 28594
+ 51 28861
+ 28855 28862
= 28863 1
+ 28583 28859
+ 51 28865
+ 28587 28862
+ 51 28867
= 28868 219
= 28867 1
+ 28380 28859
+ 1 28871
+ 591 28862
+ 5 28873
= 28874 8
= 28873 1
+ 28380 28858
+ 51 28877
+ 591 28861
+ 51 28879
= 28880 219
= 28879 1
spec 28616 28592 28617
subst 28882 28610 28392 28621 28883
refl 28878
law 28885
subst 28881 28877 28392 28884 28886
spec 28452 28858 28459
subst 28876 28878 28420 28887 28888
refl 28872
law 28890
subst 28875 28871 28420 28889 28891
spec 28623 28859 28624
subst 28870 28872 28421 28892 28893
subst 28870 28421 28394 28422 28894
refl 28866
law 28896
subst 28869 28865 28394 28895 28897
+ 28855 1
+ 51 28622
= 28899 28900
spec 8564 28583 8565
spec 28901 28859 28902
subst 28864 28866 28395 28898 28903
* 51 28852
* 219 28852
+ 28905 28906
* 51 28855
* 8560 28855
+ 28908 28909
= 28910 1
+ 28852 28906
+ 28855 28909
= 28913 28899
= 28909 1
+ 1 28388
+ 28852 28916
+ 5 28405
+ 28855 28918
= 28919 1
+ 28583 28916
+ 51 28921
+ 28587 28918
+ 51 28923
= 28924 219
= 28923 1
+ 28380 28916
+ 1 28927
+ 591 28918
+ 5 28929
= 28930 8
spec 28616 28388 28617
refl 28928
law 28933
subst 28931 28927 28592 28932 28934
spec 28623 28916 28624
subst 28926 28928 28858 28935 28936
refl 28922
law 28938
subst 28925 28921 28858 28937 28939
spec 28901 28916 28902
subst 28920 28922 28859 28940 28941
* 1 28852
+ 28905 28943
* 5 28855
+ 28908 28945
= 28946 1
+ 28852 28943
+ 28855 28945
= 28949 28899
= 28945 1
+ 52 28665
+ 8941 28667
= 28953 1
+ 1 28665
+ 5 28667
= 28956 8
refl 28955
law 28958
subst 28957 28665 28388 28674 28959
+ 1 28667
= 28953 28961
refl 28952
law 28963
subst 28962 52 1 8947 28964
subst 28954 28955 28916 28960 28965
spec 8959 28583 8961
subst 28951 28952 28916 28966 28967
refl 28948
law 28969
subst 28950 28943 28916 28968 28970
+ 1 28945
= 28946 28972
= 28908 1
+ 27216 28706
+ 27216 28708
= 28976 1
+ 51 28706
+ 51 28708
= 28979 219
refl 28978
law 28981
subst 28980 28706 28583 28735 28982
= 28976 28739
refl 28975
law 28985
subst 28984 27216 51 27231 28986
subst 28977 28978 28852 28983 28987
spec 27238 28583 27239
subst 28974 28975 28852 28988 28989
refl 28944
law 28991
subst 28973 28905 28852 28990 28992
subst 28947 28948 28917 28971 28993
spec 9032 28852 28762
subst 28915 28944 28917 28994 28995
subst 28915 28917 28859 28942 28996
refl 28912
law 28998
subst 28914 28906 28859 28997 28999
+ 1 28909
= 28910 29001
refl 28907
law 29003
subst 29002 28905 28852 28990 29004
subst 28911 28912 28860 29000 29005
* 28854 1
+ 55 9030
= 29007 29008
spec 9033 219 9034
spec 29009 28852 29010
subst 28857 28907 28860 29006 29011
subst 28857 28860 28395 28904 29012
* 193 1
s 29014
* 28851 29015
* 28854 28385
= 29017 29007
= 28385 1
+ 28583 51
+ 28587 51
= 29021 1
+ 51 28380
+ 1 29023
spec 26596 28380 26598
+ 28380 51
+ 1 29026
+ 591 51
+ 5 29028
= 29029 8
= 28450 28787
spec 15 28380 3125
spec 29031 51 29032
refl 29027
law 29034
subst 29030 29026 29023 29033 29035
spec 28623 51 28624
subst 29022 29027 29024 29036 29037
subst 29022 29024 28852 29025 29038
s 28583
= 1 29021
+ 28583 0
s 29042
+ 28587 0
s 29044
= 29045 193
add0 28583
law 29047
refl 29043
law 29049
subst 29046 29042 28583 29048 29050
addS 28583 0
law 29052
subst 29022 29043 29040 29051 29053
refl 29020
law 29055
subst 29041 29020 29040 29054 29056
= 28385 193
= 28384 1
* 219 1
* 8560 5
= 29061 1
+ 55 28380
+ 452 591
= 29064 28787
refl 29063
law 29066
subst 29065 55 1 9019 29067
spec 9032 1 28762
subst 29062 29063 28583 29068 29069
= 28384 64
refl 29014
law 29072
subst 29071 193 219 16395 29073
subst 29059 29060 28583 29070 29074
refl 29015
law 29076
subst 29058 29014 28583 29075 29077
subst 29019 29040 29020 29057 29078
subst 29019 29020 28852 29039 29079
refl 29016
law 29081
subst 29018 29015 28852 29080 29082
* 1 28385
= 28386 29084
s 193
= 15579 1
+ 219 51
+ 8560 51
= 29089 1
+ 51 15345
+ 51 8615
= 29092 219
refl 29091
law 29094
subst 29093 15345 219 16372 29095
spec 8563 51 27654
subst 29090 29091 28851 29096 29097
s 219
= 1 29089
+ 219 0
s 29101
+ 8560 0
s 29103
= 29104 193
add0 219
law 29106
refl 29102
law 29108
subst 29105 29101 219 29107 29109
addS 219 0
law 29111
subst 29090 29102 29099 29110 29112
refl 29088
law 29114
subst 29100 29088 29099 29113 29115
= 15579 193
refl 29086
law 29118
subst 29117 193 219 16395 29119
subst 29087 29099 29088 29116 29120
subst 29087 29088 28851 29098 29121
* 29086 29015
refl 29123
law 29124
subst 29085 29086 28851 29122 29125
subst 28387 29016 28853 29083 29126
subst 28387 28853 28395 29013 29127
subst 28387 28395 28398 28850 29128
subst 28383 193 5 15428 29129
mp 28376 28377 29130
intro 29131
mp 28373 3125 29132
intro 29133
gen 29134
mp 196 28366 29135
intro 29136
dne 29137
intro 29138
gen 29139
mp 599 28364 29140
intro 29141
imp 579 89
all 29143
= 24204 17
imp 29145 89
all 29146
imp 29147 89
imp 29148 89
imp 829 29149
imp 29150 89
imp 29151 89
all 29152
imp 29153 89
* 193 5
spec 248 29155 3125
spec 29154 17 29156
imp 837 89
all 29158
imp 29159 89
spec 29158 1 3125
imp 24211 837
* 627 1
+ 29163 5
= 29164 750
imp 29165 89
all 29166
imp 29167 89
imp 29168 89
imp 22070 29169
imp 29170 89
imp 29171 22079
all 29172
= 572 757
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
imp 476 29178
imp 29179 89
= 757 478
imp 29181 89
all 29182
imp 29183 89
imp 29184 89
imp 476 29185
imp 29186 89
imp 29180 29187
all 29188
all 29189
spec 583 112 3125
spec 29190 17 29191
spec 29173 5 29192
spec 29162 1 29193
mp 579 29194 3125
mp 485 29161 29195
intro 29196
mp 29160 3125 29197
intro 29198
gen 29199
mp 29144 29157 29200
intro 29201
dne 29202
gen 29203
gen 29204
gen 29205
mp 590 29142 29206
intro 29207
mp 578 3125 24350
intro 29209
dne 29210
mp 476 3125 29211
mp 576 3125 3125
intro 29213
intro 29214
mp 578 3125 29215
intro 29216
dne 29217
spec 706 1 3125
= 1 24363
subst 29220 572 127 3125 24371
subst 6761 572 478 24372 29221
mp 479 29219 29222
intro 29223
mp 708 3125 29224
intro 29225
gen 29226
mp 575 29218 29227
intro 29228
dne 29229
mp 482 29212 29230
intro 29231
intro 29232
gen 29233
gen 29234
gen 29235
gen 29236
mp 584 29208 29237
intro 29238
imp 2095 556
imp 223 29240
all 29241
imp 29242 560
imp 29243 89
imp 29244 89
imp 223 29245
imp 29246 89
imp 29247 89
all 29248
imp 29249 89
imp 568 29250
all 29251
imp 2138 556
imp 223 29253
all 29254
imp 29255 200
imp 29256 89
imp 29257 89
imp 223 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
ind 568
= 59 168
imp 29265 89
all 29266
imp 29267 89
imp 2138 29268
imp 223 29269
all 29270
imp 102 89
imp 29271 29272
imp 29273 89
imp 29274 89
imp 229 29275
imp 29276 89
spec 29261 193 3125
mp 229 3125 27619
spec 9547 0 14427
mp 223 29280 3125
mp 2138 29281 3125
mp 2134 15555 29282
intro 29283
dne 29284
intro 29285
intro 29286
gen 29287
mp 29271 3125 29288
mp 102 29289 24186
intro 29290
mp 29274 29279 29291
intro 29292
mp 29277 29278 29293
intro 29294
mp 29263 29264 29295
imp 15719 556
imp 223 29297
all 29298
imp 29299 15455
imp 29300 89
imp 29301 89
imp 223 29302
imp 29303 89
imp 29304 89
all 29305
imp 29306 89
* 5 168
= 219 29308
imp 29309 89
all 29310
imp 29311 89
* 17 231
= 59 29313
imp 29314 89
all 29315
imp 29316 89
imp 2095 29317
imp 223 29318
all 29319
= 113 29308
imp 29321 89
all 29322
imp 29323 89
imp 29324 89
imp 29320 29325
imp 29326 89
imp 29327 89
imp 29312 29328
imp 29329 89
spec 29305 28828 3125
spec 527 6 19266
mp 223 29332 3125
mp 2091 29333 15753
mp 29312 3125 29334
= 1 168
imp 29336 89
= 70 112
imp 29338 89
all 29339
imp 29340 89
= 70 148
imp 29342 89
all 29343
imp 29344 89
imp 29341 29345
spec 540 1 3125
spec 539 5 29347
spec 29346 168 29348
imp 614 662
imp 223 29350
spec 29351 1 3125
mp 223 29352 3125
spec 216 17 26938
spec 209 168 26936
mp 2095 29355 3125
mp 29337 29356 3125
mp 235 29354 29357
mp 552 29353 29358
mp 556 29349 29359
mp 29317 3125 29360
intro 29361
= 64 29308
spec 29315 5 3125
= 3123 29313
subst 1748 1 168 3125 3128
* 1 231
= 236 29367
spec 66 168 3125
spec 29368 5 29369
subst 29365 168 1 29366 29370
mp 29363 29364 29371
intro 29372
mp 29317 3125 29373
intro 29374
mp 29337 29362 29375
intro 29376
dne 29377
intro 29378
intro 29379
gen 29380
mp 29320 3125 29381
= 8 29308
imp 29383 89
all 29384
imp 29385 89
spec 13111 1 13112
spec 13621 28828 29387
mp 121 29388 3125
spec 547 1 3125
spec 546 6 29390
mp 2091 29391 15753
mp 29386 29389 29392
mp 29324 29382 29393
intro 29394
mp 29327 29335 29395
intro 29396
mp 29330 29331 29397
intro 29398
intro 29399
mp 121 3125 3125
intro 29401
intro 29402
mp 561 3125 29403
intro 29404
dne 29405
mp 121 29400 29406
intro 29407
mp 559 3125 3125
intro 29409
intro 29410
mp 561 3125 29411
intro 29412
dne 29413
mp 559 29408 29414
intro 29415
mp 562 3125 3125
intro 29417
intro 29418
mp 564 3125 29419
intro 29420
dne 29421
mp 562 29416 29422
intro 29423
mp 564 3125 23529
intro 29425
dne 29426
mp 223 29424 29427
intro 29428
mp 565 29429 3125
mp 29307 3125 29430
intro 29431
gen 29432
mp 567 3125 29433
intro 29434
dne 29435
intro 29436
gen 29437
mp 29252 29296 29438
gen 29439
mp 570 29239 29440
intro 29441
+ 10485 1
= 29443 69
imp 29444 89
all 29445
imp 29446 89
= 25 10485
imp 29448 89
all 29449
imp 29450 89
= 113 10429
imp 29452 89
all 29453
imp 29454 89
= 10430 5
imp 29456 89
all 29457
imp 29458 89
imp 29459 121
imp 29455 29460
spec 13622 8941 13623
spec 29461 59 29462
= 5 8941
imp 402 121
spec 110 5 3125
spec 29465 8941 29466
= 1 10485
refl 8941
law 29469
subst 29468 8941 5 20203 29470
mp 29464 29467 29471
mp 29451 29463 29472
= 10430 148
imp 29474 89
all 29475
imp 29476 89
imp 223 29477
imp 13867 29478
all 13873
= 2244 112
imp 29481 89
all 29482
imp 29483 89
= 7855 148
imp 29485 89
all 29486
imp 29487 89
imp 108 29488
imp 29484 29489
all 29490
all 29491
spec 157 5 3125
spec 29492 5 29493
spec 29480 51 29494
spec 29479 1 29495
mp 9445 29496 9560
mp 223 29497 3125
mp 29447 29473 29498
intro 29499
gen 29500
gen 29501
mp 548 29442 29502
intro 29503
= 8900 279
imp 29505 89
all 29506
imp 29507 89
* 112 64
= 29509 69
spec 29506 64 3125
* 127 2139
= 29512 1
* 313 5
* 395 17
= 29515 3123
refl 29514
law 29517
subst 29516 313 17 3125 29518
= 1 29515
spec 19879 5 20399
subst 29520 29514 29509 29521 29518
subst 29513 29514 69 29519 29522
mp 29510 29511 29523
intro 29524
mp 29508 3125 29525
intro 29526
gen 29527
mp 532 3125 29528
intro 29529
dne 29530
intro 29531
gen 29532
gen 29533
gen 29534
mp 541 29504 29535
intro 29536
+ 27216 1
= 29538 69
imp 29539 89
all 29540
imp 29541 89
= 219 27216
imp 29543 89
all 29544
imp 29545 89
= 29538 5
imp 29547 89
all 29548
imp 29549 89
imp 29550 223
imp 29546 29551
spec 9548 27216 9549
spec 29552 59 29553
= 51 27216
= 51 1
imp 29556 223
spec 110 51 3125
spec 29557 27216 29558
= 1 27216
refl 27216
law 29561
subst 29560 27216 51 27231 29562
mp 29555 29559 29563
mp 29546 29554 29564
= 29538 148
imp 29566 89
all 29567
imp 29568 89
imp 223 29569
imp 274 29570
= 11578 395
imp 29572 89
all 29573
imp 29574 89
imp 108 29575
imp 610 29576
all 29577
spec 24795 5 24796
spec 29578 51 29579
spec 29571 1 29580
mp 301 29581 3125
mp 223 29582 3125
mp 29542 29565 29583
intro 29584
intro 29585
gen 29586
gen 29587
mp 529 29537 29588
intro 29589
= 51 459
imp 29591 89
all 29592
imp 29593 89
imp 29594 89
imp 457 29595
imp 29596 89
= 51 478
imp 29598 89
all 29599
imp 29600 89
imp 29601 89
imp 476 29602
imp 29603 89
s 1969
+ 29605 1
= 29606 491
imp 29607 89
all 29608
imp 29609 89
+ 496 1969
= 51 29611
imp 29612 89
all 29613
imp 29614 89
imp 29615 89
imp 29610 29616
imp 29617 89
imp 29604 29618
imp 470 29619
all 29620
all 29621
imp 29597 89
imp 29622 29623
imp 29624 89
imp 29625 89
imp 29597 29626
imp 29627 89
imp 29628 89
all 29629
imp 29630 89
spec 518 51 3125
s 27216
= 451 29633
imp 29634 89
all 29635
imp 29636 89
* 1 29633
+ 29638 51
= 51 29639
imp 29640 89
all 29641
imp 29642 89
imp 29643 89
imp 29637 29644
imp 29645 89
* 168 51
s 29647
= 7 29648
imp 29649 89
all 29650
imp 29651 89
* 1 29648
+ 29653 5
= 51 29654
imp 29655 89
all 29656
imp 29657 89
imp 29658 89
imp 29652 29659
imp 29660 89
s 1921
+ 29662 1
* 489 51
s 29664
= 29663 29665
imp 29666 89
all 29667
imp 29668 89
* 1 29665
+ 29670 1921
= 51 29671
imp 29672 89
all 29673
imp 29674 89
imp 29675 89
imp 29669 29676
imp 29677 89
imp 29661 29678
imp 470 29679
all 29680
all 29681
imp 29646 89
imp 29682 29683
imp 29684 89
imp 29685 89
imp 29646 29686
imp 29687 89
spec 29629 51 3125
+ 450 0
= 29690 29633
spec 29635 0 3125
= 29690 1
= 1 29633
= 29633 1
= 29633 193
refl 29633
law 29697
subst 29696 27216 51 27231 29698
subst 29695 450 8936 8980 29699
subst 29694 29633 8936 29700 29698
+ 8936 0
add0 8936
law 29703
= 29690 8993
refl 29690
law 29706
subst 29705 450 8936 8980 29707
subst 29693 29702 8936 29704 29708
subst 29693 8936 29633 29701 29709
mp 29691 29692 29710
intro 29711
mp 29637 3125 29712
* 0 29633
+ 29714 51
= 51 29715
spec 29641 0 3125
= 1 29715
= 29715 1
= 29715 15345
= 29714 1
* 0 8936
spec 49 8936 3125
= 29714 48
refl 29714
law 29725
subst 29724 29633 8936 29700 29726
subst 29721 29722 0 29723 29727
refl 29715
law 29729
subst 29720 29714 0 29728 29730
subst 29719 15343 51 15344 29731
subst 29718 29715 51 29732 29730
mp 29716 29717 29733
intro 29734
mp 29643 29713 29735
intro 29736
mp 29646 3125 29737
mp 29682 3125 23619
mp 29646 29739 29737
intro 29740
mp 29685 29738 29741
intro 29742
mp 29688 29689 29743
intro 29744
mp 29631 29632 29745
intro 29746
gen 29747
mp 521 29590 29748
intro 29749
imp 325 89
all 29751
imp 269 3441
= 337 359
imp 29754 89
all 29755
imp 29756 89
imp 29757 89
imp 336 29758
imp 29759 89
imp 301 29760
imp 29761 89
imp 29753 29762
imp 29763 89
imp 29764 89
all 29765
imp 29766 89
spec 352 17 3125
spec 29767 5 29768
spec 282 1 3125
imp 1328 3441
= 12451 359
imp 29772 89
all 29773
imp 29774 89
imp 29775 89
imp 278 29776
imp 29777 89
imp 610 29778
imp 29779 89
imp 29771 29780
imp 29781 89
imp 29782 281
imp 1518 29783
imp 1446 2699
= 19372 750
imp 29786 89
all 29787
imp 29788 89
imp 29789 89
imp 394 29790
imp 29791 89
imp 2230 29792
imp 29793 89
imp 29785 29794
imp 29795 89
imp 29796 397
imp 7866 29797
all 29798
imp 8208 10508
imp 7934 29800
all 29801
all 29802
spec 425 112 3125
spec 29803 17 29804
spec 29799 5 29805
spec 29784 1 29806
mp 291 29807 3125
mp 325 29808 3125
mp 255 29770 29809
intro 29810
mp 13830 3125 29811
intro 29812
gen 29813
mp 29752 29769 29814
intro 29815
dne 29816
intro 29817
gen 29818
gen 29819
gen 29820
mp 449 29750 29821
intro 29822
+ 27711 1
= 29824 148
imp 29825 89
all 29826
imp 29827 89
= 432 27711
imp 29829 89
all 29830
imp 29831 89
= 1291 23233
imp 29833 89
all 29834
imp 29835 89
+ 23233 1
= 29837 5
imp 29838 89
all 29839
imp 29840 89
= 1291 5
imp 29842 89
all 29843
imp 29844 89
imp 29841 29845
imp 29836 29846
= 20300 17
imp 29848 89
all 29849
imp 29850 89
= 20300 5
imp 29852 89
all 29853
imp 29854 89
imp 108 29855
imp 29851 29856
all 29857
spec 125 27050 3125
spec 29858 6933 29859
spec 29847 70 29860
+ 146 51
+ 29862 1
= 29863 27711
imp 29864 89
all 29865
imp 29866 89
= 432 29862
imp 29868 89
all 29869
imp 29870 89
+ 1289 51
= 1291 29872
imp 29873 89
all 29874
imp 29875 89
+ 29872 1
= 29877 5
imp 29878 89
all 29879
imp 29880 89
imp 29881 29845
imp 29876 29882
+ 148 51
spec 29858 29884 29859
spec 29883 6933 29885
= 27050 29884
= 431 1
imp 29888 29845
spec 110 27050 3125
spec 29889 29884 29890
= 1 29862
= 29862 1
spec 27900 51 27901
= 29862 15345
refl 29884
law 29896
subst 29895 148 1921 26496 29897
subst 29893 27263 27070 29894 29898
subst 29892 29884 27070 29899 29897
+ 19851 51
= 1 29901
= 29901 1
+ 19851 0
s 29904
= 29905 193
add0 1921
law 29907
refl 27269
law 29909
subst 29906 27268 1921 29908 29910
addS 1921 0
law 29912
subst 29903 27269 29662 29911 29913
refl 27263
law 29915
subst 29902 27263 29662 29914 29916
= 431 193
refl 27050
law 29919
subst 29918 148 1921 26496 29920
subst 29888 29662 27263 29917 29921
subst 29888 27263 27070 29894 29922
subst 29888 27070 29884 29900 29923
mp 29887 29891 29924
mp 29871 29886 29925
+ 146 17
+ 29927 1
= 29928 27711
imp 29929 89
all 29930
imp 29931 89
= 29863 29927
imp 29933 89
all 29934
imp 29935 89
+ 1289 112
= 29877 29937
imp 29938 89
all 29939
imp 29940 89
+ 29937 1
= 29942 5
imp 29943 89
all 29944
imp 29945 89
imp 29946 29881
imp 29941 29947
+ 19012 51
+ 29949 1
= 29950 17
imp 29951 89
all 29952
imp 29953 89
= 29950 5
imp 29955 89
all 29956
imp 29957 89
imp 108 29958
imp 29954 29959
all 29960
+ 148 5
spec 125 29884 3125
spec 29961 29962 29963
spec 29948 6933 29964
= 147 146
imp 29966 89
all 29967
imp 29968 89
= 13849 1289
imp 29970 89
all 29971
imp 29972 89
= 29877 19808
imp 29974 89
all 29975
imp 29976 89
imp 223 29977
imp 29973 29978
+ 19012 1
= 29980 19012
imp 29981 89
all 29982
imp 29983 89
+ 19012 17
+ 29985 1
+ 19012 5
= 29986 29987
imp 29988 89
all 29989
imp 29990 89
imp 108 29991
imp 29984 29992
all 29993
= 2950 112
imp 29995 89
all 29996
imp 29997 89
+ 2949 17
+ 29999 1
= 30000 135
imp 30001 89
all 30002
imp 30003 89
imp 108 30004
imp 29998 30005
all 30006
all 30007
spec 144 148 3125
spec 30008 148 30009
spec 29994 51 30010
spec 29979 5 30011
spec 92 148 3125
mp 29969 30012 30013
mp 301 30014 3125
mp 29936 29965 30015
= 29962 6933
= 29927 1
imp 30018 29946
spec 110 29962 3125
spec 30019 6933 30020
= 1 27711
subst 30022 6933 28029 28178 28176
+ 1921 5
spec 27900 5 27901
= 29927 42
refl 29962
law 30027
subst 30026 148 1921 26496 30028
subst 30018 30024 28029 30025 30029
subst 30018 28029 6933 30023 30030
mp 30017 30021 30031
mp 29932 30016 30032
mp 29867 29926 30033
mp 29832 29861 30034
= 29837 395
imp 30036 89
all 30037
imp 30038 89
imp 121 30039
imp 9160 30040
* 1001 17
+ 30042 1
= 30043 6155
imp 30044 89
all 30045
imp 30046 89
imp 108 30047
imp 2770 30048
all 30049
* 2601 17
+ 30051 1
= 30052 148
imp 30053 89
all 30054
imp 30055 89
imp 108 30056
imp 9169 30057
all 30058
all 30059
spec 157 231 3125
spec 30060 17 30061
spec 30050 5 30062
spec 30041 1 30063
mp 430 30064 3125
mp 108 30065 3125
mp 29828 30035 30066
intro 30067
intro 30068
intro 30069
gen 30070
gen 30071
gen 30072
gen 30073
mp 443 29823 30074
intro 30075
imp 29782 284
imp 1518 30077
imp 610 30078
imp 29796 400
imp 7866 30080
imp 2230 30081
all 30082
imp 8208 10511
imp 7934 30084
imp 274 30085
all 30086
all 30087
spec 419 112 3125
spec 30088 17 30089
spec 30083 5 30090
spec 30079 1 30091
mp 274 30092 10127
mp 291 30093 3125
mp 325 30094 3125
mp 257 30095 14195
intro 30096
dne 30097
mp 255 3125 30098
intro 30099
spec 3 1 3125
= 279 1
spec 49 5 3125
= 279 3123
refl 69
law 30105
subst 30104 17 0 3125 30106
subst 30102 3015 0 30103 30107
subst 14066 69 0 30108 14068
subst 14048 2 1 30101 30109
subst 14048 1 112 21904 30110
mp 255 3125 30111
intro 30112
mp 10088 30100 30113
intro 30114
dne 30115
intro 30116
intro 30117
gen 30118
gen 30119
gen 30120
gen 30121
mp 426 30076 30122
intro 30123
mp 274 21591 3125
= 687 127
imp 30126 89
imp 12438 30127
imp 30128 89
imp 4009 89
imp 1766 30130
imp 10454 21806
imp 21608 30132
spec 21632 1 21675
spec 30133 17 30134
mp 21599 30135 3125
mp 21767 30136 3125
mp 4009 3125 3125
intro 30138
intro 30139
mp 30131 30137 30140
intro 30141
dne 30142
subst 8252 5 17 30143 3125
intro 30144
mp 21767 30145 21823
mp 390 3125 30146
intro 30147
gen 30148
mp 21761 3125 30149
intro 30150
dne 30151
intro 30152
mp 21762 30153 21837
intro 30154
mp 12438 30155 21845
intro 30156
mp 610 21857 3125
mp 21765 30157 30158
intro 30159
mp 281 30160 21704
intro 30161
mp 278 30162 21712
intro 30163
mp 284 30164 3125
mp 30129 3125 30165
intro 30166
gen 30167
mp 286 30125 30168
intro 30169
dne 30170
intro 30171
intro 30172
intro 30173
gen 30174
gen 30175
gen 30176
gen 30177
mp 420 30124 30178
intro 30179
= 359 193
imp 30181 89
all 30182
spec 224 127 3125
imp 2325 223
imp 24770 30185
spec 9548 168 9549
spec 30186 127 30187
imp 97 229
spec 175 0 3125
spec 30189 17 30190
mp 10120 30191 10122
mp 15713 30188 30192
intro 21821
intro 30194
mp 389 3125 30195
intro 30196
dne 30197
mp 384 30193 30198
mp 2230 30184 30199
= 127 17
imp 401 89
imp 30201 30202
imp 30203 89
* 193 127
+ 30205 112
= 30206 750
imp 30207 89
imp 7007 30208
imp 30209 89
* 193 17
+ 30211 5
= 30212 750
imp 30213 89
imp 173 30214
imp 30215 89
imp 8070 6761
imp 13102 30217
spec 214 127 3125
spec 30218 17 30219
= 380 168
imp 30221 89
all 30222
imp 30223 89
+ 26714 17
= 30225 757
+ 58 127
= 30227 757
imp 30228 614
imp 30226 30229
imp 30224 30230
= 358 231
imp 30232 89
all 30233
imp 30234 89
+ 27865 112
= 30236 902
+ 28367 359
= 30238 902
imp 30239 204
imp 30237 30240
imp 30235 30241
all 30242
= 1589 357
imp 30244 89
all 30245
imp 30246 89
+ 6933 127
= 30248 935
= 800 935
imp 30250 204
imp 30249 30251
imp 30247 30252
all 30253
all 30254
= 366 1469
= 369 1469
imp 30257 204
imp 30256 30258
imp 364 30259
all 30260
all 30261
all 30262
all 30263
spec 378 750 3125
spec 30264 1 30265
spec 24474 5 30266
spec 30255 112 30267
spec 30243 17 30268
spec 30231 127 30269
mp 173 30270 3125
mp 30213 30271 3125
mp 30207 30272 3125
mp 29484 30220 30273
= 1589 168
imp 30275 89
all 30276
imp 30277 89
+ 24616 127
= 30279 757
+ 58 17
= 30281 757
imp 30282 8070
imp 30280 30283
imp 30278 30284
= 1477 231
imp 30286 89
all 30287
imp 30288 89
+ 27865 359
= 30290 902
+ 28367 112
= 30292 902
imp 30293 204
imp 30291 30294
imp 30289 30295
all 30296
= 7815 357
imp 30298 89
all 30299
imp 30300 89
+ 6933 750
= 30302 935
imp 30303 30251
imp 30301 30304
all 30305
all 30306
spec 24474 112 30266
spec 30307 5 30308
spec 30297 127 30309
spec 30285 17 30310
mp 7007 30311 3125
mp 30207 30312 3125
mp 30213 30313 3125
mp 13053 30274 30314
mp 30201 3125 30315
+ 30205 5
= 30206 30317
= 10968 42
imp 30319 30201
spec 24399 5 24400
spec 30320 30205 30321
= 30279 1
= 30225 30281
subst 2699 127 17 30315 13169
refl 30212
law 30326
subst 30324 17 127 30325 30327
= 1 30225
subst 30329 30212 750 3125 30327
subst 16821 30212 30317 30328 30330
subst 30323 750 30317 30331 3125
mp 30318 30322 30332
mp 401 30316 30333
intro 30334
intro 30335
mp 30213 3125 3125
intro 30337
intro 30338
mp 30215 3125 30339
intro 30340
dne 30341
mp 30213 30336 30342
intro 30343
mp 173 3125 3125
intro 30345
intro 30346
mp 30215 3125 30347
intro 30348
dne 30349
mp 173 30344 30350
intro 30351
+ 1209 17
= 30353 757
imp 30354 89
imp 9351 30355
imp 30356 89
subst 30357 359 193 3125 3125
mp 30216 30352 30358
intro 30359
mp 30207 3125 3125
intro 30361
intro 30362
mp 30209 3125 30363
intro 30364
dne 30365
mp 30207 30360 30366
intro 30367
mp 7007 3125 3125
intro 30369
intro 30370
mp 30209 3125 30371
intro 30372
dne 30373
mp 7007 30368 30374
intro 30375
+ 8909 127
= 30377 757
imp 30378 89
imp 9217 30379
imp 30380 89
subst 30381 359 193 3125 3125
mp 30210 30376 30382
mp 30204 3125 30383
intro 30384
gen 30385
mp 30183 30200 30386
intro 30387
dne 30388
intro 30389
intro 30390
gen 30391
gen 30392
gen 30393
gen 30394
gen 30395
gen 30396
mp 413 30180 30397
intro 30398
s 24403
+ 30400 1
= 30401 24403
imp 30402 89
all 30403
imp 30404 89
spec 181 366 3125
+ 24418 1
= 30407 24403
imp 30408 89
all 30409
imp 30410 89
= 30401 24418
imp 30412 89
all 30413
imp 30414 89
+ 21359 359
s 30416
+ 30417 1
+ 30042 127
= 30418 30419
imp 30420 89
all 30421
imp 30422 89
+ 30419 1
= 30424 5
imp 30425 89
all 30426
imp 30427 89
= 30418 5
imp 30429 89
all 30430
imp 30431 89
imp 30428 30432
imp 30423 30433
* 2601 127
+ 30435 750
s 30436
+ 30437 1
= 30438 17
imp 30439 89
all 30440
imp 30441 89
= 30438 5
imp 30443 89
all 30444
imp 30445 89
imp 108 30446
imp 30442 30447
all 30448
s 366
spec 125 30450 3125
spec 30449 369 30451
spec 30434 366 30452
+ 21014 360
+ 30454 1
= 30455 24418
imp 30456 89
all 30457
imp 30458 89
= 30401 30454
imp 30460 89
all 30461
imp 30462 89
+ 21359 1001
= 30418 30464
imp 30465 89
all 30466
imp 30467 89
+ 30464 1
= 30469 5
imp 30470 89
all 30471
imp 30472 89
imp 30473 30432
imp 30468 30474
+ 365 357
spec 30449 30476 30451
spec 30475 369 30477
+ 21014 357
+ 30479 1
= 30480 30454
imp 30481 89
all 30482
imp 30483 89
= 30401 30479
imp 30485 89
all 30486
imp 30487 89
+ 21359 360
= 30418 30489
imp 30490 89
all 30491
imp 30492 89
+ 30489 1
= 30494 5
imp 30495 89
all 30496
imp 30497 89
imp 30498 30432
imp 30493 30499
+ 365 231
spec 30449 30501 30451
spec 30500 30476 30502
= 30450 30501
= 30400 1
imp 30505 30432
spec 110 30450 3125
spec 30506 30501 30507
= 1 30479
addS 365 112
law 30510
refl 30501
law 30512
subst 30509 30501 30450 30511 30513
mp 30504 30508 30514
mp 30488 30503 30515
+ 21014 1
= 30517 21014
imp 30518 89
all 30519
imp 30520 89
+ 21359 1
= 30522 21359
imp 30523 89
all 30524
imp 30525 89
+ 21359 5
= 30494 30527
imp 30528 89
all 30529
imp 30530 89
imp 9217 30531
imp 30526 30532
+ 30435 1
= 30534 30435
imp 30535 89
all 30536
imp 30537 89
+ 30435 17
+ 30539 1
+ 30435 5
= 30540 30541
imp 30542 89
all 30543
imp 30544 89
imp 108 30545
imp 30538 30546
all 30547
+ 22725 1
= 30549 112
imp 30550 89
all 30551
imp 30552 89
+ 22725 17
+ 30554 1
= 30555 135
imp 30556 89
all 30557
imp 30558 89
imp 108 30559
imp 30553 30560
all 30561
all 30562
spec 144 365 3125
spec 30563 365 30564
spec 30548 231 30565
spec 30533 357 30566
spec 92 365 3125
mp 30521 30567 30568
mp 364 30569 3125
mp 30484 30516 30570
mp 30463 30478 30571
+ 1182 1
= 30573 24418
imp 30574 89
all 30575
imp 30576 89
= 30455 1182
imp 30578 89
all 30579
imp 30580 89
= 30469 30042
imp 30582 89
all 30583
imp 30584 89
= 30043 5
imp 30586 89
all 30587
imp 30588 89
imp 30589 30473
imp 30585 30590
+ 30435 2601
+ 30592 1
= 30593 17
imp 30594 89
all 30595
imp 30596 89
= 30593 5
imp 30598 89
all 30599
imp 30600 89
imp 108 30601
imp 30597 30602
all 30603
spec 125 30476 3125
spec 30604 368 30605
spec 30591 369 30606
* 360 168
+ 30608 1
= 30609 1182
imp 30610 89
all 30611
imp 30612 89
= 30455 30608
imp 30614 89
all 30615
imp 30616 89
* 1001 231
= 30469 30618
imp 30619 89
all 30620
imp 30621 89
+ 30618 1
= 30623 5
imp 30624 89
all 30625
imp 30626 89
imp 30627 30473
imp 30622 30628
* 357 6
spec 30604 30630 30605
spec 30629 368 30631
= 30476 30630
= 30454 1
imp 30634 30473
spec 110 30476 3125
spec 30635 30630 30636
= 1 30608
mulS 357 5
law 30639
refl 30630
law 30641
subst 30638 30630 30476 30640 30642
mp 30633 30637 30643
mp 30617 30632 30644
= 30623 1590
imp 30646 89
all 30647
imp 30648 89
imp 9351 30649
imp 21358 30650
= 7815 2601
imp 30652 89
all 30653
imp 30654 89
= 30052 2602
imp 30656 89
all 30657
imp 30658 89
imp 108 30659
imp 30655 30660
all 30661
* 1414 17
+ 30663 1
= 30664 148
imp 30665 89
all 30666
imp 30667 89
imp 108 30668
imp 9177 30669
all 30670
all 30671
spec 157 357 3125
spec 30672 357 30673
spec 30662 6 30674
spec 30651 1 30675
mp 12797 30676 21392
mp 186 30677 3125
mp 30613 30645 30678
mp 30581 30607 30679
= 369 369
spec 30575 17 3125
mp 30681 30682 24532
intro 30683
mp 30577 30680 30684
mp 30459 30572 30685
mp 30415 30453 30686
= 369 366
= 24418 1
imp 30689 30428
spec 110 369 3125
spec 30690 366 30691
= 1 24403
refl 366
law 30694
subst 30693 366 359 3125 30695
subst 30689 359 366 30696 3125
mp 30688 30692 30697
mp 30411 30687 30698
mp 30405 30406 30699
intro 30700
mp 186 30701 13991
intro 30702
dne 30703
intro 30704
intro 30705
intro 30706
gen 30707
gen 30708
gen 30709
gen 30710
gen 30711
gen 30712
mp 379 30399 30713
intro 30714
imp 1748 89
spec 209 5 26936
imp 560 552
spec 206 5 3125
spec 30718 1 30719
mp 200 30720 3125
mp 204 30717 30721
spec 29465 1 29466
subst 1748 1 5 3125 3128
mp 104 30723 30724
mp 108 3125 30725
intro 30726
mp 30716 30722 30727
intro 30728
gen 30729
gen 30730
mp 356 30715 30731
intro 30732
imp 10761 89
all 30734
imp 30735 89
imp 223 30736
spec 266 5 3125
spec 30737 1 30738
mp 223 30739 6099
imp 29752 89
imp 29782 89
all 30742
imp 30743 89
spec 30742 1 3125
imp 284 29782
imp 400 29796
all 30747
imp 10511 8208
all 30749
all 30750
spec 329 112 3125
spec 30751 17 30752
spec 30748 5 30753
spec 30746 1 30754
mp 258 30755 3125
mp 325 30745 30756
intro 30757
mp 30744 3125 30758
intro 30759
gen 30760
mp 260 3125 30761
intro 30762
dne 30763
mp 30741 3125 30764
intro 30765
gen 30766
mp 263 30740 30767
intro 30768
dne 30769
mp 351 3125 30770
intro 30771
= 5 5
imp 191 30773
+ 59 17
= 30775 17
imp 30776 89
all 30777
imp 30778 89
imp 30779 89
imp 186 30780
imp 30781 89
imp 223 30782
imp 30783 89
imp 30774 30784
imp 30785 89
spec 349 5 3125
intro 10205
mp 30774 3125 30788
mp 223 14776 3125
mp 2531 30790 6105
intro 30791
dne 30792
intro 30793
mp 30783 30789 30794
intro 30795
mp 30786 30787 30796
intro 30797
mp 351 3125 30798
intro 30799
mp 192 30772 30800
intro 30801
dne 30802
gen 30803
gen 30804
mp 353 30733 30805
intro 30806
spec 10252 17 10253
imp 186 223
imp 2091 30809
spec 9548 193 9549
spec 30810 17 30811
spec 30189 1 30190
mp 97 30813 6092
mp 229 30812 30814
mp 253 30815 14206
mp 274 30808 30816
mp 10115 30817 10179
intro 30818
dne 30819
intro 30820
mp 312 3125 30821
mp 253 3125 14206
spec 316 5 3125
mp 255 30824 14198
intro 30825
mp 318 30823 30826
intro 30827
intro 30828
mp 322 30822 30829
intro 30830
intro 30831
gen 30832
gen 30833
gen 30834
gen 30835
mp 330 30807 30836
intro 30837
imp 1081 89
all 30839
imp 30840 89
imp 10448 89
all 30842
imp 30843 89
spec 30842 5 3125
imp 284 1518
spec 10507 5 10516
spec 30846 1 30847
mp 258 30848 3125
mp 291 30845 30849
intro 30850
mp 30844 3125 30851
intro 30852
gen 30853
mp 260 3125 30854
intro 30855
dne 30856
mp 30841 3125 30857
intro 30858
gen 30859
mp 263 30740 30860
intro 30861
dne 30862
mp 308 3125 30863
intro 30864
+ 12366 1
= 30866 17
imp 30867 89
imp 336 30868
imp 30869 89
imp 30870 89
all 30871
imp 30872 89
imp 223 30873
imp 30874 89
imp 1902 30875
imp 30876 89
spec 306 0 3125
mp 30874 15527 30794
intro 30879
mp 30877 30878 30880
intro 30881
mp 308 3125 30882
intro 30883
mp 192 30865 30884
intro 30885
dne 30886
gen 30887
gen 30888
mp 310 30838 30889
intro 30890
mp 270 3125 30821
spec 285 1 3125
mp 258 30893 3125
intro 30894
intro 30895
mp 288 30892 30896
intro 30897
intro 30898
gen 30899
gen 30900
gen 30901
gen 30902
mp 296 30891 30903
intro 30904
imp 1077 89
all 30906
imp 30907 89
imp 12498 89
all 30909
imp 30910 89
+ 28367 5
= 30912 127
imp 30913 89
all 30914
imp 30915 89
imp 30916 89
imp 10707 30917
imp 30918 89
imp 30919 89
all 30920
spec 248 1 3125
spec 247 17 30922
+ 6933 1
= 30924 359
imp 30925 89
imp 26737 30926
imp 30927 89
imp 30928 89
all 30929
imp 30930 89
imp 30931 89
all 30932
imp 30933 89
+ 365 1
= 30935 750
imp 30936 89
imp 26819 30937
imp 30938 89
imp 30939 89
all 30940
imp 30941 89
imp 30942 89
all 30943
imp 30944 89
spec 30943 1 3125
imp 799 30914
imp 30947 89
spec 30929 5 3125
mp 30913 24576 3125
intro 30950
mp 30948 30949 30951
intro 30952
mp 30931 30946 30953
intro 30954
mp 30945 3125 30955
intro 30956
gen 30957
mp 30915 3125 30958
intro 30959
dne 30960
intro 30961
mp 30916 3125 3125
intro 30963
intro 30964
mp 30918 3125 30965
intro 30966
dne 30967
mp 30916 30962 30968
intro 30969
mp 10707 3125 3125
intro 30971
intro 30972
mp 30918 3125 30973
intro 30974
dne 30975
mp 10707 30970 30976
intro 30977
mp 30919 30978 3125
mp 30934 3125 30979
intro 30980
gen 30981
mp 30921 30923 30982
intro 30983
dne 30984
subst 30911 193 5 15428 30985
mp 30908 3125 30986
intro 30987
gen 30988
mp 196 28366 30989
intro 30990
dne 30991
intro 30992
gen 30993
gen 30994
mp 267 30905 30995
intro 30996
= 237 168
imp 30998 89
all 30999
imp 31000 89
imp 31001 89
imp 235 31002
imp 31003 89
imp 31004 89
all 31005
imp 31006 89
imp 247 31007
all 31008
= 30912 0
imp 31010 89
all 31011
imp 31012 89
imp 31013 89
imp 10707 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
ind 247
+ 58 0
= 31021 0
imp 31022 89
all 31023
imp 31024 89
imp 31025 89
imp 229 31026
imp 31027 89
spec 31017 0 3125
* 193 0
+ 31030 0
= 31031 0
spec 31023 0 3125
* 6 0
+ 31034 0
= 31035 1
mul0 193
law 31037
add0 31030
law 31039
subst 31036 31030 0 31038 31040
mp 31032 31033 31041
intro 31042
mp 31025 29279 31043
intro 31044
mp 31028 31029 31045
intro 31046
mp 31019 31020 31047
+ 368 5
= 31049 231
imp 31050 89
all 31051
imp 31052 89
imp 31053 89
imp 26737 31054
imp 31055 89
imp 31056 89
all 31057
imp 31058 89
mp 241 3125 3125
intro 31060
intro 31061
mp 243 3125 31062
intro 31063
dne 31064
+ 24405 5
= 31066 357
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
imp 26819 31071
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
= 6 231
imp 31077 89
= 22278 357
imp 31079 89
all 31080
imp 31081 89
+ 368 168
= 31083 231
imp 31084 89
all 31085
imp 31086 89
imp 31087 89
imp 31082 31088
imp 31089 89
spec 31074 6 3125
imp 8614 89
= 2097 5
imp 31093 89
all 31094
imp 31095 89
imp 31092 31096
imp 9351 31097
spec 210 6 3125
spec 31098 231 31099
mp 23563 31100 3125
mp 31078 31101 3125
mp 31082 3125 31102
+ 236 6
= 31104 168
spec 31085 1 3125
+ 365 168
= 31107 1
s 237
s 24393
= 31110 193
refl 31109
law 31112
subst 31111 237 17 3125 31113
addS 236 5
law 31115
subst 31108 31109 168 31114 31116
mp 31105 31106 31117
intro 31118
mp 31087 31103 31119
intro 31120
mp 31090 31091 31121
intro 31122
mp 31076 3125 31123
intro 31124
+ 368 0
= 31126 231
imp 31127 89
all 31128
imp 31129 89
imp 31130 89
imp 24770 31131
imp 31132 89
spec 31074 0 3125
spec 229 112 3125
mp 24770 3125 31135
* 231 193
+ 31137 0
= 31138 168
spec 31128 193 3125
+ 30630 0
= 31141 1
+ 236 231
= 30476 1
+ 64 1
+ 64 168
= 31145 31146
= 1 357
refl 6
law 31149
subst 29336 6 231 3125 31150
subst 31148 231 6 31151 14076
+ 58 6
refl 31153
law 31154
subst 31147 6 231 31152 31155
subst 31144 31104 168 31117 31156
mulS 231 1
law 31158
add0 31137
law 31160
subst 31142 31137 31143 31159 31161
subst 31142 31143 168 31157 31162
mp 31139 31140 31163
intro 31164
mp 31130 31136 31165
intro 31166
mp 31133 31134 31167
intro 31168
mp 31076 3125 31169
intro 31170
mp 31078 31125 31171
intro 31172
dne 31173
mp 31076 3125 31174
intro 31175
gen 31176
mp 240 31065 31177
intro 31178
dne 31179
intro 31180
mp 243 3125 24560
intro 31182
dne 31183
mp 235 31181 31184
mp 31059 3125 31185
intro 31186
gen 31187
mp 246 3125 31188
intro 31189
dne 31190
intro 31191
gen 31192
mp 31009 31048 31193
gen 31194
mp 249 30997 31195
intro 31196
gen 30814
mp 230 31197 31198
intro 31199
mp 192 15370 30792
intro 31201
gen 31202
mp 225 31200 31203
intro 31204
+ 8619 1
= 31206 8615
imp 31207 89
all 31208
imp 31209 89
= 20516 18
imp 31211 89
all 31212
imp 31213 89
imp 31214 13619
all 31215
spec 166 5 3125
spec 31216 1 31217
spec 164 51 31218
= 169 8615
imp 31220 89
all 31221
imp 31222 89
= 31206 168
imp 31224 89
all 31225
imp 31226 89
+ 10967 1
= 31228 231
imp 31229 89
all 31230
imp 31231 89
= 31228 5
imp 31233 89
all 31234
imp 31235 89
imp 9351 31236
imp 31232 31237
+ 10972 1
= 31239 17
imp 31240 89
all 31241
imp 31242 89
= 31239 5
imp 31244 89
all 31245
imp 31246 89
imp 108 31247
imp 31243 31248
all 31249
spec 125 8615 3125
spec 31250 6 31251
spec 31238 15345 31252
= 8615 6
imp 8621 31236
spec 110 8615 3125
spec 31255 6 31256
subst 29336 6 8560 8638 31150
subst 8621 8560 6 31258 8618
mp 31254 31257 31259
mp 31227 31253 31260
= 7 8615
imp 31262 89
all 31263
imp 31264 89
imp 186 9351
imp 30224 31266
spec 9360 193 9361
spec 31267 15345 31268
mp 173 31269 3125
= 193 15345
spec 16366 15345 16367
subst 16373 15345 219 16372 16386
subst 16365 219 15345 31273 16395
mp 31271 31272 31274
mp 31265 31270 31275
mp 31223 31261 31276
mp 31210 31219 31277
intro 31278
gen 31279
gen 31280
mp 218 31205 31281
intro 31282
spec 9360 1 9361
spec 10729 5 31284
spec 22555 1 22556
mp 108 31286 3125
mp 187 31287 3125
mp 186 31285 31288
mp 204 31289 3125
mp 23600 23601 31290
intro 31291
dne 31292
intro 31293
intro 31294
gen 31295
gen 31296
mp 215 31283 31297
intro 31298
spec 428 1 3125
+ 357 5
= 31301 1
= 1 133
refl 135
law 31304
subst 31303 135 17 3125 31305
subst 311 17 135 31306 3753
= 31301 128
+ 51 14161
+ 112 193
+ 127 6
= 1 31311
= 31311 1
+ 127 8560
= 31314 1
+ 51 14124
= 31316 219
spec 10969 1 10970
refl 20496
law 31319
subst 31317 113 14161 31318 31320
+ 127 219
+ 51 128
= 31322 31323
spec 25608 51 25609
spec 31324 1 31325
subst 31315 20496 31309 31321 31326
= 31311 128
refl 31310
law 31329
subst 31328 193 219 16395 31330
subst 31313 20495 31309 31327 31331
subst 31312 31310 31309 31332 31330
+ 10964 1
+ 20493 5
= 31335 1
+ 20493 1
= 31337 31323
spec 8564 112 8565
spec 31338 1 31339
subst 31336 20496 31309 31321 31340
= 31301 13
refl 380
law 31343
subst 31342 231 10964 10999 31344
subst 31302 31334 31309 31341 31345
subst 31302 31309 31310 31333 31346
subst 31308 193 5 15428 31347
subst 31302 135 17 31307 31348
mp 2318 31300 31349
intro 31350
mp 430 3125 31351
intro 31352
gen 31353
mp 196 15371 31354
intro 31355
dne 31356
mp 2321 3125 31357
intro 31358
= 112 113
subst 31360 0 1 6105 20238
subst 1766 25 5 3125 31361
mp 37 3125 31362
intro 31363
dne 31364
mp 2321 3125 31365
intro 31366
mp 192 31359 31367
intro 31368
dne 31369
mp 2321 3125 31370
intro 31371
gen 31372
mp 107 3125 31373
intro 31374
dne 31375
intro 31376
intro 31377
gen 31378
gen 31379
mp 211 31299 31380
intro 31381
= 8 168
imp 31383 89
all 31384
imp 31385 89
imp 1997 31386
all 31387
imp 206 31388
all 31389
imp 97 89
imp 31391 2138
all 31392
ind 206
mp 97 3125 6092
intro 31395
dne 31396
intro 31397
gen 31398
mp 31393 31394 31399
= 25 231
imp 31401 89
all 31402
imp 31403 89
spec 175 1 3125
spec 174 17 31405
imp 15455 614
spec 31407 1 3125
imp 848 7007
spec 175 17 3125
spec 31409 1 31410
mp 121 31411 3125
subst 2325 193 5 15428 31412
mp 2321 3125 31413
intro 31414
mp 560 31408 31415
mp 552 31406 31416
subst 15719 193 5 15428 31417
mp 31404 3125 31418
intro 31419
gen 31420
mp 196 15371 31421
intro 31422
dne 31423
mp 31386 3125 31424
intro 31425
spec 97 6 3125
subst 2095 0 1 6105 31427
mp 31386 3125 31428
intro 31429
mp 192 31426 31430
intro 31431
dne 31432
intro 31433
gen 31434
intro 31435
gen 31436
mp 31390 31400 31437
mp 207 31382 31438
intro 31439
= 193 0
imp 31441 89
= 6 193
imp 31443 89
all 31444
imp 31445 89
imp 31442 31446
imp 198 31447
all 31448
imp 1900 89
= 0 193
imp 31451 89
all 31452
imp 31453 89
imp 31450 31454
ind 198
mp 1900 3125 6095
intro 31457
dne 31458
intro 31459
mp 31455 31456 31460
= 193 193
spec 31444 1 3125
refl 193
law 31464
mp 31462 31463 31465
intro 31466
intro 31467
intro 31468
gen 31469
mp 31449 31461 31470
mp 199 31440 31471
intro 31472
mp 186 31285 3125
spec 110 1 3125
spec 109 5 31475
subst 331 5 1 3125 10205
mp 1748 31476 31477
mp 204 31474 31478
mp 23600 23601 31479
intro 31480
intro 31481
gen 31482
gen 31483
mp 190 31473 31484
intro 31485
nz 1
law 31487
+ 5 193
= 31489 8622
+ 1 6
= 31491 8993
imp 31492 2086
= 19539 13
= 168 5
imp 31494 31495
all 31496
spec 46 193 3125
spec 31497 0 31498
spec 31493 5 31499
+ 17 6
= 31501 1
= 1 8624
refl 8622
law 31504
subst 31503 8622 5 8628 31505
subst 27633 5 8622 31506 3125
+ 17 8560
= 31508 1
+ 17 219
= 31510 27642
spec 25452 51 25453
spec 31511 1 31512
subst 31509 8562 27630 27640 31513
= 31501 25
refl 31489
law 31516
subst 31515 193 219 16395 31517
subst 31502 26595 27630 31514 31518
subst 31502 27630 7 27652 31519
subst 31502 7 8622 31507 31520
mp 31490 31500 31521
mp 31441 31488 31522
mp 89 3125 31523
intro 31524
gen 31525
mp 179 3125 31526
intro 31527
dne 31528
intro 31529
gen 31530
mp 182 31486 31531
intro 31532
spec 30222 1 3125
= 14264 193
= 1 135
refl 25
law 31537
subst 31536 25 5 3125 31538
subst 331 5 25 31539 10205
= 14264 1
+ 51 42
s 25
= 1 14265
= 14265 1
+ 42 51
+ 5 112
+ 31547 51
= 31548 1
+ 1 8599
spec 26596 17 26598
+ 1 8619
+ 5 10967
= 31553 8
refl 31552
law 31555
subst 31554 8619 8599 20470 31556
+ 31547 1
= 31558 25450
spec 22 17 25178
spec 31559 51 31560
subst 31549 31552 31550 31557 31561
subst 31549 31550 31542 31551 31562
s 42
= 1 31548
+ 42 0
s 31566
+ 31547 0
s 31568
= 31569 193
add0 42
law 31571
refl 31567
law 31573
subst 31570 31566 42 31572 31574
addS 42 0
law 31576
subst 31549 31567 31564 31575 31577
refl 31546
law 31579
subst 31565 31546 31564 31578 31580
= 14265 193
spec 14162 1 14163
refl 31543
law 31584
subst 31582 25 42 31583 31585
subst 31545 31564 31546 31581 31586
subst 31545 31546 31542 31563 31587
subst 31544 31543 31542 31588 31585
+ 10964 5
= 31590 1
+ 51 135
= 31592 219
refl 27642
law 31594
subst 31593 25 42 31583 31595
= 31334 20496
spec 8564 17 8565
spec 31597 1 31598
subst 31591 27642 31542 31596 31599
= 14264 13
refl 169
law 31602
subst 31601 168 8599 20483 31603
subst 31541 27641 31542 31600 31604
subst 31541 31542 31543 31589 31605
subst 31535 25 5 31540 31606
mp 170 31534 31607
intro 31608
mp 30224 3125 31609
intro 31610
gen 31611
mp 107 3125 31612
intro 31613
dne 31614
intro 31615
gen 31616
gen 31617
mp 176 31533 31618
intro 31619
spec 130 1 3125
+ 113 5
= 31622 18
= 20516 113
= 14124 112
imp 31624 31625
= 23093 8
= 23092 5
imp 31627 31628
all 31629
spec 40 113 3125
spec 31630 17 31631
spec 31626 5 31632
+ 14124 17
= 31634 1
+ 1 31547
+ 133 5
= 1 31637
= 31637 1
+ 20440 5
= 31640 1
+ 5 14161
spec 32 112 25468
+ 17 14124
= 31644 25
refl 25450
law 31646
subst 31645 113 14161 31318 31647
+ 20440 1
+ 17 128
= 31649 31650
spec 25142 112 25143
spec 31651 1 31652
subst 31641 25450 31642 31648 31653
subst 31641 31642 31636 31643 31654
= 31637 13
spec 10969 5 10970
refl 159
law 31658
subst 31656 135 31547 31657 31659
subst 31639 31558 31636 31655 31660
subst 31638 159 31636 31661 31659
+ 14161 5
+ 5 127
+ 31664 17
= 31665 1
+ 1 135
+ 5 133
= 31668 8
refl 31667
law 31670
subst 31669 135 31547 31657 31671
+ 31664 1
= 31673 20499
spec 22 112 25178
spec 31674 5 31675
subst 31666 31667 31636 31672 31676
= 31634 42
refl 31622
law 31679
subst 31678 113 14161 31318 31680
subst 31635 31663 31636 31677 31681
subst 31635 31636 159 31662 31682
subst 31635 159 18 3125 31683
mp 31623 31633 31684
mp 114 31621 31685
intro 31686
mp 132 3125 31687
intro 31688
gen 31689
mp 162 3125 31690
intro 31691
dne 31692
intro 31693
gen 31694
gen 31695
gen 31696
mp 167 31620 31697
intro 31698
= 13849 146
imp 31700 89
all 31701
imp 31702 89
= 29980 1289
imp 31704 89
all 31705
imp 31706 89
+ 1921 8900
+ 1289 31708
= 31709 146
spec 31705 31708 3125
+ 19851 64
+ 19012 31712
= 31713 1209
= 1 25036
refl 717
law 31716
subst 31715 717 127 3125 31717
subst 2699 127 717 31718 13169
* 25036 5
+ 19851 31720
+ 19012 31721
* 25036 1
= 31722 31723
= 1 14124
refl 113
law 31726
subst 31725 113 17 3125 31727
subst 311 17 113 31728 3753
= 31722 1
+ 1921 1009
+ 8909 31731
+ 64 31732
* 717 113
* 25036 14124
= 1 31735
= 31735 1
+ 5 359
* 31738 14161
+ 17 750
* 31740 31664
= 31741 1
+ 64 1921
+ 8909 1009
+ 31743 31744
+ 2139 19851
+ 1088 22013
+ 31746 31747
= 31748 1
+ 1921 31744
+ 64 31750
+ 19851 31747
+ 2139 31752
= 31753 14059
+ 19851 14455
+ 1088 19920
= 31755 31756
spec 28058 8909 28059
spec 31757 1009 31758
refl 31751
law 31760
subst 31754 31750 31732 31759 31761
+ 31746 1
+ 2139 19920
= 31763 31764
spec 25945 1921 25946
spec 31765 31744 31766
subst 31749 31751 31733 31762 31767
* 5 14161
* 359 14161
+ 31769 31770
* 17 31664
* 750 31664
+ 31772 31773
= 31774 1
+ 31743 31770
+ 31746 31773
= 31777 31763
= 31773 1
+ 8908 1289
+ 8272 19012
= 31781 1
+ 8909 1289
+ 1088 19012
= 31784 14455
spec 19542 112 19543
refl 31783
law 31787
subst 31785 1289 1009 31786 31788
+ 1 19012
= 31781 31790
refl 31780
law 31792
subst 31791 8908 8909 19544 31793
subst 31782 31783 31744 31789 31794
spec 8928 112 19915
subst 31779 31780 31744 31795 31796
refl 31776
law 31798
subst 31778 31770 31744 31797 31799
+ 1 31773
= 31774 31801
= 31772 1
+ 59 1921
+ 69 19851
= 31805 19852
refl 31804
law 31807
subst 31806 59 64 27139 31808
spec 25244 1 25245
spec 72 112 31810
subst 31803 31804 31743 31809 31811
refl 31771
law 31813
subst 31802 31769 31743 31812 31814
subst 31775 31776 31745 31800 31815
* 31740 1
+ 70 8926
= 31817 31818
* 135 1
+ 313 59
= 31820 31821
all 31822
spec 80 5 3125
spec 31823 359 31824
spec 31819 14161 31825
subst 31742 31771 31745 31816 31826
subst 31742 31745 31733 31768 31827
* 31738 113
* 31740 14124
= 31830 31817
refl 31829
law 31832
subst 31831 113 14161 31318 31833
* 1 14124
= 31735 31835
spec 19710 5 19711
refl 31734
law 31838
subst 31836 717 31738 31837 31839
subst 31737 31829 31739 31834 31840
subst 31737 31739 31733 31828 31841
subst 31736 31734 31733 31842 31839
+ 8909 1921
+ 64 31844
+ 1009 31845
+ 1088 19851
+ 2139 31847
+ 22013 31848
= 31849 1
+ 1009 31844
+ 64 31851
+ 22013 31847
+ 2139 31853
= 31854 14059
= 31853 1
+ 1009 1921
+ 8909 31857
+ 22013 19851
+ 1088 31859
= 31860 14455
+ 22013 1
+ 1 22013
= 31862 31863
spec 15 1009 3125
spec 31864 1921 31865
refl 31858
law 31867
subst 31861 31857 31731 31866 31868
+ 22013 14455
+ 1088 31862
= 31870 31871
+ 22040 8
+ 22040 1
+ 5 31874
= 31873 31875
all 31876
spec 34 1009 3125
spec 31877 8909 31878
spec 31872 1921 31879
subst 31856 31858 31732 31869 31880
refl 31852
law 31882
subst 31855 31851 31732 31881 31883
+ 22013 14059
+ 2139 31862
= 31885 31886
spec 31877 64 31878
spec 31887 31844 31888
subst 31850 31852 31733 31884 31889
* 717 1
+ 1921 31891
+ 1009 31892
+ 22013 31721
= 31894 31862
= 31721 1
+ 64 8909
+ 1921 31897
+ 2139 1088
+ 19851 31899
= 31900 1
+ 1921 8909
+ 64 31902
+ 19851 1088
+ 2139 31904
= 31905 14059
spec 27900 8909 27901
refl 31903
law 31908
subst 31906 31902 31844 31907 31909
+ 19851 14059
= 31911 31764
spec 28058 64 28059
spec 31912 8909 31913
subst 31901 31903 31845 31910 31914
= 31721 19920
= 31720 1
* 31738 1
* 31740 5
= 31919 1
+ 59 8908
+ 69 8272
= 31922 1
+ 64 8908
+ 2139 8272
= 31925 14059
refl 31924
law 31927
subst 31926 8908 8909 19544 31928
= 31922 19723
refl 31921
law 31931
subst 31930 59 64 27139 31932
subst 31923 31924 31897 31929 31933
spec 31819 1 31825
subst 31920 31921 31897 31934 31935
= 31720 64
refl 31891
law 31938
subst 31937 717 31738 31837 31939
subst 31917 31918 31897 31936 31940
refl 31892
law 31942
subst 31916 31891 31897 31941 31943
subst 31896 31898 31845 31915 31944
refl 31893
law 31946
subst 31895 31892 31845 31945 31947
+ 1 31721
= 31722 31949
+ 1289 31892
refl 31951
law 31952
subst 31950 1289 1009 31786 31953
subst 31730 31893 31846 31948 31954
subst 31730 31846 31733 31890 31955
subst 31730 31733 31734 31843 31956
subst 31724 113 17 31729 31957
subst 31714 717 127 31719 31958
mp 31710 31711 31959
intro 31960
mp 31707 3125 31961
intro 31962
gen 31963
mp 116 3125 31964
intro 31965
dne 31966
mp 31703 3125 31967
intro 31968
gen 31969
mp 131 3125 31970
intro 31971
dne 31972
intro 31973
intro 31974
gen 31975
gen 31976
gen 31977
gen 31978
mp 158 31699 31979
intro 31980
+ 14233 1
= 31982 133
imp 31983 89
all 31984
imp 31985 89
+ 1292 1
= 31987 14233
imp 31988 89
all 31989
imp 31990 89
+ 14233 8
= 31992 133
spec 31989 8 3125
+ 1292 18
= 31995 14161
+ 25036 1
= 31995 31997
= 31995 1
+ 5 20490
+ 1 32000
+ 717 113
+ 25036 14124
= 1 32003
= 32003 1
+ 31738 14161
+ 31740 31664
= 32007 1
+ 1 20490
+ 5 32009
spec 32 20490 25468
+ 359 14161
+ 5 32012
+ 750 31664
+ 17 32014
= 32015 25
= 32014 1
+ 1 14233
+ 5 1292
= 32019 8
spec 19710 112 19711
refl 32018
law 32022
subst 32020 14233 20490 32021 32023
+ 757 8
+ 5 8048
= 32025 32026
all 32027
spec 34 359 3125
spec 32028 1 32029
spec 20462 112 32030
subst 32017 32018 32009 32024 32031
refl 32013
law 32033
subst 32016 32012 32009 32032 32034
+ 31740 1
+ 17 8043
= 32036 32037
spec 25142 359 25143
spec 32038 14161 32039
subst 32008 32013 32010 32035 32040
subst 32008 32010 32001 32011 32041
+ 31738 113
+ 31740 14124
= 32044 32036
refl 32043
law 32046
subst 32045 113 14161 31318 32047
+ 1 14124
= 32003 32049
refl 32002
law 32051
subst 32050 717 31738 31837 32052
subst 32005 32043 32006 32048 32053
subst 32005 32006 32001 32042 32054
subst 32004 32002 32001 32055 32052
+ 20490 13
+ 127 750
+ 32058 25187
= 32059 1
+ 1 31738
+ 112 32061
+ 5 31740
+ 127 32063
= 32064 1
+ 112 31738
+ 1 32066
+ 127 31740
+ 5 32068
= 32069 8
+ 127 25
= 32071 31650
spec 25608 5 25609
spec 32072 359 32073
refl 32067
law 32075
subst 32070 32066 32000 32074 32076
spec 20500 31738 25616
subst 32065 32067 32001 32077 32078
+ 359 13
+ 112 32080
+ 750 25187
+ 127 32082
= 32083 128
= 32082 1
+ 1 717
+ 5 25036
= 32087 8
refl 32086
law 32089
subst 32088 717 31738 31837 32090
spec 20462 5 32030
subst 32085 32086 32061 32091 32092
refl 32081
law 32094
subst 32084 32080 32061 32093 32095
+ 32058 1
+ 127 8043
= 32097 32098
+ 717 1
= 32100 25605
all 32101
spec 23 112 3125
spec 32102 359 32103
spec 32099 13 32104
subst 32060 32081 32062 32096 32105
subst 32060 32062 32001 32079 32106
+ 20490 8
+ 32058 18
= 32109 32097
refl 32108
law 32111
subst 32110 8 13 25411 32112
+ 1 18
= 31995 32114
refl 31992
law 32116
subst 32115 14233 20490 32021 32117
subst 31999 32108 32057 32113 32118
subst 31999 32057 32001 32107 32119
subst 31999 32001 32002 32056 32120
subst 31998 113 17 31729 32121
subst 31996 717 127 31719 32122
mp 31993 31994 32123
intro 32124
mp 31991 3125 32125
intro 32126
gen 32127
mp 116 3125 32128
intro 32129
dne 32130
mp 31986 3125 32131
intro 32132
gen 32133
mp 131 3125 32134
intro 32135
dne 32136
intro 32137
intro 32138
gen 32139
gen 32140
gen 32141
gen 32142
mp 145 31981 32143
intro 32144
= 20498 17
spec 29482 8 3125
+ 359 18
= 32148 1
= 32148 13
= 1 23092
subst 32151 14124 112 3125 23214
subst 3441 112 14124 32152 9006
+ 1 31664
+ 23092 5
= 1 32155
= 32155 1
+ 23378 5
= 32158 1
+ 5 10968
spec 32 127 25468
+ 17 717
= 32162 25
spec 20451 1 20452
refl 20499
law 32165
subst 32163 128 10968 32164 32166
+ 23378 1
+ 17 2244
= 32168 32169
spec 25142 127 25143
spec 32170 1 32171
subst 32159 20499 32160 32167 32172
subst 32159 32160 32154 32161 32173
= 32155 13
spec 20451 5 20452
refl 20516
law 32177
subst 32175 14124 31664 32176 32178
subst 32157 31673 32154 32174 32179
subst 32156 20516 32154 32180 32178
+ 127 13
+ 359 25187
= 32183 1
+ 5 23092
= 32185 8
refl 32049
law 32187
subst 32186 14124 31664 32176 32188
spec 20463 1 20464
spec 25607 5 32190
subst 32184 32049 32154 32189 32191
= 32148 2244
refl 20498
law 32194
subst 32193 8 13 25411 32195
subst 32149 32182 32154 32192 32196
subst 32149 32154 20516 32181 32197
subst 32150 14124 112 32153 32198
subst 32149 113 17 31729 32199
mp 32146 32147 32200
intro 32201
mp 29484 3125 32202
intro 32203
gen 32204
mp 116 3125 32205
intro 32206
dne 32207
mp 13619 3125 32208
intro 32209
gen 32210
mp 116 3125 32211
intro 32212
dne 32213
intro 32214
intro 32215
gen 32216
gen 32217
gen 32218
mp 126 32145 32219
intro 32220
= 8622 1
spec 106 0 3125
= 8624 1
subst 32224 5 1 3125 8628
mp 32222 32223 32225
intro 32226
intro 32227
gen 32228
gen 32229
mp 111 32221 32230
intro 32231
= 15345 193
spec 100 51 3125
= 1 6
subst 32235 193 219 16395 31465
subst 16374 219 193 32236 16372
mp 32233 32234 32237
intro 32238
gen 32239
mp 103 32232 32240
intro 32241
spec 95 1 3125
mp 3 32243 30101
intro 32244
gen 32245
mp 98 32242 32246
intro 32247
= 8993 1
spec 90 0 3125
mp 32249 32250 16378
intro 32251
gen 32252
mp 93 32248 32253
intro 32254
* 69 193
* 5 193
* 17 32257
= 32256 32258
imp 84 32259
all 32260
* 59 0
* 5 15351
= 32262 32263
ind 84
* 69 0
= 32266 1
= 10024 70
= 1 12366
mul0 1
law 32270
refl 15351
law 32272
subst 32269 15351 0 32271 32273
refl 12366
law 32275
subst 32268 0 15351 32274 32276
= 1 10024
subst 32278 12366 0 12381 32276
subst 2531 12366 32263 32277 32279
mul0 59
law 32281
subst 32267 0 32263 32280 32282
mp 32264 32265 32283
* 279 6
= 32285 1
+ 82 69
* 279 5
+ 32288 279
= 32289 1
+ 83 69
+ 28306 279
= 32292 1
+ 59 5
* 17 32294
+ 69 17
* 112 32296
= 32297 313
= 1 2363
mulS 5 1
law 32300
refl 32257
law 32302
subst 32299 32257 32294 32301 32303
refl 32295
law 32305
subst 32298 32294 32257 32304 32306
= 1 32297
* 112 254
+ 28306 313
= 32309 32310
spec 12707 59 12708
spec 32311 5 32312
subst 32308 32295 32291 32313 32306
subst 32293 32295 32258 32307 32314
= 32289 14172
refl 32287
law 32317
subst 32316 82 83 3125 32318
subst 32290 32291 32258 32315 32319
mulS 69 1
law 32321
subst 32286 32287 32258 32320 32322
intro 32323
gen 32324
mp 32261 32284 32325
gen 32326
gen 32327
mp 87 32255 32328
intro 32329
* 14131 5
= 32331 1
* 1 18
* 5 14131
= 32334 1
+ 3123 64
+ 1921 2139
= 32337 1
+ 70 64
+ 148 2139
= 32340 1070
spec 66 1 3125
spec 65 5 32342
refl 32339
law 32344
subst 32341 64 59 32343 32345
= 32337 14049
spec 65 17 32342
refl 32336
law 32349
subst 32347 3123 70 32348 32350
subst 32338 32339 77 32346 32351
* 5 113
+ 1921 59
= 32353 32354
spec 73 17 8960
spec 32355 5 32356
subst 32335 32336 77 32352 32357
* 14131 1
* 1 14131
= 32359 32360
spec 66 18 3125
spec 32361 1 32362
subst 32332 32333 77 32358 32363
gen 32364
gen 32365
gen 32366
mp 81 32330 32367
intro 32368
* 17 31489
* 17 193
+ 69 32371
= 32370 32372
imp 72 32373
all 32374
* 5 8993
+ 59 12366
= 32376 32377
ind 72
* 17 8622
= 32380 1
= 69 1
+ 59 0
+ 69 0
= 32384 254
refl 32383
law 32386
subst 32385 0 12366 32279 32387
= 1 32384
add0 59
law 32390
subst 32389 32383 59 32391 32387
subst 32382 32383 32377 32388 32392
= 32380 70
refl 32376
law 32395
subst 32394 8993 1 16378 32396
subst 32381 59 32377 32393 32397
mp 32378 32379 32398
* 112 31501
= 32400 1
* 17 9
s 18
* 112 32403
= 32404 1
+ 68 17
* 112 18
+ 32407 112
= 32408 1
+ 71 17
+ 279 148
+ 32411 112
= 32412 1
+ 70 17
+ 69 32414
+ 148 112
+ 279 32416
= 32417 280
* 112 6
= 1 32419
mulS 17 1
law 32421
refl 32371
law 32423
subst 32420 32371 32414 32422 32424
refl 32415
law 32426
subst 32418 32414 32371 32425 32427
+ 32411 1
+ 279 1070
= 32429 32430
+ 21595 1
+ 385 8
= 32432 32433
all 32434
spec 23 69 3125
spec 32435 70 32436
spec 32431 17 32437
subst 32413 32415 32372 32428 32438
= 32408 14161
refl 32406
law 32441
subst 32440 68 71 3125 32442
subst 32409 32410 32372 32439 32443
mulS 17 8
law 32445
subst 32405 32406 32372 32444 32446
= 32400 313
addS 5 1
law 32449
refl 32370
law 32451
subst 32448 31489 9 32450 32452
subst 32401 32402 32372 32447 32453
intro 32454
gen 32455
mp 32375 32399 32456
gen 32457
gen 32458
mp 75 32369 32459
intro 32460
= 32257 29155
imp 65 32462
all 32463
= 15351 48
ind 65
= 12366 1
spec 49 1 3125
refl 48
law 32469
subst 3016 48 0 32468 32470
subst 32467 0 48 32471 32271
mp 32465 32466 32472
= 2363 1
= 32296 1
+ 64 5
* 6 17
= 1 32477
spec 62 1 3125
spec 61 5 32479
refl 29155
law 32481
subst 32478 29155 32476 32480 32482
= 32296 42
refl 32294
law 32485
subst 32484 59 64 3125 32486
subst 32475 32476 29155 32483 32487
subst 32474 32294 29155 32488 32301
intro 32489
gen 32490
mp 32464 32473 32491
gen 32492
mp 67 32461 32493
intro 32494
* 6 193
+ 32257 193
= 32496 32497
imp 61 32498
all 32499
+ 15351 0
= 31030 32501
ind 61
= 31034 1
= 1 12367
add0 15351
law 32506
refl 32501
law 32508
subst 32505 32501 15351 32507 32509
subst 2531 15351 32501 32510 32274
subst 32504 0 32501 32511 31038
mp 32502 32503 32512
* 168 6
= 32514 1
+ 27865 168
= 32516 1
+ 60 6
+ 69 5
+ 32519 168
= 32520 1
+ 60 5
s 32522
+ 32519 17
s 32524
= 32525 1
+ 32294 1
s 32527
+ 32296 5
s 32529
= 32530 1
+ 32294 193
+ 32296 6
= 32533 31491
refl 32532
law 32535
subst 32534 32294 32257 32304 32536
= 1 32533
addS 32294 1
law 32539
subst 32538 32532 32528 32540 32536
subst 32531 32532 32497 32537 32541
= 32525 193
+ 32519 1
+ 254 5
= 32544 32545
+ 687 1
+ 280 5
= 32547 32548
all 32549
spec 29 59 3125
spec 32550 1 32551
spec 32546 5 32552
refl 32523
law 32554
subst 32543 32522 32527 32553 32555
subst 32526 32528 32497 32542 32556
addS 60 5
law 32558
subst 32521 32523 32497 32557 32559
= 32516 19539
subst 32561 58 60 3125 31155
subst 32517 32518 32497 32560 32562
mulS 6 1
law 32564
subst 32515 31153 32497 32563 32565
intro 32566
gen 32567
mp 32500 32513 32568
gen 32569
mp 63 32495 32570
intro 32571
* 51 193
= 32573 193
imp 56 32574
all 32575
* 51 0
= 32577 0
ind 56
mul0 51
law 32580
mp 32578 32579 32581
* 51 6
= 32583 1
+ 55 51
+ 452 51
= 32586 1
+ 55 0
s 32588
+ 452 0
s 32590
= 32591 1
subst 16388 55 1 3125 16390
= 32591 193
add0 55
law 32595
refl 32589
law 32597
subst 32594 32588 55 32596 32598
subst 32592 16361 193 32593 32599
addS 55 0
law 32601
subst 32587 32589 193 32600 32602
mulS 51 1
law 32604
subst 32584 32585 193 32603 32605
intro 32606
gen 32607
mp 32576 32582 32608
mp 57 32572 32609
intro 32610
= 8941 1
+ 15351 1
+ 12366 5
= 32614 1
= 32614 13
refl 32613
law 32617
subst 32616 15351 0 32271 32618
subst 32615 2 1 30101 32619
mulS 1 0
law 32621
subst 32612 32613 1 32620 32622
gen 32623
mp 54 32611 32624
intro 32625
* 0 193
= 32627 0
imp 49 32628
all 32629
* 0 0
= 32631 0
ind 49
mul0 0
law 32634
mp 32632 32633 32635
* 0 6
= 32637 1
+ 48 0
+ 3015 0
= 32640 1
add0 48
law 32642
subst 32641 48 0 3125 32643
mulS 0 1
law 32645
subst 32638 32639 0 32644 32646
intro 32647
gen 32648
mp 32630 32636 32649
mp 50 32626 32650
intro 32651
= 113 25
imp 32653 10771
= 128 8
imp 32655 3228
all 32656
spec 40 17 3125
spec 32657 5 32658
spec 32654 1 32659
= 135 1
= 31547 1
spec 14 5 16371
subst 32662 13 8 32663 3125
subst 32661 42 8 32664 31583
mp 36 32660 32665
intro 32666
gen 32667
gen 32668
gen 32669
mp 47 32652 32670
intro 32671
+ 17 193
= 32673 31489
imp 32674 37
imp 38 32675
all 32676
= 8622 8993
imp 32678 104
ind 38
subst 32224 8993 1 16378 3125
subst 402 8622 1 32681 31506
intro 32682
mp 32679 32680 32683
= 31543 9
inj 25 8
law 32686
+ 112 6
= 32688 1
subst 32689 31489 9 32450 3125
= 1 32688
addS 17 1
law 32692
refl 32673
law 32694
subst 32691 32673 31543 32693 32695
subst 31545 32673 9 32690 32696
mp 32685 32687 32697
mp 36 3125 32698
intro 32699
intro 32700
gen 32701
mp 32677 32684 32702
gen 32703
gen 32704
mp 41 32672 32705
intro 32706
+ 112 18
= 32708 1
+ 14131 5
= 32710 1
+ 25187 1
+ 17 112
+ 32713 1
= 32714 25865
spec 25142 17 25143
spec 32715 1 32716
= 32710 13
spec 14162 5 14163
refl 19
law 32720
subst 32718 18 25187 32719 32721
subst 32711 32712 31 32717 32722
= 1 32710
+ 14131 1
= 32725 25864
spec 20518 5 20519
spec 32726 1 32727
subst 32724 19 20 32728 32721
subst 32709 19 31 32723 32729
gen 32730
gen 32731
gen 32732
mp 35 32707 32733
intro 32734
+ 17 13
+ 135 17
= 1 32737
spec 20518 1 20519
spec 25141 5 32739
refl 26
law 32741
subst 32738 26 32736 32740 32742
= 32708 113
refl 20
law 32745
subst 32744 8 13 25411 32746
subst 32709 32736 26 32743 32747
subst 32711 20 26 32748 32728
gen 32749
gen 32750
gen 32751
mp 30 32735 32752
intro 32753
+ 18 193
+ 17 31489
= 32755 32756
imp 21 32757
all 32758
+ 8 0
+ 5 8993
= 32760 32761
ind 21
+ 18 0
= 32764 1
= 18 25
= 1 8622
refl 8993
law 32768
subst 32767 8993 1 16378 32769
refl 8
law 32771
subst 32766 1 8993 32770 32772
add0 8
law 32774
subst 32765 8 32761 32773 32775
mp 32762 32763 32776
+ 14131 6
= 32778 1
s 19
s 32710
= 32781 1
s 20
s 32708
= 32784 1
+ 17 9
+ 112 32403
= 32787 113
= 1 31501
subst 32789 31489 9 32450 31517
refl 32786
law 32791
subst 32788 9 31489 32790 32792
= 1 32787
addS 17 8
law 32795
subst 32794 32786 32783 32796 32792
subst 32785 32786 32756 32793 32797
= 32781 193
refl 32780
law 32800
subst 32799 19 20 3125 32801
subst 32782 32783 32756 32798 32802
addS 18 1
law 32804
subst 32779 32780 32756 32803 32805
intro 32806
gen 32807
mp 32759 32777 32808
gen 32809
gen 32810
mp 24 32754 32811
intro 32812
= 31489 27625
imp 14 32814
all 32815
= 8993 2
ind 14
+ 0 5
= 1 32819
refl 2
law 32821
subst 32820 2 1 30101 32822
subst 32222 1 2 32823 16378
mp 32817 32818 32824
= 32403 1
s 13
= 1 27628
spec 11 1 3125
spec 10 5 32829
subst 32828 27625 32827 32830 27658
= 32403 193
refl 9
law 32833
subst 32832 8 13 3125 32834
subst 32826 32827 27625 32831 32835
subst 31502 9 27625 32836 32450
intro 32837
gen 32838
mp 32816 32825 32839
gen 32840
mp 16 32813 32841
intro 32842
+ 6 193
s 31489
= 32844 32845
imp 10 32846
all 32847
+ 193 0
= 32849 16375
ind 10
+ 6 0
= 32852 1
subst 31443 1 8993 32770 31465
add0 193
law 32855
subst 32853 193 16375 32854 32856
mp 32850 32851 32857
+ 168 6
= 32859 1
s 7
s 27631
= 32862 1
s 9
s 32403
= 32865 193
refl 32864
law 32867
subst 32866 9 31489 32790 32868
= 32862 193
refl 32861
law 32871
subst 32870 7 9 3125 32872
subst 32863 32864 32845 32869 32873
addS 6 1
law 32875
subst 32860 32861 32845 32874 32876
intro 32877
gen 32878
mp 32848 32858 32879
gen 32880
mp 12 32843 32881
intro 32882
+ 0 193
= 32884 193
imp 3 32885
all 32886
= 12376 0
ind 3
mp 32888 32889 12378
+ 0 6
= 32891 1
s 2
s 32819
= 32894 193
refl 32893
law 32896
subst 32895 2 1 3125 32897
addS 0 1
law 32899
subst 32892 32893 193 32898 32900
intro 32901
gen 32902
mp 32887 32890 32903
mp 4 32883 32904"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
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
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 3 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((((n5 * n6) + n8) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n6)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n8 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + n7) = n6) → False)) → False) → False)) → False)) → False)) → False) → (n7 = n4))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n7) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n6 = 0) → (n8 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n8) + n13) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n6 = 0) → (n9 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n9) + n13) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((n7 = 0) → (n12 = (0 * n11))) → (((((n8 = 0) → (n12 = (0 * n10))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = 0) → (n12 = 0))))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = (Nat.succ 0)) → (n12 = 0))))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = 0) → (n12 = 0))))) → ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = (Nat.succ 0)) → (n12 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (((∀ n5 : Nat, (((n4 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = (n4 * n2))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) ∧ (((n5 * n6) + n8) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = n6)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ (Nat.succ 0)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n8) + n7) = n6))))) → (n7 = n4))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n7) + n13) = n0))))) → ((((n6 = 0) → (n8 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n8) + n13) = n2))))) → ((((n6 = 0) → (n9 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n9) + n13) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n12) = n9))))) → (((n7 = 0) → (n12 = (0 * n11))) ∧ (((n8 = 0) → (n12 = (0 * n10))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = 0) → (n12 = 0))))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = (Nat.succ 0)) → (n12 = 0))))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = 0) → (n12 = 0))))) ∧ (((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = (Nat.succ 0)) → (n12 = (Nat.succ 0)))))))))))))))))))))))))) → ((∃ n5 : Nat, ((n4 + n5) = (Nat.succ 0))) → (n3 = (n4 * n2))))))))))) :=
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
