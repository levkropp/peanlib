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
v n2
+ 10 1
= 11 4
imp 12 6
all 13
imp 14 6
v n1
+ 16 1
= 17 4
imp 18 6
all 19
imp 20 6
s 4
+ 22 1
* 4 16
s 24
= 23 25
imp 26 6
all 27
imp 28 6
* 1 25
+ 30 4
= 10 31
imp 32 6
all 33
imp 34 6
imp 35 6
imp 29 36
imp 37 6
s 10
+ 39 1
v n12
= 40 41
imp 42 6
all 43
imp 44 6
s 16
+ 46 1
* 39 0
s 48
= 47 49
imp 50 6
all 51
imp 52 6
v n4
* 1 49
+ 55 16
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
* 16 22
s 64
+ 65 1
s 39
* 67 0
s 68
= 66 69
imp 70 6
all 71
imp 72 6
* 1 69
+ 74 64
= 54 75
imp 76 6
all 77
imp 78 6
imp 79 6
imp 73 80
imp 81 6
imp 63 82
imp 45 83
all 84
all 85
v n9
s 87
+ 88 1
v n10
s 90
* 91 16
s 92
= 89 93
imp 94 6
all 95
imp 96 6
* 1 93
+ 98 87
= 10 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 86 107
imp 108 6
imp 109 6
imp 38 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
v n6
= 119 3
v n5
= 121 3
imp 120 122
+ 4 1
v n7
= 124 125
imp 126 6
all 127
imp 128 6
v n8
= 47 130
imp 131 6
all 132
imp 133 6
* 125 119
+ 135 1
v n15
= 136 137
imp 138 6
imp 134 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 129 144
imp 145 6
imp 123 146
imp 147 6
= 54 3
imp 120 149
* 125 121
+ 151 1
v n14
= 152 153
imp 154 6
imp 134 155
imp 156 6
imp 157 6
all 158
imp 159 6
imp 129 160
imp 161 6
imp 150 162
imp 163 6
= 0 3
imp 120 165
* 125 54
+ 167 1
v n13
= 168 169
imp 170 6
imp 134 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 129 176
imp 177 6
imp 166 178
imp 179 6
= 22 3
= 10 121
imp 181 182
= 124 22
imp 184 6
all 185
imp 186 6
s 0
+ 188 1
= 189 22
imp 190 6
all 191
imp 192 6
* 22 1
+ 194 0
= 195 119
imp 196 6
all 197
imp 198 6
imp 199 6
imp 193 200
imp 201 6
imp 187 202
imp 203 6
imp 183 204
imp 205 6
= 16 54
imp 181 207
= 40 22
imp 209 6
all 210
imp 211 6
+ 194 10
= 213 121
imp 214 6
all 215
imp 216 6
imp 217 6
imp 212 218
imp 219 6
imp 187 220
imp 221 6
imp 208 222
imp 223 6
= 1 0
imp 181 225
= 47 22
imp 227 6
all 228
imp 229 6
+ 194 16
= 231 54
imp 232 6
all 233
imp 234 6
imp 235 6
imp 230 236
imp 237 6
imp 187 238
imp 239 6
imp 226 240
imp 241 6
v n17
* 243 16
= 1 244
imp 122 245
v n16
* 247 10
= 1 248
imp 149 249
imp 122 6
imp 149 6
= 10 3
= 16 3
v n18
= 1 255
imp 254 256
imp 253 257
imp 252 258
imp 251 259
= 16 4
= 1 243
imp 261 262
imp 253 263
imp 252 264
imp 251 265
= 10 4
= 1 247
imp 254 268
imp 267 269
imp 252 270
imp 251 271
= 1 137
imp 261 273
imp 267 274
imp 252 275
imp 251 276
imp 277 6
imp 272 278
imp 279 6
imp 280 6
imp 266 281
imp 282 6
imp 283 6
imp 260 284
imp 285 6
imp 286 6
imp 250 287
imp 288 6
imp 289 6
imp 246 290
imp 291 6
imp 242 292
imp 224 293
imp 206 294
imp 180 295
imp 164 296
imp 148 297
imp 118 298
all 299
all 300
all 301
all 302
all 303
all 304
all 305
all 306
* 22 137
v n11
+ 308 309
= 136 310
imp 311 6
imp 134 312
imp 313 6
imp 314 6
all 315
imp 316 6
imp 129 317
imp 318 6
imp 123 319
imp 320 6
* 22 153
+ 322 90
= 152 323
imp 324 6
imp 134 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 129 330
imp 331 6
imp 150 332
imp 333 6
= 168 41
imp 335 6
imp 134 336
imp 337 6
imp 338 6
all 339
imp 340 6
imp 129 341
imp 342 6
imp 166 343
imp 344 6
imp 345 295
imp 334 346
imp 321 347
imp 118 348
all 349
all 350
all 351
all 352
all 353
all 354
all 355
all 356
= 90 3
= 1 90
imp 254 359
imp 253 360
= 1 87
imp 261 362
imp 253 363
= 1 130
imp 254 365
imp 267 366
= 1 125
imp 261 368
imp 267 369
imp 370 6
imp 367 371
imp 372 6
imp 373 6
imp 364 374
imp 375 6
imp 376 6
imp 361 377
imp 378 6
* 22 54
+ 380 1
= 0 381
imp 379 382
imp 358 383
imp 357 384
imp 307 385
imp 21 386
imp 15 387
imp 9 388
all 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399"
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
= 5 757
imp 268 2537
imp 1328 2538
= 17 51
= 5 750
imp 2540 2541
imp 1328 2542
= 112 51
= 5 359
imp 268 2545
imp 2544 2546
= 5 127
imp 2540 2548
imp 2544 2549
imp 2550 89
imp 2547 2551
imp 2552 89
imp 2553 89
imp 2543 2554
imp 2555 89
imp 2556 89
imp 2539 2557
imp 2558 89
= 1 757
imp 268 2560
imp 1328 2561
= 1 750
imp 2540 2563
imp 1328 2564
= 1 359
imp 268 2566
imp 2544 2567
= 1 127
imp 2540 2569
imp 2544 2570
imp 2571 89
imp 2568 2572
imp 2573 89
imp 2574 89
imp 2565 2575
imp 2576 89
imp 2577 89
imp 2562 2578
imp 2579 89
imp 2580 104
imp 2559 2581
imp 1953 2582
imp 2008 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
= 902 0
= 17 127
imp 1689 2594
= 380 450
imp 2596 89
all 2597
imp 2598 89
+ 1700 112
= 2600 359
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 1695 2607
imp 2608 89
imp 2595 2609
imp 2610 89
imp 1689 1049
= 169 450
imp 2613 89
all 2614
imp 2615 89
+ 1700 17
= 2617 127
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 1695 2624
imp 2625 89
imp 2612 2626
imp 2627 89
* 757 5
= 1 2629
imp 1446 2630
* 750 17
= 1 2632
imp 1328 2633
imp 1446 89
imp 1328 89
= 1 902
imp 269 2637
imp 268 2638
imp 2636 2639
imp 2635 2640
= 5 51
imp 2642 2560
imp 268 2643
imp 2636 2644
imp 2635 2645
imp 269 2563
imp 2540 2647
imp 2636 2648
imp 2635 2649
imp 2642 2566
imp 2540 2651
imp 2636 2652
imp 2635 2653
imp 2654 89
imp 2650 2655
imp 2656 89
imp 2657 89
imp 2646 2658
imp 2659 89
imp 2660 89
imp 2641 2661
imp 2662 89
imp 2663 89
imp 2634 2664
imp 2665 89
imp 2666 89
imp 2631 2667
imp 2668 89
imp 2652 89
imp 2648 2670
imp 2671 89
imp 2672 89
imp 2644 2673
imp 2674 89
imp 2675 89
imp 2639 2676
imp 2677 89
imp 2669 2678
imp 2628 2679
imp 2611 2680
imp 2593 2681
all 2682
all 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
= 51 0
imp 2692 191
= 219 51
imp 2694 89
all 2695
imp 2696 89
= 7 51
imp 2698 89
all 2699
imp 2700 89
+ 452 1
= 2702 17
imp 2703 89
imp 2701 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2697 2709
imp 2710 89
imp 2693 2711
imp 2712 89
imp 2713 1748
all 2714
all 2715
+ 1868 17
= 1 2717
imp 1689 2718
* 450 17
+ 2720 112
= 1754 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 1753 2726
imp 2727 89
imp 1695 2728
imp 2729 89
imp 2719 2730
imp 2731 89
imp 2732 331
all 2733
imp 1899 2734
all 2735
all 2736
+ 1478 1
= 2738 1419
imp 2739 89
all 2740
imp 2741 89
+ 1424 935
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2750 89
imp 1413 2751
imp 2752 89
imp 2753 89
imp 466 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 750 0
imp 2763 1445
= 219 757
imp 2765 89
all 2766
imp 2767 89
= 7 902
imp 2769 89
all 2770
imp 2771 89
* 757 750
+ 2773 1
= 2774 1639
imp 2775 89
imp 2772 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2768 2781
imp 2782 89
imp 2764 2783
imp 2784 89
imp 2763 1446
* 757 359
+ 2787 1
v n14
= 2788 2789
imp 2790 89
imp 2772 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2768 2796
imp 2797 89
imp 2786 2798
imp 2799 89
imp 2763 1328
* 757 127
+ 2802 1
= 2803 1648
imp 2804 89
imp 2772 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2768 2810
imp 2811 89
imp 2801 2812
imp 2813 89
= 17 359
imp 1689 2815
= 2600 750
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2599 2821
imp 2822 89
imp 1695 2823
imp 2824 89
imp 2816 2825
imp 2826 89
imp 1689 2548
= 2617 359
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2616 2833
imp 2834 89
imp 1695 2835
imp 2836 89
imp 2828 2837
imp 2838 89
imp 1689 311
= 1754 127
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 1753 2845
imp 2846 89
imp 1695 2847
imp 2848 89
imp 2840 2849
imp 2850 89
v n17
* 2852 5
= 1 2853
imp 1445 2854
v n16
* 2856 17
= 1 2857
imp 1446 2858
imp 1445 89
v n18
= 1 2861
imp 269 2862
imp 268 2863
imp 2635 2864
imp 2860 2865
= 1 2852
imp 2642 2867
imp 268 2868
imp 2635 2869
imp 2860 2870
= 1 2856
imp 269 2872
imp 2540 2873
imp 2635 2874
imp 2860 2875
= 1 1639
imp 2642 2877
imp 2540 2878
imp 2635 2879
imp 2860 2880
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2871 2885
imp 2886 89
imp 2887 89
imp 2866 2888
imp 2889 89
imp 2890 89
imp 2859 2891
imp 2892 89
imp 2893 89
imp 2855 2894
imp 2895 89
imp 2851 2896
imp 2839 2897
imp 2827 2898
imp 2814 2899
imp 2800 2900
imp 2785 2901
imp 2762 2902
all 2903
all 2904
all 2905
all 2906
all 2907
all 2908
all 2909
all 2910
* 450 1639
+ 2912 1469
= 2774 2913
imp 2914 89
imp 2772 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2768 2920
imp 2921 89
imp 2764 2922
imp 2923 89
* 450 2789
+ 2925 1416
= 2788 2926
imp 2927 89
imp 2772 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2768 2933
imp 2934 89
imp 2786 2935
imp 2936 89
= 2803 1390
imp 2938 89
imp 2772 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2768 2944
imp 2945 89
imp 2801 2946
imp 2947 89
imp 2948 2899
imp 2937 2949
imp 2924 2950
imp 2762 2951
all 2952
all 2953
all 2954
all 2955
all 2956
all 2957
all 2958
all 2959
= 1416 0
= 1 1416
imp 269 2962
imp 268 2963
= 1 935
imp 2642 2965
imp 268 2966
imp 2540 2638
imp 2540 2643
imp 2969 89
imp 2968 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
imp 2964 2976
imp 2977 89
imp 470 1410
all 2979
all 2980
= 1415 453
imp 2982 89
all 2983
imp 2984 89
+ 458 902
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2993 89
imp 2981 2994
imp 2995 89
imp 2996 89
imp 466 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
= 1457 1416
imp 3006 89
imp 1455 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 1451 3012
imp 3013 89
imp 1447 3014
imp 3015 89
= 1589 453
imp 3017 89
all 3018
imp 3019 89
+ 458 359
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 2981 3029
imp 3030 89
imp 3031 89
imp 466 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
* 450 1469
+ 3041 757
= 280 3042
imp 3043 89
imp 278 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 274 3049
imp 3050 89
imp 270 3051
imp 3052 89
imp 3053 1767
imp 3040 3054
imp 1712 3055
imp 3016 3056
imp 3005 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
imp 2978 3064
imp 2961 3065
imp 2960 3066
imp 2911 3067
imp 2128 3068
imp 1899 3069
imp 1953 3070
all 3071
all 3072
all 3073
all 3074
all 3075
all 3076
all 3077
all 3078
all 3079
all 3080
all 3081
* 902 17
= 5 3083
imp 1445 3084
* 757 112
= 5 3086
imp 1446 3087
= 5 935
imp 268 3089
imp 1328 3090
imp 2635 3091
imp 2860 3092
= 5 902
imp 2540 3094
imp 1328 3095
imp 2635 3096
imp 2860 3097
imp 2544 2538
imp 2635 3099
imp 2860 3100
imp 2544 2542
imp 2635 3102
imp 2860 3103
imp 3104 89
imp 3101 3105
imp 3106 89
imp 3107 89
imp 3098 3108
imp 3109 89
imp 3110 89
imp 3093 3111
imp 3112 89
imp 3113 89
imp 3088 3114
imp 3115 89
imp 3116 89
imp 3085 3117
imp 3118 89
= 1 3083
imp 1445 3120
= 1 3086
imp 1446 3122
imp 268 2965
imp 1328 3124
imp 2635 3125
imp 2860 3126
imp 2540 2637
imp 1328 3128
imp 2635 3129
imp 2860 3130
imp 2544 2561
imp 2635 3132
imp 2860 3133
imp 2544 2564
imp 2635 3135
imp 2860 3136
imp 3137 89
imp 3134 3138
imp 3139 89
imp 3140 89
imp 3131 3141
imp 3142 89
imp 3143 89
imp 3127 3144
imp 3145 89
imp 3146 89
imp 3123 3147
imp 3148 89
imp 3149 89
imp 3121 3150
imp 3151 89
imp 3152 104
imp 3119 3153
imp 1953 3154
imp 2008 3155
all 3156
all 3157
all 3158
all 3159
all 3160
all 3161
all 3162
all 3163
all 3164
all 3165
s 757
= 169 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 1178
all 3172
all 3173
s 360
* 3175 5
s 3176
= 380 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 112
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 89
imp 3174 3191
imp 3192 89
imp 3193 89
imp 466 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
= 1 1921
imp 3202 3203
imp 1244 3204
all 3205
all 3206
all 3207
all 3208
= 254 127
imp 3210 89
imp 253 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 301 3216
imp 3217 89
imp 297 3218
imp 3219 89
= 1868 0
imp 3221 191
= 219 2720
imp 3223 89
all 3224
imp 3225 89
* 450 112
= 7 3227
imp 3228 89
all 3229
imp 3230 89
* 2720 5
+ 3232 1
* 450 127
+ 3234 112
= 3233 3235
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3226 3242
imp 3243 89
imp 3222 3244
imp 3245 89
imp 3220 3246
imp 301 3247
imp 1953 3248
all 3249
all 3250
all 3251
all 3252
s 1648
= 169 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 1410
all 3259
all 3260
s 1469
s 3262
* 3263 5
s 3264
= 1415 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 902
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 89
imp 3261 3279
imp 3280 89
imp 3281 89
imp 466 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
* 450 757
+ 3291 902
= 1457 3292
imp 3293 89
imp 1455 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 1451 3299
imp 3300 89
imp 1447 3301
imp 3302 89
= 169 1648
imp 3304 89
all 3305
imp 3306 89
imp 3307 1410
all 3308
all 3309
* 3262 5
s 3311
= 1589 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 359
= 17 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3325 89
imp 3310 3326
imp 3327 89
imp 3328 89
imp 466 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 280 757
imp 3338 89
imp 278 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 274 3344
imp 3345 89
imp 270 3346
imp 3347 89
imp 3348 1767
imp 3337 3349
imp 1712 3350
imp 3303 3351
imp 3290 3352
all 3353
all 3354
all 3355
all 3356
all 3357
all 3358
imp 1899 3359
all 3360
all 3361
all 3362
= 2774 2856
imp 3364 89
imp 2772 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 2768 3370
imp 3371 89
imp 2764 3372
imp 3373 89
= 2788 1639
imp 3375 89
imp 2772 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 2768 3381
imp 3382 89
imp 2786 3383
imp 3384 89
= 2803 2789
imp 3386 89
imp 2772 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 2768 3392
imp 3393 89
imp 2801 3394
imp 3395 89
* 2861 5
= 1 3397
imp 1445 3398
* 2852 17
= 1 3400
imp 1446 3401
v n19
= 1 3403
imp 269 3404
imp 268 3405
imp 2635 3406
imp 2860 3407
imp 2642 2862
imp 268 3409
imp 2635 3410
imp 2860 3411
imp 269 2867
imp 2540 3413
imp 2635 3414
imp 2860 3415
imp 2642 2872
imp 2540 3417
imp 2635 3418
imp 2860 3419
imp 3420 89
imp 3416 3421
imp 3422 89
imp 3423 89
imp 3412 3424
imp 3425 89
imp 3426 89
imp 3408 3427
imp 3428 89
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
imp 3399 3433
imp 3434 89
imp 2851 3435
imp 2839 3436
imp 2827 3437
imp 3396 3438
imp 3385 3439
imp 3374 3440
imp 2762 3441
all 3442
all 3443
all 3444
all 3445
all 3446
all 3447
all 3448
all 3449
* 450 2856
+ 3451 1390
= 2774 3452
imp 3453 89
imp 2772 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 2768 3459
imp 3460 89
imp 2764 3461
imp 3462 89
= 2788 2913
imp 3464 89
imp 2772 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2768 3470
imp 3471 89
imp 2786 3472
imp 3473 89
imp 2814 3438
imp 3474 3475
imp 3463 3476
imp 2762 3477
all 3478
all 3479
all 3480
all 3481
all 3482
all 3483
all 3484
all 3485
= 169 3262
imp 3487 89
all 3488
imp 3489 89
imp 3490 1410
all 3491
all 3492
s 1478
* 3494 5
s 3495
= 1415 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 902
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
imp 3509 89
imp 3493 3510
imp 3511 89
imp 3512 89
imp 466 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 1457 1469
imp 3522 89
imp 1455 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 1451 3528
imp 3529 89
imp 1447 3530
imp 3531 89
= 1589 3496
imp 3533 89
all 3534
imp 3535 89
+ 3501 359
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 3493 3545
imp 3546 89
imp 3547 89
imp 466 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
* 450 1390
+ 3557 902
= 280 3558
imp 3559 89
imp 278 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 274 3565
imp 3566 89
imp 270 3567
imp 3568 89
imp 3569 1767
imp 3556 3570
imp 1712 3571
imp 3532 3572
imp 3521 3573
all 3574
all 3575
all 3576
all 3577
all 3578
all 3579
imp 3486 3580
imp 3450 3581
imp 1899 3582
imp 1953 3583
imp 2008 3584
all 3585
all 3586
all 3587
all 3588
all 3589
all 3590
all 3591
all 3592
all 3593
all 3594
all 3595
all 3596
imp 1827 3570
imp 1712 3598
imp 3532 3599
imp 1803 3600
all 3601
all 3602
all 3603
all 3604
all 3605
all 3606
all 3607
= 1457 1390
imp 3609 89
imp 1455 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 1451 3615
imp 3616 89
imp 1447 3617
imp 3618 89
imp 3619 1841
imp 1803 3620
all 3621
all 3622
all 3623
all 3624
all 3625
all 3626
all 3627
= 127 1
imp 3628 3629
+ 3234 1
hyp
spec 2535 112 3632
spec 3630 3631 3633
imp 3607 3580
all 3635
ind 3607
= 1469 0
= 1 1469
imp 268 3639
imp 1328 3640
imp 2540 2962
imp 1328 3642
imp 2544 3124
imp 2544 3128
imp 3645 89
imp 3644 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 3651 89
imp 3641 3652
imp 3653 89
+ 3557 757
= 280 3655
imp 3656 89
imp 278 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 274 3662
imp 3663 89
imp 270 3664
imp 3665 89
imp 3666 1767
imp 3040 3667
imp 1712 3668
imp 3532 3669
imp 3005 3670
all 3671
all 3672
all 3673
all 3674
all 3675
all 3676
imp 3654 3677
imp 3638 3678
imp 3486 3679
imp 3450 3680
imp 2128 3681
imp 1953 3682
imp 2008 3683
= 2774 2852
imp 3685 89
imp 2772 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 2768 3691
imp 3692 89
imp 2764 3693
imp 3694 89
= 2788 2856
imp 3696 89
imp 2772 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2768 3702
imp 3703 89
imp 2786 3704
imp 3705 89
= 2803 1639
imp 3707 89
imp 2772 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 2768 3713
imp 3714 89
imp 2801 3715
imp 3716 89
* 3403 5
= 1 3718
imp 1445 3719
* 2861 17
= 1 3721
imp 1446 3722
v n20
= 1 3724
imp 269 3725
imp 268 3726
imp 2635 3727
imp 2860 3728
imp 2642 3404
imp 268 3730
imp 2635 3731
imp 2860 3732
imp 2540 2863
imp 2635 3734
imp 2860 3735
imp 2540 2868
imp 2635 3737
imp 2860 3738
imp 3739 89
imp 3736 3740
imp 3741 89
imp 3742 89
imp 3733 3743
imp 3744 89
imp 3745 89
imp 3729 3746
imp 3747 89
imp 3748 89
imp 3723 3749
imp 3750 89
imp 3751 89
imp 3720 3752
imp 3753 89
imp 2851 3754
imp 2839 3755
imp 2827 3756
imp 3717 3757
imp 3706 3758
imp 3695 3759
imp 2762 3760
all 3761
all 3762
all 3763
all 3764
all 3765
all 3766
all 3767
all 3768
* 450 2852
+ 3770 1648
= 2774 3771
imp 3772 89
imp 2772 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 2768 3778
imp 3779 89
imp 2764 3780
imp 3781 89
+ 3451 1416
= 2788 3783
imp 3784 89
imp 2772 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 2768 3790
imp 3791 89
imp 2786 3792
imp 3793 89
imp 3396 3757
imp 3794 3795
imp 3782 3796
imp 2762 3797
all 3798
all 3799
all 3800
all 3801
all 3802
all 3803
all 3804
all 3805
= 1390 0
= 1 1390
imp 269 3808
imp 1446 3809
imp 2642 3639
imp 1446 3811
= 127 51
imp 3813 2963
imp 3813 2966
imp 3815 89
imp 3814 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
imp 3821 89
imp 3810 3822
imp 3823 89
* 450 1648
+ 3825 757
= 280 3826
imp 3827 89
imp 278 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 274 3833
imp 3834 89
imp 270 3835
imp 3836 89
imp 3837 1767
imp 3040 3838
imp 1712 3839
imp 3619 3840
imp 3005 3841
all 3842
all 3843
all 3844
all 3845
all 3846
all 3847
imp 3824 3848
imp 3807 3849
imp 3806 3850
imp 3769 3851
imp 2128 3852
imp 1899 3853
imp 2248 3854
all 3855
= 2774 2861
imp 3857 89
imp 2772 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 2768 3863
imp 3864 89
imp 2764 3865
imp 3866 89
= 2788 2852
imp 3868 89
imp 2772 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 2768 3874
imp 3875 89
imp 2786 3876
imp 3877 89
= 2803 2856
imp 3879 89
imp 2772 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 2768 3885
imp 3886 89
imp 2801 3887
imp 3888 89
* 3724 5
= 1 3890
imp 1445 3891
* 3403 17
= 1 3893
imp 1446 3894
v n21
= 1 3896
imp 269 3897
imp 268 3898
imp 2635 3899
imp 2860 3900
imp 2642 3725
imp 268 3902
imp 2635 3903
imp 2860 3904
imp 2540 3405
imp 2635 3906
imp 2860 3907
imp 2540 3409
imp 2635 3909
imp 2860 3910
imp 3911 89
imp 3908 3912
imp 3913 89
imp 3914 89
imp 3905 3915
imp 3916 89
imp 3917 89
imp 3901 3918
imp 3919 89
imp 3920 89
imp 3895 3921
imp 3922 89
imp 3923 89
imp 3892 3924
imp 3925 89
imp 2851 3926
imp 2839 3927
imp 2827 3928
imp 3889 3929
imp 3878 3930
imp 3867 3931
imp 2762 3932
all 3933
all 3934
all 3935
all 3936
all 3937
all 3938
all 3939
all 3940
* 450 2861
+ 3942 1469
= 2774 3943
imp 3944 89
imp 2772 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 2768 3950
imp 3951 89
imp 2764 3952
imp 3953 89
+ 3770 1416
= 2788 3955
imp 3956 89
imp 2772 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 2768 3962
imp 3963 89
imp 2786 3964
imp 3965 89
imp 3717 3929
imp 3966 3967
imp 3954 3968
imp 2762 3969
all 3970
all 3971
all 3972
all 3973
all 3974
all 3975
all 3976
all 3977
= 1648 0
= 1 1648
imp 269 3980
imp 268 3981
imp 2642 3808
imp 268 3983
imp 269 3639
imp 2540 3985
imp 2642 2962
imp 2540 3987
imp 3988 89
imp 3986 3989
imp 3990 89
imp 3991 89
imp 3984 3992
imp 3993 89
imp 3994 89
imp 3982 3995
imp 3996 89
+ 2925 757
= 280 3998
imp 3999 89
imp 278 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 274 4005
imp 4006 89
imp 270 4007
imp 4008 89
imp 4009 1767
imp 3040 4010
imp 1712 4011
imp 1688 4012
imp 3005 4013
all 4014
all 4015
all 4016
all 4017
all 4018
all 4019
imp 3997 4020
imp 3979 4021
imp 3978 4022
imp 3941 4023
imp 2128 4024
imp 1899 4025
imp 1953 4026
all 4027
all 4028
= 2774 3403
imp 4030 89
imp 2772 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 2768 4036
imp 4037 89
imp 2764 4038
imp 4039 89
= 2788 2861
imp 4041 89
imp 2772 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 2768 4047
imp 4048 89
imp 2786 4049
imp 4050 89
= 2803 2852
imp 4052 89
imp 2772 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 2768 4058
imp 4059 89
imp 2801 4060
imp 4061 89
* 3896 5
= 1 4063
imp 1445 4064
* 3724 17
= 1 4066
imp 1446 4067
v n22
= 1 4069
imp 269 4070
imp 268 4071
imp 2635 4072
imp 2860 4073
imp 2642 3897
imp 268 4075
imp 2635 4076
imp 2860 4077
imp 2540 3726
imp 2635 4079
imp 2860 4080
imp 2540 3730
imp 2635 4082
imp 2860 4083
imp 4084 89
imp 4081 4085
imp 4086 89
imp 4087 89
imp 4078 4088
imp 4089 89
imp 4090 89
imp 4074 4091
imp 4092 89
imp 4093 89
imp 4068 4094
imp 4095 89
imp 4096 89
imp 4065 4097
imp 4098 89
imp 2851 4099
imp 2839 4100
imp 2827 4101
imp 4062 4102
imp 4051 4103
imp 4040 4104
imp 2762 4105
all 4106
all 4107
all 4108
all 4109
all 4110
all 4111
all 4112
all 4113
* 450 3403
+ 4115 1469
= 2774 4116
imp 4117 89
imp 2772 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 2768 4123
imp 4124 89
imp 2764 4125
imp 4126 89
+ 3942 1416
= 2788 4128
imp 4129 89
imp 2772 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 2768 4135
imp 4136 89
imp 2786 4137
imp 4138 89
imp 2948 4102
imp 4139 4140
imp 4127 4141
imp 2762 4142
all 4143
all 4144
all 4145
all 4146
all 4147
all 4148
all 4149
all 4150
= 2789 0
= 1 2789
imp 269 4153
imp 268 4154
imp 2642 3980
imp 268 4156
imp 2540 3809
imp 2540 3811
imp 4159 89
imp 4158 4160
imp 4161 89
imp 4162 89
imp 4157 4163
imp 4164 89
imp 4165 89
imp 4155 4166
imp 4167 89
+ 2912 757
= 280 4169
imp 4170 89
imp 278 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 274 4176
imp 4177 89
imp 270 4178
imp 4179 89
imp 4180 1767
imp 3040 4181
imp 1712 4182
imp 3016 4183
imp 3005 4184
all 4185
all 4186
all 4187
all 4188
all 4189
all 4190
imp 4168 4191
imp 4152 4192
imp 4151 4193
imp 4114 4194
imp 2128 4195
imp 1899 4196
imp 1953 4197
all 4198
all 4199
all 4200
= 2774 3724
imp 4202 89
imp 2772 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 2768 4208
imp 4209 89
imp 2764 4210
imp 4211 89
= 2788 3403
imp 4213 89
imp 2772 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 2768 4219
imp 4220 89
imp 2786 4221
imp 4222 89
* 4069 5
= 1 4224
imp 1445 4225
* 3896 17
= 1 4227
imp 1446 4228
v n23
= 1 4230
imp 269 4231
imp 268 4232
imp 2635 4233
imp 2860 4234
imp 2642 4070
imp 268 4236
imp 2635 4237
imp 2860 4238
imp 2540 3898
imp 2635 4240
imp 2860 4241
imp 2540 3902
imp 2635 4243
imp 2860 4244
imp 4245 89
imp 4242 4246
imp 4247 89
imp 4248 89
imp 4239 4249
imp 4250 89
imp 4251 89
imp 4235 4252
imp 4253 89
imp 4254 89
imp 4229 4255
imp 4256 89
imp 4257 89
imp 4226 4258
imp 4259 89
imp 2851 4260
imp 2839 4261
imp 2827 4262
imp 2814 4263
imp 4223 4264
imp 4212 4265
imp 2762 4266
all 4267
all 4268
all 4269
all 4270
all 4271
all 4272
all 4273
all 4274
* 450 3724
+ 4276 1469
= 2774 4277
imp 4278 89
imp 2772 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 2768 4284
imp 4285 89
imp 2764 4286
imp 4287 89
+ 4115 1416
= 2788 4289
imp 4290 89
imp 2772 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 2768 4296
imp 4297 89
imp 2786 4298
imp 4299 89
imp 2948 4263
imp 4300 4301
imp 4288 4302
imp 2762 4303
all 4304
all 4305
all 4306
all 4307
all 4308
all 4309
all 4310
all 4311
= 1639 0
imp 269 2877
imp 268 4314
imp 2642 4153
imp 268 4316
imp 2540 3981
imp 2540 3983
imp 4319 89
imp 4318 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 4315 4326
imp 4327 89
imp 4328 3064
imp 4313 4329
imp 4312 4330
imp 4275 4331
imp 2128 4332
imp 1899 4333
imp 1953 4334
all 4335
all 4336
all 4337
all 4338
= 2774 3896
imp 4340 89
imp 2772 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 2768 4346
imp 4347 89
imp 2764 4348
imp 4349 89
* 4230 5
= 1 4351
imp 1445 4352
* 4069 17
= 1 4354
imp 1446 4355
v n24
= 1 4357
imp 269 4358
imp 268 4359
imp 2635 4360
imp 2860 4361
imp 2642 4231
imp 268 4363
imp 2635 4364
imp 2860 4365
imp 2540 4071
imp 2635 4367
imp 2860 4368
imp 2540 4075
imp 2635 4370
imp 2860 4371
imp 4372 89
imp 4369 4373
imp 4374 89
imp 4375 89
imp 4366 4376
imp 4377 89
imp 4378 89
imp 4362 4379
imp 4380 89
imp 4381 89
imp 4356 4382
imp 4383 89
imp 4384 89
imp 4353 4385
imp 4386 89
imp 2851 4387
imp 2839 4388
imp 2827 4389
imp 2814 4390
imp 2800 4391
imp 4350 4392
imp 2762 4393
all 4394
all 4395
all 4396
all 4397
all 4398
all 4399
all 4400
all 4401
* 450 3896
+ 4403 1469
= 2774 4404
imp 4405 89
imp 2772 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 2768 4411
imp 4412 89
imp 2764 4413
imp 4414 89
imp 2948 4390
imp 2937 4416
imp 4415 4417
imp 2762 4418
all 4419
all 4420
all 4421
all 4422
all 4423
all 4424
all 4425
all 4426
= 2856 0
imp 268 2873
imp 268 2878
imp 2540 4154
imp 2540 4156
imp 4432 89
imp 4431 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 4438 89
imp 4429 4439
imp 4440 89
imp 4441 3064
imp 4428 4442
imp 4427 4443
imp 4402 4444
imp 2128 4445
imp 1899 4446
imp 1953 4447
all 4448
all 4449
all 4450
all 4451
all 4452
* 4357 5
= 1 4454
imp 1445 4455
* 4230 17
= 1 4457
imp 1446 4458
v n25
= 1 4460
imp 269 4461
imp 268 4462
imp 2635 4463
imp 2860 4464
imp 2642 4358
imp 268 4466
imp 2635 4467
imp 2860 4468
imp 2540 4232
imp 2635 4470
imp 2860 4471
imp 2540 4236
imp 2635 4473
imp 2860 4474
imp 4475 89
imp 4472 4476
imp 4477 89
imp 4478 89
imp 4469 4479
imp 4480 89
imp 4481 89
imp 4465 4482
imp 4483 89
imp 4484 89
imp 4459 4485
imp 4486 89
imp 4487 89
imp 4456 4488
imp 4489 89
imp 2851 4490
imp 2839 4491
imp 2827 4492
imp 2814 4493
imp 2800 4494
imp 2785 4495
imp 2762 4496
all 4497
all 4498
all 4499
all 4500
all 4501
all 4502
all 4503
all 4504
imp 2948 4493
imp 2937 4506
imp 2924 4507
imp 2762 4508
all 4509
all 4510
all 4511
all 4512
all 4513
all 4514
all 4515
all 4516
= 2852 0
imp 268 3413
imp 268 3417
imp 2540 4314
imp 2540 4316
imp 4522 89
imp 4521 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 89
imp 4519 4529
imp 4530 89
imp 4531 3064
imp 4518 4532
imp 4517 4533
imp 4505 4534
imp 2128 4535
imp 1899 4536
imp 1953 4537
all 4538
all 4539
all 4540
all 4541
all 4542
all 4543
* 4460 5
= 1 4545
imp 1445 4546
* 4357 17
= 1 4548
imp 1446 4549
v n26
= 1 4551
imp 269 4552
imp 268 4553
imp 2635 4554
imp 2860 4555
imp 2642 4461
imp 268 4557
imp 2635 4558
imp 2860 4559
imp 2540 4359
imp 2635 4561
imp 2860 4562
imp 4563 2882
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
imp 4556 4569
imp 4570 89
imp 4571 89
imp 4550 4572
imp 4573 89
imp 4574 89
imp 4547 4575
imp 4576 89
imp 2851 4577
imp 2839 4578
imp 2827 4579
imp 2814 4580
imp 2800 4581
imp 2785 4582
imp 2762 4583
all 4584
all 4585
all 4586
all 4587
all 4588
all 4589
all 4590
all 4591
imp 2948 4580
imp 2937 4593
imp 2924 4594
imp 2762 4595
all 4596
all 4597
all 4598
all 4599
all 4600
all 4601
all 4602
all 4603
= 2861 0
imp 2874 2970
imp 4606 89
imp 4607 89
imp 2869 4608
imp 4609 89
imp 4610 89
imp 2864 4611
imp 4612 89
imp 4613 3064
imp 4605 4614
imp 4604 4615
imp 4592 4616
imp 2128 4617
imp 1899 4618
imp 1953 4619
all 4620
all 4621
all 4622
all 4623
all 4624
all 4625
all 4626
* 4551 5
= 1 4628
imp 1445 4629
v n27
= 1 4631
imp 269 4632
imp 268 4633
imp 2635 4634
imp 2860 4635
imp 2642 4552
imp 268 4637
imp 2635 4638
imp 2860 4639
imp 4640 2885
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 89
imp 2859 4646
imp 4647 89
imp 4648 89
imp 4630 4649
imp 4650 89
imp 2851 4651
imp 2839 4652
imp 2827 4653
imp 2814 4654
imp 2800 4655
imp 2785 4656
imp 2762 4657
all 4658
all 4659
all 4660
all 4661
all 4662
all 4663
all 4664
all 4665
imp 2948 4654
imp 2937 4667
imp 2924 4668
imp 2762 4669
all 4670
all 4671
all 4672
all 4673
all 4674
all 4675
all 4676
all 4677
= 3403 0
imp 3410 2973
imp 4680 89
imp 4681 89
imp 3406 4682
imp 4683 89
imp 4684 3064
imp 4679 4685
imp 4678 4686
imp 4666 4687
imp 2128 4688
imp 1899 4689
imp 1953 4690
all 4691
all 4692
all 4693
all 4694
all 4695
all 4696
all 4697
all 4698
v n28
= 1 4700
imp 269 4701
imp 268 4702
imp 2635 4703
imp 2860 4704
imp 4705 2888
imp 4706 89
imp 4707 89
imp 2859 4708
imp 4709 89
imp 4710 89
imp 2855 4711
imp 4712 89
imp 2851 4713
imp 2839 4714
imp 2827 4715
imp 2814 4716
imp 2800 4717
imp 2785 4718
imp 2762 4719
all 4720
all 4721
all 4722
all 4723
all 4724
all 4725
all 4726
all 4727
imp 2948 4716
imp 2937 4729
imp 2924 4730
imp 2762 4731
all 4732
all 4733
all 4734
all 4735
all 4736
all 4737
all 4738
all 4739
= 3724 0
imp 3727 2976
imp 4742 89
imp 4743 3064
imp 4741 4744
imp 4740 4745
imp 4728 4746
imp 2128 4747
imp 1899 4748
imp 1953 4749
all 4750
all 4751
all 4752
all 4753
all 4754
all 4755
all 4756
all 4757
all 4758
spec 3081 1416 3632
spec 4759 935 4760
spec 4699 902 4761
spec 4627 757 4762
spec 4544 750 4763
spec 4453 359 4764
spec 4339 127 4765
spec 4201 112 4766
spec 4029 17 4767
spec 3856 5 4768
spec 3684 1 4769
mp 1953 4770 3632
mp 1899 4771 3632
mp 2128 4772 3632
mp 2911 4773 3632
mp 2960 4774 3632
mp 2961 4775 3632
mp 2978 4776 3632
mp 3064 3637 4777
= 2788 3452
imp 4779 89
imp 2772 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 2768 4785
imp 4786 89
imp 2786 4787
imp 4788 89
imp 4789 3795
imp 3782 4790
imp 2762 4791
all 4792
all 4793
all 4794
all 4795
all 4796
all 4797
all 4798
all 4799
+ 3825 935
= 280 4801
imp 4802 89
imp 278 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 274 4808
imp 4809 89
imp 270 4810
imp 4811 89
imp 4812 1767
imp 3556 4813
imp 1712 4814
imp 3619 4815
imp 3521 4816
all 4817
all 4818
all 4819
all 4820
all 4821
all 4822
imp 4800 4823
imp 3769 4824
imp 1953 4825
imp 2008 4826
imp 2248 4827
+ 750 1
= 4829 51
imp 4830 89
all 4831
imp 4832 89
+ 3942 2789
= 2774 4834
imp 4835 89
imp 2772 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 2768 4841
imp 4842 89
imp 2764 4843
imp 4844 89
= 2788 3771
imp 4846 89
imp 2772 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 2768 4852
imp 4853 89
imp 2786 4854
imp 4855 89
imp 4856 3967
imp 4845 4857
imp 2762 4858
all 4859
all 4860
all 4861
all 4862
all 4863
all 4864
all 4865
all 4866
+ 2925 902
= 280 4868
imp 4869 89
imp 278 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 274 4875
imp 4876 89
imp 270 4877
imp 4878 89
imp 4879 1767
imp 3556 4880
imp 1712 4881
imp 1688 4882
imp 3521 4883
all 4884
all 4885
all 4886
all 4887
all 4888
all 4889
imp 4867 4890
imp 3941 4891
imp 1899 4892
imp 2248 4893
imp 4833 4894
all 4895
+ 757 1
= 4897 51
imp 4898 89
all 4899
imp 4900 89
+ 4115 1639
= 2774 4902
imp 4903 89
imp 2772 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 2768 4909
imp 4910 89
imp 2764 4911
imp 4912 89
= 2788 3943
imp 4914 89
imp 2772 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 2768 4920
imp 4921 89
imp 2786 4922
imp 4923 89
imp 3889 4102
imp 4924 4925
imp 4913 4926
imp 2762 4927
all 4928
all 4929
all 4930
all 4931
all 4932
all 4933
all 4934
all 4935
= 1457 2789
imp 4937 89
imp 1455 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 1451 4943
imp 4944 89
imp 1447 4945
imp 4946 89
+ 2912 902
= 280 4948
imp 4949 89
imp 278 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 274 4955
imp 4956 89
imp 270 4957
imp 4958 89
imp 4959 1767
imp 3556 4960
imp 1712 4961
imp 4947 4962
imp 3521 4963
all 4964
all 4965
all 4966
all 4967
all 4968
all 4969
imp 4936 4970
imp 4114 4971
imp 1899 4972
imp 1953 4973
imp 4901 4974
all 4975
all 4976
= 2803 2861
imp 4978 89
imp 2772 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 2768 4984
imp 4985 89
imp 2801 4986
imp 4987 89
imp 4988 4263
imp 4223 4989
imp 4212 4990
imp 2762 4991
all 4992
all 4993
all 4994
all 4995
all 4996
all 4997
all 4998
all 4999
+ 4276 1390
= 2774 5001
imp 5002 89
imp 2772 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 2768 5008
imp 5009 89
imp 2764 5010
imp 5011 89
= 2788 4116
imp 5013 89
imp 2772 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 2768 5019
imp 5020 89
imp 2786 5021
imp 5022 89
imp 4062 4263
imp 5023 5024
imp 5012 5025
imp 2762 5026
all 5027
all 5028
all 5029
all 5030
all 5031
all 5032
all 5033
all 5034
= 1457 1639
imp 5036 89
imp 1455 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 1451 5042
imp 5043 89
imp 1447 5044
imp 5045 89
+ 3451 902
= 280 5047
imp 5048 89
imp 278 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 274 5054
imp 5055 89
imp 270 5056
imp 5057 89
imp 5058 1767
imp 3556 5059
imp 1712 5060
imp 5046 5061
imp 3521 5062
all 5063
all 5064
all 5065
all 5066
all 5067
all 5068
imp 5035 5069
imp 5000 5070
imp 1899 5071
imp 1953 5072
imp 2008 5073
all 5074
all 5075
all 5076
= 2788 3724
imp 5078 89
imp 2772 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 2768 5084
imp 5085 89
imp 2786 5086
imp 5087 89
= 2803 3403
imp 5089 89
imp 2772 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 2768 5095
imp 5096 89
imp 2801 5097
imp 5098 89
imp 5099 4390
imp 5088 5100
imp 4350 5101
imp 2762 5102
all 5103
all 5104
all 5105
all 5106
all 5107
all 5108
all 5109
all 5110
+ 4403 1390
= 2774 5112
imp 5113 89
imp 2772 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 2768 5119
imp 5120 89
imp 2764 5121
imp 5122 89
= 2788 4277
imp 5124 89
imp 2772 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 2768 5130
imp 5131 89
imp 2786 5132
imp 5133 89
imp 5134 4391
imp 5123 5135
imp 2762 5136
all 5137
all 5138
all 5139
all 5140
all 5141
all 5142
all 5143
all 5144
+ 3770 902
= 280 5146
imp 5147 89
imp 278 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 274 5153
imp 5154 89
imp 270 5155
imp 5156 89
imp 5157 1767
imp 3556 5158
imp 1712 5159
imp 3532 5160
imp 3521 5161
all 5162
all 5163
all 5164
all 5165
all 5166
all 5167
imp 5145 5168
imp 5111 5169
imp 1899 5170
imp 1953 5171
imp 2008 5172
all 5173
all 5174
all 5175
all 5176
= 2774 4069
imp 5178 89
imp 2772 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 2768 5184
imp 5185 89
imp 2764 5186
imp 5187 89
= 2788 3896
imp 5189 89
imp 2772 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 2768 5195
imp 5196 89
imp 2786 5197
imp 5198 89
imp 3396 4493
imp 5199 5200
imp 5188 5201
imp 2762 5202
all 5203
all 5204
all 5205
all 5206
all 5207
all 5208
all 5209
all 5210
* 450 4069
+ 5212 1390
= 2774 5213
imp 5214 89
imp 2772 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 2768 5220
imp 5221 89
imp 2764 5222
imp 5223 89
= 2788 4404
imp 5225 89
imp 2772 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 2768 5231
imp 5232 89
imp 2786 5233
imp 5234 89
imp 5235 4494
imp 5224 5236
imp 2762 5237
all 5238
all 5239
all 5240
all 5241
all 5242
all 5243
all 5244
all 5245
imp 5246 3580
imp 5211 5247
imp 1899 5248
imp 1953 5249
imp 2008 5250
all 5251
all 5252
all 5253
all 5254
all 5255
= 2774 4230
imp 5257 89
imp 2772 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 2768 5263
imp 5264 89
imp 2764 5265
imp 5266 89
imp 2540 4363
imp 2635 5268
imp 2860 5269
imp 5270 89
imp 4563 5271
imp 5272 89
imp 5273 89
imp 4560 5274
imp 5275 89
imp 5276 89
imp 4556 5277
imp 5278 89
imp 5279 89
imp 4550 5280
imp 5281 89
imp 5282 89
imp 4547 5283
imp 5284 89
imp 2851 5285
imp 2839 5286
imp 2827 5287
imp 3396 5288
imp 3385 5289
imp 5267 5290
imp 2762 5291
all 5292
all 5293
all 5294
all 5295
all 5296
all 5297
all 5298
all 5299
* 450 4230
+ 5301 1390
= 2774 5302
imp 5303 89
imp 2772 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 2768 5309
imp 5310 89
imp 2764 5311
imp 5312 89
imp 2814 5288
imp 3474 5314
imp 5313 5315
imp 2762 5316
all 5317
all 5318
all 5319
all 5320
all 5321
all 5322
all 5323
all 5324
imp 5325 3580
imp 5300 5326
imp 1899 5327
imp 1953 5328
imp 2008 5329
all 5330
all 5331
all 5332
all 5333
all 5334
all 5335
* 4460 17
= 1 5337
imp 1446 5338
imp 2540 4462
imp 2635 5340
imp 2860 5341
imp 2540 4466
imp 2635 5343
imp 2860 5344
imp 5345 89
imp 5342 5346
imp 5347 89
imp 5348 89
imp 4640 5349
imp 5350 89
imp 5351 89
imp 4636 5352
imp 5353 89
imp 5354 89
imp 5339 5355
imp 5356 89
imp 5357 89
imp 4630 5358
imp 5359 89
imp 2851 5360
imp 2839 5361
imp 2827 5362
imp 3396 5363
imp 3385 5364
imp 3374 5365
imp 2762 5366
all 5367
all 5368
all 5369
all 5370
all 5371
all 5372
all 5373
all 5374
imp 2814 5363
imp 3474 5376
imp 3463 5377
imp 2762 5378
all 5379
all 5380
all 5381
all 5382
all 5383
all 5384
all 5385
all 5386
imp 5387 3580
imp 5375 5388
imp 1899 5389
imp 1953 5390
imp 2008 5391
all 5392
all 5393
all 5394
all 5395
all 5396
all 5397
all 5398
* 4631 5
= 1 5400
imp 1445 5401
* 4551 17
= 1 5403
imp 1446 5404
imp 2642 4632
imp 268 5406
imp 2635 5407
imp 2860 5408
imp 2540 4553
imp 2635 5410
imp 2860 5411
imp 5412 3421
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 5417 89
imp 4705 5418
imp 5419 89
imp 5420 89
imp 5405 5421
imp 5422 89
imp 5423 89
imp 5402 5424
imp 5425 89
imp 2851 5426
imp 2839 5427
imp 2827 5428
imp 3396 5429
imp 3385 5430
imp 3374 5431
imp 2762 5432
all 5433
all 5434
all 5435
all 5436
all 5437
all 5438
all 5439
all 5440
imp 2814 5429
imp 3474 5442
imp 3463 5443
imp 2762 5444
all 5445
all 5446
all 5447
all 5448
all 5449
all 5450
all 5451
all 5452
imp 5453 3580
imp 5441 5454
imp 1899 5455
imp 1953 5456
imp 2008 5457
all 5458
all 5459
all 5460
all 5461
all 5462
all 5463
all 5464
all 5465
* 4700 5
= 1 5467
imp 1445 5468
v n29
= 1 5470
imp 269 5471
imp 268 5472
imp 2635 5473
imp 2860 5474
imp 2642 4701
imp 268 5476
imp 2635 5477
imp 2860 5478
imp 5479 3424
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 89
imp 3402 5485
imp 5486 89
imp 5487 89
imp 5469 5488
imp 5489 89
imp 2851 5490
imp 2839 5491
imp 2827 5492
imp 3396 5493
imp 3385 5494
imp 3374 5495
imp 2762 5496
all 5497
all 5498
all 5499
all 5500
all 5501
all 5502
all 5503
all 5504
imp 2814 5493
imp 3474 5506
imp 3463 5507
imp 2762 5508
all 5509
all 5510
all 5511
all 5512
all 5513
all 5514
all 5515
all 5516
imp 5517 3580
imp 5505 5518
imp 1899 5519
imp 1953 5520
imp 2008 5521
all 5522
all 5523
all 5524
all 5525
all 5526
all 5527
all 5528
all 5529
all 5530
v n30
= 1 5532
imp 269 5533
imp 268 5534
imp 2635 5535
imp 2860 5536
imp 5537 3427
imp 5538 89
imp 5539 89
imp 3402 5540
imp 5541 89
imp 5542 89
imp 3399 5543
imp 5544 89
imp 2851 5545
imp 2839 5546
imp 2827 5547
imp 3396 5548
imp 3385 5549
imp 3374 5550
imp 2762 5551
all 5552
all 5553
all 5554
all 5555
all 5556
all 5557
all 5558
all 5559
imp 2814 5548
imp 3474 5561
imp 3463 5562
imp 2762 5563
all 5564
all 5565
all 5566
all 5567
all 5568
all 5569
all 5570
all 5571
imp 5572 3580
imp 5560 5573
imp 1899 5574
imp 1953 5575
imp 2008 5576
all 5577
all 5578
all 5579
all 5580
all 5581
all 5582
all 5583
all 5584
all 5585
all 5586
spec 3596 1469 3632
spec 5587 1416 5588
spec 5531 935 5589
spec 5466 902 5590
spec 5399 757 5591
spec 5336 750 5592
spec 5256 359 5593
spec 5177 127 5594
spec 5077 112 5595
spec 4977 17 5596
spec 4896 5 5597
spec 4828 1 5598
mp 2008 5599 3632
mp 1953 5600 3632
mp 1899 5601 3632
mp 3450 5602 3632
mp 3486 5603 3632
intro 5604
gen 5605
mp 3636 4778 5606
mp 3608 3634 5607
intro 5608
intro 5609
intro 5610
intro 5611
intro 5612
intro 5613
intro 5614
gen 5615
gen 5616
gen 5617
gen 5618
gen 5619
gen 5620
gen 5621
gen 5622
gen 5623
gen 5624
gen 5625
intro 5626
= 380 1419
imp 5628 89
all 5629
imp 5630 89
+ 1424 112
= 17 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 89
imp 1413 5640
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
imp 5651 89
all 5652
imp 2431 89
all 5654
imp 5655 89
spec 1047 450 3632
spec 5656 750 5657
= 127 5
= 254 2856
imp 5660 89
imp 253 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 301 5666
imp 5667 89
imp 297 5668
imp 5669 89
imp 5670 89
all 5671
= 254 2852
imp 5673 89
imp 253 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 301 5679
imp 5680 89
imp 297 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
spec 309 2789 3632
spec 5686 1 5687
= 359 17
= 1070 2856
imp 5690 89
imp 278 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 274 5696
imp 5697 89
imp 1069 5698
imp 5699 89
imp 5700 89
all 5701
spec 5686 5 5687
= 750 112
imp 1328 191
= 396 2856
imp 5706 89
imp 394 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 610 5712
imp 5713 89
imp 5705 5714
imp 5715 89
imp 5716 89
all 5717
spec 5686 17 5687
= 757 127
imp 2851 89
all 5721
imp 269 2569
= 337 359
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 336 5728
imp 5729 89
imp 301 5730
imp 5731 89
imp 5723 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
spec 352 17 3632
spec 5737 450 5738
= 902 359
= 935 750
= 1416 757
= 1469 1
= 169 2861
imp 5744 89
all 5745
imp 5746 89
imp 5747 1410
all 5748
all 5749
s 2856
* 5751 5
s 5752
= 2738 5753
imp 5754 89
all 5755
imp 5756 89
* 1 5753
+ 5758 935
= 17 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5757 5764
imp 5765 89
imp 5766 89
imp 5750 5767
imp 5768 89
imp 5769 89
imp 466 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
= 757 902
imp 1689 5779
= 1415 450
imp 5781 89
all 5782
imp 5783 89
+ 1700 902
= 5785 935
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5784 5790
imp 5791 89
imp 1695 5792
imp 5793 89
imp 5780 5794
imp 5795 89
= 935 0
imp 5797 2593
= 219 1416
imp 5799 89
all 5800
imp 5801 89
= 7 1469
imp 5803 89
all 5804
imp 5805 89
* 1416 935
+ 5807 1
= 5808 4902
imp 5809 89
imp 5806 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5802 5815
imp 5816 89
imp 5798 5817
imp 5818 89
s 2861
= 169 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 1410
all 5825
all 5826
s 1390
+ 5828 1
s 5751
* 5830 5
s 5831
= 5829 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 1390
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
imp 5845 89
imp 5827 5846
imp 5847 89
imp 5848 89
imp 466 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
s 3403
= 169 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 1410
all 5863
all 5864
+ 3254 1
s 2852
s 5867
* 5868 5
s 5869
= 5866 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 1648
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 89
imp 5865 5884
imp 5885 89
imp 5886 89
imp 466 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 2961 5797
= 219 1469
imp 5897 89
all 5898
imp 5899 89
= 7 1390
imp 5901 89
all 5902
imp 5903 89
* 1469 1416
+ 5905 1
+ 4276 2856
= 5906 5907
imp 5908 89
imp 5904 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5900 5914
imp 5915 89
imp 5896 5916
imp 5917 89
= 902 935
imp 1689 5919
= 2738 450
imp 5921 89
all 5922
imp 5923 89
+ 1700 935
= 5925 1416
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 1695 5932
imp 5933 89
imp 5920 5934
imp 5935 89
= 169 3403
imp 5937 89
all 5938
imp 5939 89
imp 5940 1410
all 5941
all 5942
+ 1417 1
* 5867 5
s 5945
= 5944 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 1416
= 17 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
imp 5959 89
imp 5943 5960
imp 5961 89
imp 5962 89
imp 466 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
= 757 0
imp 5972 1446
= 219 902
imp 5974 89
all 5975
imp 5976 89
= 7 935
imp 5978 89
all 5979
imp 5980 89
* 902 359
+ 5982 1
= 5983 3724
imp 5984 89
imp 5981 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5977 5990
imp 5991 89
imp 5973 5992
imp 5993 89
imp 1689 2569
= 1754 359
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 1753 6000
imp 6001 89
imp 1695 6002
imp 6003 89
imp 5995 6004
imp 6005 89
= 902 1
imp 6006 6007
imp 5994 6008
imp 5971 6009
imp 5936 6010
imp 5918 6011
imp 5895 6012
s 3724
= 169 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 1410
all 6019
all 6020
s 2789
+ 6022 1
s 5820
* 6024 5
s 6025
= 6023 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 2789
= 17 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
imp 6039 89
imp 6021 6040
imp 6041 89
imp 6042 89
imp 466 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 3638 2961
= 219 1390
imp 6053 89
all 6054
imp 6055 89
= 7 1648
imp 6057 89
all 6058
imp 6059 89
* 1390 1469
+ 6061 1
+ 4403 2852
= 6062 6063
imp 6064 89
imp 6060 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6056 6070
imp 6071 89
imp 6052 6072
imp 6073 89
= 935 1416
imp 1689 6075
= 5944 450
imp 6077 89
all 6078
imp 6079 89
+ 1700 1416
= 6081 1469
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 1695 6088
imp 6089 89
imp 6076 6090
imp 6091 89
= 169 3724
imp 6093 89
all 6094
imp 6095 89
imp 6096 1410
all 6097
all 6098
+ 3262 1
* 5820 5
s 6101
= 6100 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 1469
= 17 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
imp 6115 89
imp 6099 6116
imp 6117 89
imp 6118 89
imp 466 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 2593 269
= 219 935
imp 6129 89
all 6130
imp 6131 89
= 7 1416
imp 6133 89
all 6134
imp 6135 89
* 935 17
+ 6137 1
= 6138 3896
imp 6139 89
imp 6136 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6132 6145
imp 6146 89
imp 6128 6147
imp 6148 89
= 935 1
imp 1765 6150
imp 6149 6151
imp 6127 6152
imp 6092 6153
imp 6074 6154
imp 6051 6155
all 6156
s 3896
= 169 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 1410
all 6163
all 6164
s 1639
+ 6166 1
s 5858
* 6168 5
s 6169
= 6167 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 1639
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
imp 6183 89
imp 6165 6184
imp 6185 89
imp 6186 89
imp 466 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 3807 3638
= 219 1648
imp 6197 89
all 6198
imp 6199 89
= 7 2789
imp 6201 89
all 6202
imp 6203 89
* 1648 1390
+ 6205 1
+ 5212 2861
= 6206 6207
imp 6208 89
imp 6204 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6200 6214
imp 6215 89
imp 6196 6216
imp 6217 89
= 1416 1469
imp 1689 6219
= 6100 450
imp 6221 89
all 6222
imp 6223 89
+ 1700 1469
= 6225 1390
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 1695 6232
imp 6233 89
imp 6220 6234
imp 6235 89
= 169 3896
imp 6237 89
all 6238
imp 6239 89
imp 6240 1410
all 6241
all 6242
* 5858 5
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
imp 6243 6259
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
= 280 4069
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
= 1416 1
imp 1765 6282
imp 6281 6283
imp 6270 6284
imp 6236 6285
imp 6218 6286
imp 6195 6287
all 6288
all 6289
s 4069
= 169 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 1410
all 6296
all 6297
+ 5751 1
s 6014
* 6300 5
s 6301
= 6299 6302
imp 6303 89
all 6304
imp 6305 89
* 1 6302
+ 6307 2856
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 89
imp 6298 6316
imp 6317 89
imp 6318 89
imp 466 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 3979 3807
= 219 2789
imp 6329 89
all 6330
imp 6331 89
= 7 1639
imp 6333 89
all 6334
imp 6335 89
* 2789 1648
+ 6337 1
+ 5301 3403
= 6338 6339
imp 6340 89
imp 6336 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6332 6346
imp 6347 89
imp 6328 6348
imp 6349 89
= 112 1390
imp 1689 6351
= 1701 1648
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 1699 6357
imp 6358 89
imp 1695 6359
imp 6360 89
imp 6352 6361
imp 6362 89
= 169 4069
imp 6364 89
all 6365
imp 6366 89
imp 6367 1410
all 6368
all 6369
* 6014 5
s 6371
= 1589 6372
imp 6373 89
all 6374
imp 6375 89
* 1 6372
+ 6377 359
= 17 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
imp 6385 89
imp 6370 6386
imp 6387 89
imp 6388 89
imp 466 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
= 280 4230
imp 6398 89
imp 278 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 274 6404
imp 6405 89
imp 270 6406
imp 6407 89
imp 6408 1767
imp 6397 6409
imp 6363 6410
imp 6350 6411
imp 6327 6412
all 6413
all 6414
all 6415
s 4230
= 169 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 1410
all 6422
all 6423
+ 5867 1
s 6158
* 6426 5
s 6427
= 6425 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 2852
= 17 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
imp 6441 89
imp 6424 6442
imp 6443 89
imp 6444 89
imp 466 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 4152 1446
= 219 1639
imp 6455 89
all 6456
imp 6457 89
= 7 2856
imp 6459 89
all 6460
imp 6461 89
* 1639 359
+ 6463 1
* 450 4357
+ 6465 3724
= 6464 6466
imp 6467 89
imp 6462 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6458 6473
imp 6474 89
imp 6454 6475
imp 6476 89
= 169 4230
imp 6478 89
all 6479
imp 6480 89
imp 6481 1410
all 6482
all 6483
* 6158 5
s 6485
= 1589 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 359
= 17 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
imp 6499 89
imp 6484 6500
imp 6501 89
imp 6502 89
imp 466 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
= 280 4357
imp 6512 89
imp 278 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 274 6518
imp 6519 89
imp 270 6520
imp 6521 89
imp 6522 1767
imp 6511 6523
imp 1712 6524
imp 6477 6525
imp 6453 6526
all 6527
all 6528
all 6529
all 6530
s 4357
= 169 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 1410
all 6537
all 6538
s 6291
* 6540 5
s 6541
= 1415 6542
imp 6543 89
all 6544
imp 6545 89
* 1 6542
+ 6547 902
= 17 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
imp 6555 89
imp 6539 6556
imp 6557 89
imp 6558 89
imp 466 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
* 450 4460
+ 6568 3896
= 1457 6569
imp 6570 89
imp 1455 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 1451 6576
imp 6577 89
imp 1447 6578
imp 6579 89
= 169 4357
imp 6581 89
all 6582
imp 6583 89
imp 6584 1410
all 6585
all 6586
* 6291 5
s 6588
= 1589 6589
imp 6590 89
all 6591
imp 6592 89
* 1 6589
+ 6594 359
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6593 6600
imp 6601 89
imp 6602 89
imp 6587 6603
imp 6604 89
imp 6605 89
imp 466 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
= 280 4460
imp 6615 89
imp 278 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 274 6621
imp 6622 89
imp 270 6623
imp 6624 89
imp 6625 1767
imp 6614 6626
imp 1712 6627
imp 6580 6628
imp 6567 6629
all 6630
all 6631
all 6632
all 6633
all 6634
+ 1639 1
= 6636 51
imp 6637 89
all 6638
imp 6639 89
+ 2856 1
= 6641 51
imp 6642 89
all 6643
imp 6644 89
s 4460
= 169 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 1410
all 6651
all 6652
s 6417
* 6654 5
s 6655
= 1415 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 902
= 17 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
imp 6669 89
imp 6653 6670
imp 6671 89
imp 6672 89
imp 466 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
+ 3291 4069
= 1457 6682
imp 6683 89
imp 1455 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 1451 6689
imp 6690 89
imp 1447 6691
imp 6692 89
= 169 4460
imp 6694 89
all 6695
imp 6696 89
imp 6697 1410
all 6698
all 6699
* 6417 5
s 6701
= 1589 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 359
= 17 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
imp 6715 89
imp 6700 6716
imp 6717 89
imp 6718 89
imp 466 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 3349
imp 1712 6728
imp 6693 6729
imp 6681 6730
all 6731
all 6732
all 6733
all 6734
all 6735
all 6736
imp 6645 6737
s 4551
= 169 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 1410
all 6744
all 6745
s 6532
* 6747 5
s 6748
= 1415 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 902
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 89
imp 6746 6763
imp 6764 89
imp 6765 89
imp 466 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
= 169 4551
imp 6775 89
all 6776
imp 6777 89
imp 6778 1410
all 6779
all 6780
* 6532 5
s 6782
= 1589 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 359
= 17 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
imp 6796 89
imp 6781 6797
imp 6798 89
imp 6799 89
imp 466 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 3349
imp 1712 6809
imp 3303 6810
imp 6774 6811
all 6812
all 6813
all 6814
all 6815
all 6816
all 6817
imp 1899 6818
all 6819
spec 3362 1648 3632
spec 6820 2789 6821
spec 6738 2861 6822
mp 6640 6823 3632
spec 6635 935 6824
spec 6531 902 6825
spec 6416 757 6826
spec 6290 750 6827
spec 6157 112 6828
spec 6013 1 6829
mp 5857 6830 3632
mp 5819 6831 3632
mp 5796 6832 3632
mp 5778 6833 3632
mp 5099 6834 3632
mp 2851 6835 3632
refl 757
law 6837
subst 2637 757 1 6836 6838
= 1416 4351
imp 1445 6840
= 1416 4354
imp 1446 6842
= 1416 4357
imp 269 6844
imp 268 6845
imp 2635 6846
imp 2860 6847
= 1416 4230
imp 2642 6849
imp 268 6850
imp 2635 6851
imp 2860 6852
= 1416 4069
imp 269 6854
imp 2540 6855
imp 2635 6856
imp 2860 6857
= 1416 3896
imp 2642 6859
imp 2540 6860
imp 2635 6861
imp 2860 6862
imp 6863 89
imp 6858 6864
imp 6865 89
imp 6866 89
imp 6853 6867
imp 6868 89
imp 6869 89
imp 6848 6870
imp 6871 89
imp 6872 89
imp 6843 6873
imp 6874 89
imp 6875 89
imp 6841 6876
imp 6877 89
= 1469 4548
imp 2763 6879
* 4230 112
= 1469 6881
imp 1445 6882
imp 2763 89
= 1469 4460
imp 268 6885
imp 1328 6886
imp 2860 6887
imp 6884 6888
= 1469 4357
imp 2540 6890
imp 1328 6891
imp 2860 6892
imp 6884 6893
= 1469 4230
imp 268 6895
imp 2544 6896
imp 2860 6897
imp 6884 6898
= 1469 4069
imp 2540 6900
imp 2544 6901
imp 2860 6902
imp 6884 6903
imp 6904 89
imp 6899 6905
imp 6906 89
imp 6907 89
imp 6894 6908
imp 6909 89
imp 6910 89
imp 6889 6911
imp 6912 89
imp 6913 89
imp 6883 6914
imp 6915 89
imp 6916 89
imp 6880 6917
imp 6918 89
imp 2763 4549
= 1 6881
imp 1445 6921
imp 268 4461
imp 1328 6923
imp 2860 6924
imp 6884 6925
imp 2540 4358
imp 1328 6927
imp 2860 6928
imp 6884 6929
imp 268 4231
imp 2544 6931
imp 2860 6932
imp 6884 6933
imp 2540 4070
imp 2544 6935
imp 2860 6936
imp 6884 6937
imp 6938 89
imp 6934 6939
imp 6940 89
imp 6941 89
imp 6930 6942
imp 6943 89
imp 6944 89
imp 6926 6945
imp 6946 89
imp 6947 89
imp 6922 6948
imp 6949 89
imp 6950 89
imp 6920 6951
imp 6952 89
imp 6953 5743
imp 6919 6954
imp 1953 6955
imp 2008 6956
* 4460 112
= 5 6958
imp 5972 6959
* 4357 127
= 5 6961
imp 2763 6962
imp 5972 89
= 5 4551
imp 1328 6965
imp 1446 6966
imp 6884 6967
imp 6964 6968
= 5 4460
imp 2544 6970
imp 1446 6971
imp 6884 6972
imp 6964 6973
= 5 4357
imp 1328 6975
imp 3813 6976
imp 6884 6977
imp 6964 6978
= 5 4230
imp 2544 6980
imp 3813 6981
imp 6884 6982
imp 6964 6983
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6987 89
imp 6974 6988
imp 6989 89
imp 6990 89
imp 6969 6991
imp 6992 89
imp 6993 89
imp 6963 6994
imp 6995 89
imp 6996 89
imp 6960 6997
imp 6998 89
= 1 6958
imp 5972 7000
= 1 6961
imp 2763 7002
imp 1328 4552
imp 1446 7004
imp 6884 7005
imp 6964 7006
imp 2544 4461
imp 1446 7008
imp 6884 7009
imp 6964 7010
imp 1328 4358
imp 3813 7012
imp 6884 7013
imp 6964 7014
imp 2544 4231
imp 3813 7016
imp 6884 7017
imp 6964 7018
imp 7019 89
imp 7015 7020
imp 7021 89
imp 7022 89
imp 7011 7023
imp 7024 89
imp 7025 89
imp 7007 7026
imp 7027 89
imp 7028 89
imp 7003 7029
imp 7030 89
imp 7031 89
imp 7001 7032
imp 7033 89
imp 7034 104
imp 6999 7035
imp 2008 7036
imp 2248 7037
all 7038
= 5 5403
imp 2593 7040
* 4460 359
= 5 7042
imp 5972 7043
imp 2593 89
= 5 4631
imp 268 7046
imp 1445 7047
imp 6964 7048
imp 7045 7049
imp 2540 6965
imp 1445 7051
imp 6964 7052
imp 7045 7053
= 359 51
imp 268 6970
imp 7055 7056
imp 6964 7057
imp 7045 7058
imp 2540 6975
imp 7055 7060
imp 6964 7061
imp 7045 7062
imp 7063 89
imp 7059 7064
imp 7065 89
imp 7066 89
imp 7054 7067
imp 7068 89
imp 7069 89
imp 7050 7070
imp 7071 89
imp 7072 89
imp 7044 7073
imp 7074 89
imp 7075 89
imp 7041 7076
imp 7077 89
imp 2593 5404
= 1 7042
imp 5972 7080
imp 268 4632
imp 1445 7082
imp 6964 7083
imp 7045 7084
imp 2540 4552
imp 1445 7086
imp 6964 7087
imp 7045 7088
imp 7055 6923
imp 6964 7090
imp 7045 7091
imp 7055 6927
imp 6964 7093
imp 7045 7094
imp 7095 89
imp 7092 7096
imp 7097 89
imp 7098 89
imp 7089 7099
imp 7100 89
imp 7101 89
imp 7085 7102
imp 7103 89
imp 7104 89
imp 7081 7105
imp 7106 89
imp 7107 89
imp 7079 7108
imp 7109 89
imp 7110 104
imp 7078 7111
imp 1953 7112
imp 4833 7113
all 7114
all 7115
* 4631 17
= 5 7117
imp 5797 7118
* 4551 112
= 5 7120
imp 2593 7121
imp 5797 89
= 5 4700
imp 268 7124
imp 1328 7125
imp 7045 7126
imp 7123 7127
imp 2540 7046
imp 1328 7129
imp 7045 7130
imp 7123 7131
imp 268 6965
imp 2544 7133
imp 7045 7134
imp 7123 7135
imp 2540 6970
imp 2544 7137
imp 7045 7138
imp 7123 7139
imp 7140 89
imp 7136 7141
imp 7142 89
imp 7143 89
imp 7132 7144
imp 7145 89
imp 7146 89
imp 7128 7147
imp 7148 89
imp 7149 89
imp 7122 7150
imp 7151 89
imp 7152 89
imp 7119 7153
imp 7154 89
= 1 7117
imp 5797 7156
= 1 7120
imp 2593 7158
imp 268 4701
imp 1328 7160
imp 7045 7161
imp 7123 7162
imp 2540 4632
imp 1328 7164
imp 7045 7165
imp 7123 7166
imp 268 4552
imp 2544 7168
imp 7045 7169
imp 7123 7170
imp 2540 4461
imp 2544 7172
imp 7045 7173
imp 7123 7174
imp 7175 89
imp 7171 7176
imp 7177 89
imp 7178 89
imp 7167 7179
imp 7180 89
imp 7181 89
imp 7163 7182
imp 7183 89
imp 7184 89
imp 7159 7185
imp 7186 89
imp 7187 89
imp 7157 7188
imp 7189 89
imp 7190 104
imp 7155 7191
imp 1953 7192
imp 2008 7193
all 7194
all 7195
all 7196
* 4700 17
= 5 7198
imp 2961 7199
* 4631 112
= 5 7201
imp 1446 7202
imp 2961 89
= 5 5470
imp 268 7205
imp 1328 7206
imp 2635 7207
imp 7204 7208
imp 2540 7124
imp 1328 7210
imp 2635 7211
imp 7204 7212
imp 2544 7047
imp 2635 7214
imp 7204 7215
imp 2544 7051
imp 2635 7217
imp 7204 7218
imp 7219 89
imp 7216 7220
imp 7221 89
imp 7222 89
imp 7213 7223
imp 7224 89
imp 7225 89
imp 7209 7226
imp 7227 89
imp 7228 89
imp 7203 7229
imp 7230 89
imp 7231 89
imp 7200 7232
imp 7233 89
= 1 7198
imp 2961 7235
= 1 7201
imp 1446 7237
imp 268 5471
imp 1328 7239
imp 2635 7240
imp 7204 7241
imp 2540 4701
imp 1328 7243
imp 2635 7244
imp 7204 7245
imp 2544 7082
imp 2635 7247
imp 7204 7248
imp 2544 7086
imp 2635 7250
imp 7204 7251
imp 7252 89
imp 7249 7253
imp 7254 89
imp 7255 89
imp 7246 7256
imp 7257 89
imp 7258 89
imp 7242 7259
imp 7260 89
imp 7261 89
imp 7238 7262
imp 7263 89
imp 7264 89
imp 7236 7265
imp 7266 89
imp 7267 104
imp 7234 7268
imp 1953 7269
imp 2008 7270
all 7271
all 7272
all 7273
all 7274
* 5470 17
= 5 7276
imp 1445 7277
* 4700 112
= 5 7279
imp 1446 7280
= 5 5532
imp 268 7282
imp 1328 7283
imp 2635 7284
imp 2860 7285
imp 2540 7205
imp 1328 7287
imp 2635 7288
imp 2860 7289
imp 2544 7125
imp 2635 7291
imp 2860 7292
imp 2544 7129
imp 2635 7294
imp 2860 7295
imp 7296 89
imp 7293 7297
imp 7298 89
imp 7299 89
imp 7290 7300
imp 7301 89
imp 7302 89
imp 7286 7303
imp 7304 89
imp 7305 89
imp 7281 7306
imp 7307 89
imp 7308 89
imp 7278 7309
imp 7310 89
= 1 7276
imp 1445 7312
= 1 7279
imp 1446 7314
imp 268 5533
imp 1328 7316
imp 2635 7317
imp 2860 7318
imp 2540 5471
imp 1328 7320
imp 2635 7321
imp 2860 7322
imp 2544 7160
imp 2635 7324
imp 2860 7325
imp 2544 7164
imp 2635 7327
imp 2860 7328
imp 7329 89
imp 7326 7330
imp 7331 89
imp 7332 89
imp 7323 7333
imp 7334 89
imp 7335 89
imp 7319 7336
imp 7337 89
imp 7338 89
imp 7315 7339
imp 7340 89
imp 7341 89
imp 7313 7342
imp 7343 89
imp 7344 104
imp 7311 7345
imp 1953 7346
imp 2008 7347
all 7348
all 7349
all 7350
all 7351
all 7352
* 5532 17
= 5 7354
imp 1445 7355
* 5470 112
= 5 7357
imp 1446 7358
v n31
= 5 7360
imp 268 7361
imp 1328 7362
imp 2635 7363
imp 2860 7364
imp 2540 7282
imp 1328 7366
imp 2635 7367
imp 2860 7368
imp 2544 7206
imp 2635 7370
imp 2860 7371
imp 7372 3105
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7377 89
imp 7365 7378
imp 7379 89
imp 7380 89
imp 7359 7381
imp 7382 89
imp 7383 89
imp 7356 7384
imp 7385 89
= 1 7354
imp 1445 7387
= 1 7357
imp 1446 7389
= 1 7360
imp 268 7391
imp 1328 7392
imp 2635 7393
imp 2860 7394
imp 2540 5533
imp 1328 7396
imp 2635 7397
imp 2860 7398
imp 2544 7239
imp 2635 7400
imp 2860 7401
imp 7402 3138
imp 7403 89
imp 7404 89
imp 7399 7405
imp 7406 89
imp 7407 89
imp 7395 7408
imp 7409 89
imp 7410 89
imp 7390 7411
imp 7412 89
imp 7413 89
imp 7388 7414
imp 7415 89
imp 7416 104
imp 7386 7417
imp 1953 7418
imp 2008 7419
all 7420
all 7421
all 7422
all 7423
all 7424
all 7425
* 7360 17
= 5 7427
imp 1445 7428
v n32
= 5 7430
imp 268 7431
imp 1328 7432
imp 2635 7433
imp 2860 7434
imp 2540 7361
imp 1328 7436
imp 2635 7437
imp 2860 7438
imp 7439 3108
imp 7440 89
imp 7441 89
imp 7435 7442
imp 7443 89
imp 7444 89
imp 3088 7445
imp 7446 89
imp 7447 89
imp 7429 7448
imp 7449 89
= 1 7427
imp 1445 7451
= 1 7430
imp 268 7453
imp 1328 7454
imp 2635 7455
imp 2860 7456
imp 2540 7391
imp 1328 7458
imp 2635 7459
imp 2860 7460
imp 7461 3141
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
imp 7466 89
imp 3123 7467
imp 7468 89
imp 7469 89
imp 7452 7470
imp 7471 89
imp 7472 104
imp 7450 7473
imp 1953 7474
imp 2008 7475
all 7476
all 7477
all 7478
all 7479
all 7480
all 7481
all 7482
v n33
= 5 7484
imp 268 7485
imp 1328 7486
imp 2635 7487
imp 2860 7488
imp 7489 3111
imp 7490 89
imp 7491 89
imp 3088 7492
imp 7493 89
imp 7494 89
imp 3085 7495
imp 7496 89
= 1 7484
imp 268 7498
imp 1328 7499
imp 2635 7500
imp 2860 7501
imp 7502 3144
imp 7503 89
imp 7504 89
imp 3123 7505
imp 7506 89
imp 7507 89
imp 3121 7508
imp 7509 89
imp 7510 104
imp 7497 7511
imp 1953 7512
imp 2008 7513
all 7514
all 7515
all 7516
all 7517
all 7518
all 7519
all 7520
all 7521
spec 3165 4357 3632
spec 7522 4230 7523
spec 7483 4069 7524
spec 7426 3896 7525
spec 7353 359 7526
spec 7275 127 7527
spec 7197 17 7528
spec 7116 5 7529
spec 7039 1416 7530
spec 6957 1 7531
= 358 6
imp 7533 89
all 7534
imp 7535 89
imp 7536 848
spec 217 17 3632
spec 7537 51 7538
mp 2824 3632 3632
intro 7540
intro 7541
mp 2826 3632 7542
intro 7543
dne 7544
spec 229 51 3632
mp 1695 7545 7546
mp 2599 3632 3632
intro 7548
intro 7549
mp 2822 7547 7550
intro 7551
dne 7552
mp 2599 7539 7553
mp 1953 7532 7554
= 380 6
imp 7556 89
all 7557
imp 7558 89
imp 7559 121
spec 217 5 3632
spec 7560 51 7561
mp 2836 3632 3632
intro 7563
intro 7564
mp 2838 3632 7565
intro 7566
dne 7567
mp 1695 7568 7546
mp 2616 3632 3632
intro 7570
intro 7571
mp 2834 7569 7572
intro 7573
dne 7574
mp 2616 7562 7575
mp 1899 7555 7576
= 6206 2861
imp 7578 89
imp 6204 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 6200 7584
imp 7585 89
imp 6196 7586
imp 7587 89
imp 3807 1446
* 1648 359
+ 7590 1
= 7591 5907
imp 7592 89
imp 6204 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 6200 7598
imp 7599 89
imp 7589 7600
imp 7601 89
imp 3807 1445
* 1648 750
+ 7604 1
= 7605 6063
imp 7606 89
imp 6204 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 6200 7612
imp 7613 89
imp 7603 7614
imp 7615 89
= 6167 5832
imp 7617 89
all 7618
imp 7619 89
+ 5837 1639
= 17 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7620 7626
imp 7627 89
imp 7628 89
imp 5827 7629
imp 7630 89
imp 7631 89
imp 466 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
= 6299 5870
imp 7641 89
all 7642
imp 7643 89
+ 5875 2856
= 17 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7644 7650
imp 7651 89
imp 7652 89
imp 5865 7653
imp 7654 89
imp 7655 89
imp 466 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 3979 2763
* 2789 757
+ 7666 1
= 7667 6207
imp 7668 89
imp 6336 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 6332 7674
imp 7675 89
imp 7665 7676
imp 7677 89
imp 3979 1445
* 2789 750
+ 7680 1
= 7681 6063
imp 7682 89
imp 6336 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 6332 7688
imp 7689 89
imp 7679 7690
imp 7691 89
= 6338 3403
imp 7693 89
imp 6336 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 6332 7699
imp 7700 89
imp 6328 7701
imp 7702 89
= 112 750
imp 1689 7704
= 1701 757
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 1699 7710
imp 7711 89
imp 1695 7712
imp 7713 89
imp 7705 7714
imp 7715 89
imp 1689 3808
= 1754 1648
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 1753 7722
imp 7723 89
imp 1695 7724
imp 7725 89
imp 7717 7726
imp 7727 89
imp 7728 6953
imp 2827 7729
imp 7716 7730
imp 7703 7731
imp 7692 7732
imp 7678 7733
imp 7664 7734
= 6425 6026
imp 7736 89
all 7737
imp 7738 89
+ 6031 2852
= 17 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
imp 7747 89
imp 6021 7748
imp 7749 89
imp 7750 89
imp 466 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 4152 5972
* 1639 902
+ 7761 1
= 7762 6339
imp 7763 89
imp 6462 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 6458 7769
imp 7770 89
imp 7760 7771
imp 7772 89
imp 4152 2763
* 1639 757
+ 7775 1
= 7776 6207
imp 7777 89
imp 6462 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 6458 7783
imp 7784 89
imp 7774 7785
imp 7786 89
imp 4152 3979
* 1639 2789
+ 7789 1
= 7790 3724
imp 7791 89
imp 6462 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 6458 7797
imp 7798 89
imp 7788 7799
imp 7800 89
= 127 757
imp 1689 7802
= 1589 450
imp 7804 89
all 7805
imp 7806 89
+ 1700 359
= 7808 902
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7807 7813
imp 7814 89
imp 1695 7815
imp 7816 89
imp 7803 7817
imp 7818 89
imp 1689 2541
= 2617 757
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 2616 7825
imp 7826 89
imp 1695 7827
imp 7828 89
imp 7820 7829
imp 7830 89
imp 1689 3980
= 1754 2789
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 1753 7837
imp 7838 89
imp 1695 7839
imp 7840 89
imp 7832 7841
imp 7842 89
imp 5972 4546
imp 1446 4553
imp 6884 7845
imp 6964 7846
imp 1446 4557
imp 6884 7848
imp 6964 7849
imp 3813 4359
imp 6884 7851
imp 6964 7852
imp 3813 4363
imp 6884 7854
imp 6964 7855
imp 7856 89
imp 7853 7857
imp 7858 89
imp 7859 89
imp 7850 7860
imp 7861 89
imp 7862 89
imp 7847 7863
imp 7864 89
imp 7865 89
imp 7003 7866
imp 7867 89
imp 7868 89
imp 7844 7869
imp 7870 89
imp 7843 7871
imp 7831 7872
imp 7819 7873
imp 7801 7874
imp 7787 7875
imp 7773 7876
imp 7759 7877
all 7878
+ 5820 1
= 7880 6170
imp 7881 89
all 7882
imp 7883 89
+ 6175 2861
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
imp 7892 89
imp 6165 7893
imp 7894 89
imp 7895 89
imp 466 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 4313 2593
= 219 2856
imp 7906 89
all 7907
imp 7908 89
= 7 2852
imp 7910 89
all 7911
imp 7912 89
* 2856 935
+ 7914 1
= 7915 6466
imp 7916 89
imp 7913 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7909 7922
imp 7923 89
imp 7905 7924
imp 7925 89
imp 4313 5972
* 2856 902
+ 7928 1
= 7929 6339
imp 7930 89
imp 7913 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7909 7936
imp 7937 89
imp 7927 7938
imp 7939 89
imp 4313 4152
* 2856 1639
+ 7942 1
= 7943 3896
imp 7944 89
imp 7913 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7909 7950
imp 7951 89
imp 7941 7952
imp 7953 89
= 17 902
imp 1689 7955
= 2600 935
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 2599 7961
imp 7962 89
imp 1695 7963
imp 7964 89
imp 7956 7965
imp 7966 89
imp 1689 2537
= 2617 902
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 2616 7973
imp 7974 89
imp 1695 7975
imp 7976 89
imp 7968 7977
imp 7978 89
imp 1689 4153
= 1754 1639
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 1753 7985
imp 7986 89
imp 1695 7987
imp 7988 89
imp 7980 7989
imp 7990 89
imp 2593 4629
imp 5972 5338
imp 6964 4634
imp 7045 7994
imp 6964 4638
imp 7045 7996
imp 6964 5340
imp 7045 7998
imp 6964 5343
imp 7045 8000
imp 8001 89
imp 7999 8002
imp 8003 89
imp 8004 89
imp 7997 8005
imp 8006 89
imp 8007 89
imp 7995 8008
imp 8009 89
imp 8010 89
imp 7993 8011
imp 8012 89
imp 8013 89
imp 7992 8014
imp 8015 89
imp 7991 8016
imp 7979 8017
imp 7967 8018
imp 7954 8019
imp 7940 8020
imp 7926 8021
imp 7904 8022
all 8023
all 8024
+ 5858 1
= 8026 6302
imp 8027 89
all 8028
imp 8029 89
+ 6307 3403
= 17 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8030 8036
imp 8037 89
imp 8038 89
imp 6298 8039
imp 8040 89
imp 8041 89
imp 466 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 4428 5797
= 219 2852
imp 8052 89
all 8053
imp 8054 89
= 7 2861
imp 8056 89
all 8057
imp 8058 89
* 2852 1416
+ 8060 1
= 8061 6569
imp 8062 89
imp 8059 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8055 8068
imp 8069 89
imp 8051 8070
imp 8071 89
imp 4428 2593
* 2852 935
+ 8074 1
= 8075 6466
imp 8076 89
imp 8059 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8055 8082
imp 8083 89
imp 8073 8084
imp 8085 89
imp 4428 1328
* 2852 127
+ 8088 1
= 8089 4069
imp 8090 89
imp 8059 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8055 8096
imp 8097 89
imp 8087 8098
imp 8099 89
= 17 935
imp 1689 8101
= 2600 1416
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 2599 8107
imp 8108 89
imp 1695 8109
imp 8110 89
imp 8102 8111
imp 8112 89
imp 1689 3094
= 2617 935
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 2616 8119
imp 8120 89
imp 1695 8121
imp 8122 89
imp 8114 8123
imp 8124 89
imp 5797 5401
imp 7045 4703
imp 7123 8127
imp 7045 5407
imp 7123 8129
imp 7045 5410
imp 7123 8131
imp 2540 4557
imp 7045 8133
imp 7123 8134
imp 8135 89
imp 8132 8136
imp 8137 89
imp 8138 89
imp 8130 8139
imp 8140 89
imp 8141 89
imp 8128 8142
imp 8143 89
imp 8144 89
imp 7079 8145
imp 8146 89
imp 8147 89
imp 8126 8148
imp 8149 89
imp 2851 8150
imp 8125 8151
imp 8113 8152
imp 8100 8153
imp 8086 8154
imp 8072 8155
imp 8050 8156
all 8157
all 8158
all 8159
+ 6014 1
= 8161 6428
imp 8162 89
all 8163
imp 8164 89
+ 6433 3724
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 89
imp 6424 8174
imp 8175 89
imp 8176 89
imp 466 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 4518 2961
= 219 2861
imp 8187 89
all 8188
imp 8189 89
= 7 3403
imp 8191 89
all 8192
imp 8193 89
* 2861 1469
+ 8195 1
* 450 4551
+ 8197 4069
= 8196 8198
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8190 8205
imp 8206 89
imp 8186 8207
imp 8208 89
imp 4518 1446
* 2861 359
+ 8211 1
= 8212 6569
imp 8213 89
imp 8194 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8190 8219
imp 8220 89
imp 8210 8221
imp 8222 89
imp 4518 1328
* 2861 127
+ 8225 1
= 8226 4230
imp 8227 89
imp 8194 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8190 8233
imp 8234 89
imp 8224 8235
imp 8236 89
= 17 1416
imp 1689 8238
= 2600 1469
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 2599 8244
imp 8245 89
imp 1695 8246
imp 8247 89
imp 8239 8248
imp 8249 89
imp 2961 5468
imp 1446 7156
imp 7204 5474
imp 7204 5478
imp 2540 4633
imp 2635 8255
imp 7204 8256
imp 2540 4637
imp 2635 8258
imp 7204 8259
imp 8260 89
imp 8257 8261
imp 8262 89
imp 8263 89
imp 8254 8264
imp 8265 89
imp 8266 89
imp 8253 8267
imp 8268 89
imp 8269 89
imp 8252 8270
imp 8271 89
imp 8272 89
imp 8251 8273
imp 8274 89
imp 2851 8275
imp 2839 8276
imp 8250 8277
imp 8237 8278
imp 8223 8279
imp 8209 8280
imp 8185 8281
all 8282
all 8283
all 8284
all 8285
+ 6158 1
= 8287 6542
imp 8288 89
all 8289
imp 8290 89
+ 6547 3896
= 17 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
imp 8299 89
imp 6539 8300
imp 8301 89
imp 8302 89
imp 466 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 4605 1445
= 219 3403
imp 8313 89
all 8314
imp 8315 89
= 7 3724
imp 8317 89
all 8318
imp 8319 89
* 3403 750
+ 8321 1
* 450 4631
+ 8323 4230
= 8322 8324
imp 8325 89
imp 8320 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8316 8331
imp 8332 89
imp 8312 8333
imp 8334 89
imp 4605 1446
* 3403 359
+ 8337 1
= 8338 8198
imp 8339 89
imp 8320 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8316 8345
imp 8346 89
imp 8336 8347
imp 8348 89
imp 4605 1328
* 3403 127
+ 8351 1
= 8352 4357
imp 8353 89
imp 8320 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8316 8359
imp 8360 89
imp 8350 8361
imp 8362 89
* 5470 5
= 1 8364
imp 1445 8365
imp 1446 7235
imp 2642 5471
imp 268 8368
imp 2635 8369
imp 2860 8370
imp 2540 4702
imp 2635 8372
imp 2860 8373
imp 2540 5406
imp 2635 8375
imp 2860 8376
imp 8377 89
imp 8374 8378
imp 8379 89
imp 8380 89
imp 8371 8381
imp 8382 89
imp 8383 89
imp 5537 8384
imp 8385 89
imp 8386 89
imp 8367 8387
imp 8388 89
imp 8389 89
imp 8366 8390
imp 8391 89
imp 2851 8392
imp 2839 8393
imp 2827 8394
imp 8363 8395
imp 8349 8396
imp 8335 8397
imp 8311 8398
all 8399
all 8400
all 8401
all 8402
all 8403
= 2738 6656
imp 8405 89
all 8406
imp 8407 89
+ 6661 935
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 89
imp 6653 8417
imp 8418 89
imp 8419 89
imp 466 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
* 450 4700
+ 8429 4357
= 2774 8430
imp 8431 89
imp 2772 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 2768 8437
imp 8438 89
imp 2764 8439
imp 8440 89
= 2788 8324
imp 8442 89
imp 2772 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 2768 8448
imp 8449 89
imp 2786 8450
imp 8451 89
= 2803 4460
imp 8453 89
imp 2772 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 2768 8459
imp 8460 89
imp 2801 8461
imp 8462 89
* 5532 5
= 1 8464
imp 1445 8465
imp 1446 7312
imp 269 7391
imp 268 8468
imp 2635 8469
imp 2860 8470
imp 2642 5533
imp 268 8472
imp 2635 8473
imp 2860 8474
imp 2540 5472
imp 2635 8476
imp 2860 8477
imp 2540 5476
imp 2635 8479
imp 2860 8480
imp 8481 89
imp 8478 8482
imp 8483 89
imp 8484 89
imp 8475 8485
imp 8486 89
imp 8487 89
imp 8471 8488
imp 8489 89
imp 8490 89
imp 8467 8491
imp 8492 89
imp 8493 89
imp 8466 8494
imp 8495 89
imp 2851 8496
imp 2839 8497
imp 2827 8498
imp 8463 8499
imp 8452 8500
imp 8441 8501
imp 8428 8502
all 8503
all 8504
all 8505
all 8506
all 8507
all 8508
* 450 5470
+ 8510 4460
= 2774 8511
imp 8512 89
imp 2772 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 2768 8518
imp 8519 89
imp 2764 8520
imp 8521 89
= 2788 8430
imp 8523 89
imp 2772 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 2768 8529
imp 8530 89
imp 2786 8531
imp 8532 89
= 2803 4551
imp 8534 89
imp 2772 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 2768 8540
imp 8541 89
imp 2801 8542
imp 8543 89
* 7360 5
= 1 8545
imp 1445 8546
imp 1446 7387
imp 269 7453
imp 268 8549
imp 2635 8550
imp 2860 8551
imp 2642 7391
imp 268 8553
imp 2635 8554
imp 2860 8555
imp 2540 5534
imp 2635 8557
imp 2860 8558
imp 2540 8368
imp 2635 8560
imp 2860 8561
imp 8562 89
imp 8559 8563
imp 8564 89
imp 8565 89
imp 8556 8566
imp 8567 89
imp 8568 89
imp 8552 8569
imp 8570 89
imp 8571 89
imp 8548 8572
imp 8573 89
imp 8574 89
imp 8547 8575
imp 8576 89
imp 2851 8577
imp 2839 8578
imp 2827 8579
imp 8544 8580
imp 8533 8581
imp 8522 8582
imp 2762 8583
all 8584
all 8585
all 8586
all 8587
all 8588
all 8589
all 8590
spec 8591 3254 3632
spec 8509 1390 8592
spec 8404 359 8593
spec 8286 127 8594
spec 8160 1469 8595
spec 8025 17 8596
spec 7879 5 8597
spec 7735 1416 8598
mp 7640 8599 3632
imp 191 2763
+ 970 1
= 8602 6207
imp 8603 89
imp 336 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 223 8609
imp 8610 89
imp 8601 8611
imp 8612 89
* 450 750
= 1648 1
* 750 450
* 757 450
= 8617 1
+ 750 750
= 1 3291
= 3291 1
+ 51 51
* 8622 750
* 8622 757
= 8624 1
* 51 750
+ 8626 8626
* 51 757
+ 8628 8628
= 8629 1
+ 750 8626
+ 757 8628
= 8632 4897
spec 56 750 3632
refl 8631
law 8635
subst 8633 8626 750 8634 8636
+ 1 8628
= 8629 8638
refl 8627
law 8640
subst 8639 8626 750 8634 8641
subst 8630 8631 8619 8637 8642
* 8622 1
+ 55 55
= 8644 8645
+ 51 5
* 8647 1
+ 55 59
= 8648 8649
all 8650
spec 80 51 3632
spec 8651 51 8652
spec 8646 750 8653
subst 8625 8627 8619 8643 8654
* 1 757
= 3291 8656
= 1 8622
= 8622 1
+ 51 0
s 8660
= 8661 193
add0 51
law 8663
refl 8661
law 8665
subst 8662 8660 51 8664 8666
addS 51 0
law 8668
subst 8659 8661 450 8667 8669
refl 8622
law 8671
subst 8658 8622 450 8670 8672
refl 8614
law 8674
subst 8657 450 8622 8673 8675
subst 8621 8623 8619 8655 8676
subst 8620 8614 8619 8677 8675
* 750 8622
* 757 8622
= 8680 1
* 750 51
+ 8682 8682
* 757 51
+ 8684 8684
= 8685 1
+ 750 8682
+ 757 8684
= 8688 4897
spec 53 750 3632
refl 8687
law 8691
subst 8689 8682 750 8690 8692
+ 1 8684
= 8685 8694
refl 8683
law 8696
subst 8695 8682 750 8690 8697
subst 8686 8687 8619 8693 8698
* 757 219
* 757 1
+ 8684 8701
= 8700 8702
* 902 8
* 902 5
* 902 1
+ 8705 8706
= 8704 8707
all 8708
spec 74 750 3632
spec 8709 51 8710
spec 8703 51 8711
subst 8681 8683 8619 8699 8712
= 8617 8701
refl 8616
law 8715
subst 8714 450 8622 8673 8716
subst 8618 8679 8619 8713 8717
subst 8618 8619 8614 8678 8718
= 380 5870
imp 8720 89
all 8721
imp 8722 89
+ 5875 112
= 17 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
imp 8731 89
imp 5865 8732
imp 8733 89
imp 8734 89
imp 466 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
= 1 8617
imp 8743 8744
imp 5971 8745
= 358 6102
imp 8747 89
all 8748
imp 8749 89
+ 6107 127
= 17 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8750 8756
imp 8757 89
imp 8758 89
imp 6099 8759
imp 8760 89
imp 8761 89
imp 466 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
= 380 6026
imp 8771 89
all 8772
imp 8773 89
+ 6031 112
= 17 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8774 8780
imp 8781 89
imp 8782 89
imp 6021 8783
imp 8784 89
imp 8785 89
imp 466 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
= 1 1395
imp 8794 8795
imp 8770 8796
all 8797
imp 1162 1410
all 8799
all 8800
imp 8801 1233
imp 8802 89
imp 8803 89
imp 466 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 3171 1410
all 8813
all 8814
imp 8815 3191
imp 8816 89
imp 8817 89
imp 466 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 8795
imp 8812 8827
all 8828
all 8829
spec 3208 450 3632
spec 8830 1648 8831
spec 8798 750 8832
spec 8746 1390 8833
mp 5778 8834 3632
mp 7640 8835 3632
subst 8615 8616 8614 8719 8836
refl 1390
law 8838
subst 3980 1390 8614 8837 8839
+ 2852 1
= 8841 51
imp 8842 89
all 8843
imp 8844 89
+ 2861 1
= 8846 51
imp 8847 89
all 8848
imp 8849 89
imp 5972 191
+ 8705 1
= 8852 4069
imp 8853 89
imp 5981 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 5977 8859
imp 8860 89
imp 8851 8861
imp 8862 89
= 3291 0
imp 8864 191
* 450 902
= 219 8866
imp 8867 89
all 8868
imp 8869 89
* 450 935
= 7 8871
imp 8872 89
all 8873
imp 8874 89
* 8866 5
+ 8876 1
= 8877 6207
imp 8878 89
imp 8875 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8870 8884
imp 8885 89
imp 8865 8886
imp 8887 89
imp 8863 8888
imp 5977 8889
imp 8850 8890
+ 3403 1
= 8892 51
imp 8893 89
all 8894
imp 8895 89
= 254 4230
imp 8897 89
imp 253 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 301 8903
imp 8904 89
imp 297 8905
imp 8906 89
= 3233 6339
imp 8908 89
imp 3231 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 3226 8914
imp 8915 89
imp 3222 8916
imp 8917 89
imp 8907 8918
imp 301 8919
imp 8896 8920
all 8921
= 254 4357
imp 8923 89
imp 253 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 301 8929
imp 8930 89
imp 297 8931
imp 8932 89
+ 6465 112
= 3233 8934
imp 8935 89
imp 3231 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 3226 8941
imp 8942 89
imp 3222 8943
imp 8944 89
imp 8933 8945
imp 301 8946
imp 1953 8947
all 8948
all 8949
spec 3252 3724 3632
spec 8950 2856 8951
spec 8922 750 8952
spec 8891 359 8953
mp 8845 8954 3632
= 380 5946
imp 8956 89
all 8957
imp 8958 89
+ 5951 112
= 17 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8959 8965
imp 8966 89
imp 8967 89
imp 5943 8968
imp 8969 89
imp 8970 89
imp 466 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 223
imp 2431 223
all 8981
spec 1388 450 3632
mp 1695 8983 7546
spec 8982 1648 8984
spec 8980 750 8985
mp 5778 8986 3632
mp 2768 8955 8987
mp 4350 8988 3632
subst 8613 8614 1390 8840 8989
mp 7616 8600 8990
imp 191 1445
+ 1088 1
= 8993 6063
imp 8994 89
imp 336 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 223 9000
imp 9001 89
imp 8992 9002
imp 9003 89
= 8852 3896
imp 9005 89
imp 5981 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 5977 9011
imp 9012 89
imp 8851 9013
imp 9014 89
= 8877 6063
imp 9016 89
imp 8875 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 8870 9022
imp 9023 89
imp 8865 9024
imp 9025 89
imp 9015 9026
imp 5977 9027
imp 8845 9028
= 254 4069
imp 9030 89
imp 253 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 301 9036
imp 9037 89
imp 297 9038
imp 9039 89
= 3233 6207
imp 9041 89
imp 3231 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 3226 9047
imp 9048 89
imp 3222 9049
imp 9050 89
imp 9040 9051
imp 301 9052
imp 8850 9053
all 9054
+ 5301 112
= 3233 9056
imp 9057 89
imp 3231 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 3226 9063
imp 9064 89
imp 3222 9065
imp 9066 89
imp 8907 9067
imp 301 9068
imp 1953 9069
all 9070
all 9071
spec 3252 3403 3632
spec 9072 1639 9073
spec 9055 750 9074
spec 9029 127 9075
mp 6645 9076 3632
mp 2768 9077 8987
mp 5088 9078 3632
subst 9004 8614 1390 8840 9079
mp 7602 8991 9080
mp 7588 9081 3632
mp 2827 9082 3632
mp 2839 9083 3632
mp 6236 9084 3632
mp 6878 7577 9085
imp 5972 2763
* 902 757
+ 9088 1
= 9089 4069
imp 9090 89
imp 5981 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 5977 9096
imp 9097 89
imp 9087 9098
imp 9099 89
imp 5972 1445
* 902 750
+ 9102 1
= 9103 3896
imp 9104 89
imp 5981 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 5977 9110
imp 9111 89
imp 9101 9112
imp 9113 89
imp 6006 6953
imp 2827 9115
imp 7716 9116
imp 5994 9117
imp 9114 9118
imp 9100 9119
imp 5971 9120
imp 2593 5972
* 935 902
+ 9123 1
= 9124 4230
imp 9125 89
imp 6136 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 6132 9131
imp 9132 89
imp 9122 9133
imp 9134 89
imp 2593 2763
* 935 757
+ 9137 1
= 9138 4069
imp 9139 89
imp 6136 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 6132 9145
imp 9146 89
imp 9136 9147
imp 9148 89
imp 2593 1445
* 935 750
+ 9151 1
= 9152 3896
imp 9153 89
imp 6136 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 6132 9159
imp 9160 89
imp 9150 9161
imp 9162 89
imp 1689 2566
= 1754 750
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 1753 9169
imp 9170 89
imp 1695 9171
imp 9172 89
imp 9164 9173
imp 9174 89
imp 9175 7871
imp 7831 9176
imp 7819 9177
imp 9163 9178
imp 9149 9179
imp 9135 9180
imp 6127 9181
all 9182
= 5829 6245
imp 9184 89
all 9185
imp 9186 89
+ 6250 1390
= 17 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9187 9193
imp 9194 89
imp 9195 89
imp 6243 9196
imp 9197 89
imp 9198 89
imp 466 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
= 5808 4357
imp 9208 89
imp 5806 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 5802 9214
imp 9215 89
imp 5798 9216
imp 9217 89
imp 5797 5972
* 1416 902
+ 9220 1
= 9221 4230
imp 9222 89
imp 5806 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 5802 9228
imp 9229 89
imp 9219 9230
imp 9231 89
imp 5797 2763
* 1416 757
+ 9234 1
= 9235 4069
imp 9236 89
imp 5806 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 5802 9242
imp 9243 89
imp 9233 9244
imp 9245 89
imp 1689 2563
= 1754 757
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 1753 9252
imp 9253 89
imp 1695 9254
imp 9255 89
imp 9247 9256
imp 9257 89
imp 9258 8016
imp 7979 9259
imp 7967 9260
imp 9246 9261
imp 9232 9262
imp 9218 9263
imp 9207 9264
all 9265
all 9266
= 5866 6372
imp 9268 89
all 9269
imp 9270 89
+ 6377 1648
= 17 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 9279 89
imp 6370 9280
imp 9281 89
imp 9282 89
imp 466 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
= 5906 4460
imp 9292 89
imp 5904 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 5900 9298
imp 9299 89
imp 5896 9300
imp 9301 89
imp 2961 2593
* 1469 935
+ 9304 1
= 9305 4357
imp 9306 89
imp 5904 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 5900 9312
imp 9313 89
imp 9303 9314
imp 9315 89
imp 2961 1328
* 1469 127
+ 9318 1
= 9319 4230
imp 9320 89
imp 5904 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 5900 9326
imp 9327 89
imp 9317 9328
imp 9329 89
imp 9330 8153
imp 9316 9331
imp 9302 9332
imp 9291 9333
all 9334
all 9335
all 9336
= 6023 6486
imp 9338 89
all 9339
imp 9340 89
+ 6491 2789
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9341 9347
imp 9348 89
imp 9349 89
imp 6484 9350
imp 9351 89
imp 9352 89
imp 466 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
= 6062 4551
imp 9362 89
imp 6060 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 6056 9368
imp 9369 89
imp 6052 9370
imp 9371 89
imp 3638 1446
* 1390 359
+ 9374 1
= 9375 4460
imp 9376 89
imp 6060 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 6056 9382
imp 9383 89
imp 9373 9384
imp 9385 89
imp 3638 1328
* 1390 127
+ 9388 1
= 9389 4357
imp 9390 89
imp 6060 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 6056 9396
imp 9397 89
imp 9387 9398
imp 9399 89
imp 9400 8278
imp 9386 9401
imp 9372 9402
imp 9361 9403
all 9404
all 9405
all 9406
all 9407
= 6167 6589
imp 9409 89
all 9410
imp 9411 89
+ 6594 1639
= 17 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9412 9418
imp 9419 89
imp 9420 89
imp 6587 9421
imp 9422 89
imp 9423 89
imp 466 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
= 7605 4631
imp 9433 89
imp 6204 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 6200 9439
imp 9440 89
imp 7603 9441
imp 9442 89
= 7591 4551
imp 9444 89
imp 6204 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 6200 9450
imp 9451 89
imp 7589 9452
imp 9453 89
imp 3807 1328
* 1648 127
+ 9456 1
= 9457 4460
imp 9458 89
imp 6204 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 6200 9464
imp 9465 89
imp 9455 9466
imp 9467 89
imp 9468 8395
imp 9454 9469
imp 9443 9470
imp 9432 9471
all 9472
all 9473
all 9474
all 9475
all 9476
= 2738 6702
imp 9478 89
all 9479
imp 9480 89
+ 6707 935
= 17 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9481 9487
imp 9488 89
imp 9489 89
imp 6700 9490
imp 9491 89
imp 9492 89
imp 466 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
= 2774 4700
imp 9502 89
imp 2772 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 2768 9508
imp 9509 89
imp 2764 9510
imp 9511 89
= 2788 4631
imp 9513 89
imp 2772 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 2768 9519
imp 9520 89
imp 2786 9521
imp 9522 89
imp 8544 8499
imp 9523 9524
imp 9512 9525
imp 9501 9526
all 9527
all 9528
all 9529
all 9530
all 9531
all 9532
= 2774 5470
imp 9534 89
imp 2772 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 2768 9540
imp 9541 89
imp 2764 9542
imp 9543 89
= 2788 4700
imp 9545 89
imp 2772 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 2768 9551
imp 9552 89
imp 2786 9553
imp 9554 89
= 2803 4631
imp 9556 89
imp 2772 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 2768 9562
imp 9563 89
imp 2801 9564
imp 9565 89
imp 9566 8580
imp 9555 9567
imp 9544 9568
imp 2762 9569
all 9570
all 9571
all 9572
all 9573
all 9574
all 9575
all 9576
spec 9577 1648 3632
spec 9533 750 9578
spec 9477 359 9579
spec 9408 127 9580
spec 9337 112 9581
spec 9267 17 9582
spec 9183 5 9583
spec 9121 1 9584
mp 5778 9585 3632
mp 4350 9586 3632
mp 5088 9587 3632
mp 5099 9588 3632
mp 2827 9589 3632
mp 2839 9590 3632
mp 2851 9591 3632
mp 4387 9086 9592
subst 5743 1 757 6839 9593
mp 5742 3632 9594
intro 9595
gen 9596
mp 5722 5739 9597
intro 9598
dne 9599
mp 5741 3632 9600
intro 9601
gen 9602
mp 5722 5739 9603
intro 9604
dne 9605
mp 5740 3632 9606
intro 9607
gen 9608
mp 5722 5739 9609
intro 9610
dne 9611
mp 5720 3632 9612
intro 9613
gen 9614
mp 5718 5719 9615
intro 9616
dne 9617
mp 5704 3632 9618
intro 9619
gen 9620
mp 5702 5703 9621
intro 9622
dne 9623
mp 5689 3632 9624
intro 9625
gen 9626
mp 5672 5688 9627
intro 9628
dne 9629
mp 5659 3632 9630
intro 9631
gen 9632
mp 5653 5658 9633
intro 9634
dne 9635
intro 9636
intro 9637
intro 9638
intro 9639
intro 9640
intro 9641
gen 9642
gen 9643
gen 9644
gen 9645
gen 9646
gen 9647
intro 9648
intro 9649
intro 9650
intro 9651
intro 9652
gen 9653
gen 9654
gen 9655
gen 9656
gen 9657
gen 9658
gen 9659
gen 9660
gen 9661
gen 9662
gen 9663
gen 9664
mp 3597 5627 9665
intro 9666
imp 1689 401
= 1701 17
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 1699 9673
imp 9674 89
imp 1695 9675
imp 9676 89
imp 9668 9677
imp 9678 89
= 127 17
imp 1689 9680
= 7808 112
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 7807 9686
imp 9687 89
imp 1695 9688
imp 9689 89
imp 9681 9690
imp 9691 89
imp 1689 331
= 1754 112
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 1753 9698
imp 9699 89
imp 1695 9700
imp 9701 89
imp 9693 9702
imp 9703 89
imp 9704 3629
imp 9692 9705
imp 2851 104
imp 2628 9707
all 9708
imp 268 2548
= 1051 359
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 952 9715
imp 9716 89
imp 274 9717
imp 9718 89
imp 9710 9719
imp 9720 89
imp 268 2569
= 314 359
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 253 9727
imp 9728 89
imp 274 9729
imp 9730 89
imp 9722 9731
imp 9732 89
imp 9733 104
imp 9721 9734
all 9735
all 9736
spec 1067 5 3632
spec 9737 450 9738
spec 9709 112 9739
spec 9706 1 9740
imp 1689 3629
= 7808 5
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 7807 9747
imp 9748 89
imp 1695 9749
imp 9750 89
imp 9742 9751
imp 9752 89
imp 1445 269
+ 2632 1
= 9755 3292
imp 9756 89
imp 1455 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 1451 9762
imp 9763 89
imp 9754 9764
imp 9765 89
+ 8866 935
= 2774 9767
imp 9768 89
imp 2772 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 2768 9774
imp 9775 89
imp 2764 9776
imp 9777 89
imp 2763 191
+ 2629 1
= 9780 9767
imp 9781 89
imp 2772 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 2768 9787
imp 9788 89
imp 9779 9789
imp 9790 89
= 359 1
imp 9791 9792
imp 9778 9793
imp 5972 269
+ 3083 1
+ 8871 1416
= 9796 9797
imp 9798 89
imp 5981 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 5977 9804
imp 9805 89
imp 9795 9806
imp 9807 89
= 8852 9797
imp 9809 89
imp 5981 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 5977 9815
imp 9816 89
imp 8851 9817
imp 9818 89
imp 9819 104
imp 9808 9820
all 9821
* 450 1416
+ 9823 1469
= 280 9824
imp 9825 89
imp 278 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 274 9831
imp 9832 89
imp 270 9833
imp 9834 89
= 1070 9824
imp 9836 89
imp 278 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 274 9842
imp 9843 89
imp 1069 9844
imp 9845 89
imp 9846 104
imp 9835 9847
all 9848
all 9849
+ 8614 757
spec 1086 9851 3632
spec 9850 359 9852
spec 9822 127 9853
spec 9794 5 9854
mp 3303 9855 3632
imp 191 268
+ 1921 1
= 9858 9767
imp 9859 89
imp 336 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 223 9865
imp 9866 89
imp 9857 9867
imp 9868 89
= 750 1
* 17 450
* 112 450
= 9872 1
+ 17 17
= 1 3227
= 3227 1
* 8622 17
* 8622 112
= 9878 1
* 51 17
+ 9880 9880
* 51 112
+ 9882 9882
= 9883 1
+ 17 9880
+ 112 9882
= 9886 113
spec 56 17 3632
refl 9885
law 9889
subst 9887 9880 17 9888 9890
+ 1 9882
= 9883 9892
refl 9881
law 9894
subst 9893 9880 17 9888 9895
subst 9884 9885 9874 9891 9896
spec 8646 17 8653
subst 9879 9881 9874 9897 9898
= 3227 1209
refl 2720
law 9901
subst 9900 450 8622 8673 9902
subst 9876 9877 9874 9899 9903
subst 9875 2720 9874 9904 9902
* 17 8622
* 112 8622
= 9907 1
* 17 51
+ 9909 9909
* 112 51
+ 9911 9911
= 9912 1
+ 17 9909
+ 112 9911
= 9915 113
spec 53 17 3632
refl 9914
law 9918
subst 9916 9909 17 9917 9919
+ 1 9911
= 9912 9921
refl 9910
law 9923
subst 9922 9909 17 9917 9924
subst 9913 9914 9874 9920 9925
* 112 219
+ 9911 313
= 9927 9928
* 127 8
* 127 1
+ 395 9931
= 9930 9932
all 9933
spec 74 17 3632
spec 9934 51 9935
spec 9929 51 9936
subst 9908 9910 9874 9926 9937
= 9872 313
refl 9871
law 9940
subst 9939 450 8622 8673 9941
subst 9873 9906 9874 9938 9942
subst 9873 9874 2720 9905 9943
= 169 2789
imp 9945 89
all 9946
imp 9947 89
imp 9948 1410
all 9949
all 9950
* 5828 5
s 9952
= 1477 9953
imp 9954 89
all 9955
imp 9956 89
* 1 9953
+ 9958 750
= 17 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
imp 9966 89
imp 9951 9967
imp 9968 89
imp 9969 89
imp 466 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
= 169 6022
imp 9979 89
all 9980
imp 9981 89
imp 9982 1410
all 9983
all 9984
s 5828
* 9986 5
s 9987
= 380 9988
imp 9989 89
all 9990
imp 9991 89
* 1 9988
+ 9993 112
= 17 9994
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9992 9999
imp 10000 89
imp 10001 89
imp 9985 10002
imp 10003 89
imp 10004 89
imp 466 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
= 1 9872
imp 10013 10014
imp 9978 10015
= 169 1639
imp 10017 89
all 10018
imp 10019 89
imp 10020 1410
all 10021
all 10022
* 3254 5
s 10024
= 358 10025
imp 10026 89
all 10027
imp 10028 89
* 1 10025
+ 10030 127
= 17 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10029 10036
imp 10037 89
imp 10038 89
imp 10023 10039
imp 10040 89
imp 10041 89
imp 466 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
= 169 6166
imp 10051 89
all 10052
imp 10053 89
imp 10054 1410
all 10055
all 10056
s 3254
* 10058 5
s 10059
= 380 10060
imp 10061 89
all 10062
imp 10063 89
* 1 10060
+ 10065 112
= 17 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10064 10071
imp 10072 89
imp 10073 89
imp 10057 10074
imp 10075 89
imp 10076 89
imp 466 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 8795
imp 10050 10086
all 10087
spec 8830 902 8831
spec 10088 17 10089
spec 10016 359 10090
mp 3337 10091 3632
mp 3290 10092 3632
subst 9870 9871 2720 9944 10093
refl 359
law 10095
subst 2563 359 2720 10094 10096
+ 902 1
= 10098 51
imp 10099 89
all 10100
imp 10101 89
+ 935 1
= 10103 51
imp 10104 89
all 10105
imp 10106 89
= 396 902
imp 10108 89
imp 394 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 610 10114
imp 10115 89
imp 5705 10116
imp 10117 89
= 3227 0
imp 10119 191
= 219 3234
imp 10121 89
all 10122
imp 10123 89
* 450 359
= 7 10125
imp 10126 89
all 10127
imp 10128 89
* 3234 5
+ 10130 1
= 10131 9767
imp 10132 89
imp 10129 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10124 10138
imp 10139 89
imp 10120 10140
imp 10141 89
imp 10118 10142
imp 610 10143
imp 10107 10144
+ 1416 1
= 10146 51
imp 10147 89
all 10148
imp 10149 89
= 3233 9797
imp 10151 89
imp 3231 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 3226 10157
imp 10158 89
imp 3222 10159
imp 10160 89
imp 1566 10161
imp 301 10162
imp 10150 10163
all 10164
= 254 1416
imp 10166 89
imp 253 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 301 10172
imp 10173 89
imp 297 10174
imp 10175 89
+ 9823 112
= 3233 10177
imp 10178 89
imp 3231 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 3226 10184
imp 10185 89
imp 3222 10186
imp 10187 89
imp 10176 10188
imp 301 10189
imp 1953 10190
all 10191
all 10192
spec 3252 750 3632
spec 10193 757 10194
spec 10165 17 10195
spec 10145 5 10196
mp 10102 10197 3632
= 380 9953
imp 10199 89
all 10200
imp 10201 89
+ 9958 112
= 17 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 89
imp 9951 10211
imp 10212 89
imp 10213 89
imp 466 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 223
spec 8982 902 8984
spec 10223 17 10224
mp 3337 10225 3632
mp 274 10198 10226
mp 3348 10227 3632
subst 9869 2720 359 10097 10228
mp 9766 9856 10229
subst 9753 127 5 10230 3632
mp 9679 9741 10231
mp 1765 10232 3632
intro 10233
intro 10234
intro 10235
intro 10236
intro 10237
intro 10238
gen 10239
gen 10240
gen 10241
gen 10242
gen 10243
gen 10244
intro 10245
gen 10246
gen 10247
gen 10248
mp 3363 9667 10249
intro 10250
mp 3217 3632 3632
intro 10252
intro 10253
mp 3219 3632 10254
intro 10255
dne 10256
mp 301 10257 3632
= 2720 0
imp 10259 269
= 219 3227
imp 10261 89
all 10262
imp 10263 89
= 7 3234
imp 10265 89
all 10266
imp 10267 89
* 3227 17
+ 10269 1
+ 10125 127
= 10270 10271
imp 10272 89
imp 10268 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10264 10278
imp 10279 89
imp 10260 10280
imp 10281 89
+ 1868 127
s 10283
+ 10284 1
= 10285 3227
imp 10286 89
all 10287
imp 10288 89
+ 3232 2600
= 10290 3235
imp 10291 89
imp 10289 10292
imp 10293 89
imp 10119 268
* 3234 112
+ 10296 1
+ 8614 359
= 10297 10298
imp 10299 89
imp 10129 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10124 10305
imp 10306 89
imp 10295 10307
imp 10308 89
imp 10275 10309
= 10131 10298
imp 10311 89
imp 10129 10312
imp 10313 89
= 3234 0
imp 10315 269
= 219 10125
imp 10317 89
all 10318
imp 10319 89
= 7 8614
imp 10321 89
all 10322
imp 10323 89
* 10125 17
+ 10325 1
+ 3291 750
= 10326 10327
imp 10328 89
imp 10324 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10320 10334
imp 10335 89
imp 10316 10336
imp 10337 89
imp 10314 10338
all 10339
= 254 10327
imp 10341 89
imp 253 10342
imp 10343 89
+ 8866 757
= 280 10345
imp 10346 89
imp 278 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 274 10352
imp 10353 89
imp 270 10354
imp 10355 89
imp 10344 10356
all 10357
all 10358
spec 295 3235 3632
spec 10359 2720 10360
spec 10340 5 10361
spec 10310 2600 10362
+ 1868 357
+ 10364 1
= 10365 3227
imp 10366 89
all 10367
imp 10368 89
= 10285 10364
imp 10370 89
all 10371
imp 10372 89
+ 2720 359
s 10374
+ 10375 1
+ 2720 360
= 10376 10377
imp 10378 89
all 10379
imp 10380 89
+ 10377 1
= 10382 5
imp 10383 89
all 10384
imp 10385 89
= 10376 5
imp 10387 89
all 10388
imp 10389 89
imp 10386 10390
imp 10381 10391
+ 3227 750
s 10393
+ 10394 1
= 10395 17
imp 10396 89
all 10397
imp 10398 89
= 10395 5
imp 10400 89
all 10401
imp 10402 89
imp 108 10403
imp 10399 10404
all 10405
+ 1700 231
s 2600
spec 125 10408 3632
spec 10406 10407 10409
spec 10392 2720 10410
= 10408 10407
= 10284 1
imp 10413 10390
spec 110 10408 3632
spec 10414 10407 10415
+ 1 112
+ 1 10417
+ 51 10418
= 1 10364
= 10364 1
+ 1 1
+ 51 112
+ 10422 10423
+ 5 5
+ 51 127
+ 10425 10426
= 10427 1
+ 51 10417
+ 1 10429
+ 5 219
+ 51 8
= 10431 10432
spec 34 1 3632
spec 33 51 10434
spec 10433 10417 10435
+ 1 10423
+ 1 10437
+ 5 10426
+ 5 10439
= 10440 8
spec 10433 112 10435
refl 10438
law 10443
subst 10441 10437 10429 10442 10444
+ 10425 1
+ 5 8
= 10446 10447
spec 23 1 3632
spec 22 1 10449
spec 10448 10423 10450
subst 10428 10438 10430 10445 10451
subst 10428 10430 10419 10436 10452
+ 10422 231
+ 10425 357
= 10455 10446
= 357 1
+ 112 51
+ 1 127
= 128 10459
spec 15 112 3632
spec 10460 51 10461
+ 127 51
= 1 10463
= 10463 1
+ 112 0
s 10466
+ 127 0
s 10468
= 10469 193
add0 112
law 10471
refl 10467
law 10473
subst 10470 10466 112 10472 10474
addS 112 0
law 10476
subst 10465 10467 231 10475 10477
refl 10458
law 10479
subst 10464 10458 231 10478 10480
subst 10457 10458 10423 10462 10481
refl 10454
law 10483
subst 10456 231 10423 10482 10484
+ 1 357
= 10364 10486
= 1868 1
* 8622 5
= 10489 1
+ 452 452
= 10491 1
+ 1 55
+ 5 452
= 10494 8
spec 56 1 3632
refl 10493
law 10497
subst 10495 55 1 10496 10498
+ 1 452
= 10491 10500
refl 8645
law 10502
subst 10501 55 1 10496 10503
subst 10492 10493 10422 10499 10504
spec 8646 1 8653
subst 10490 8645 10422 10505 10506
= 1868 64
refl 1700
law 10509
subst 10508 450 8622 8673 10510
subst 10488 8644 10422 10507 10511
refl 10407
law 10513
subst 10487 1700 10422 10512 10514
subst 10421 10454 10424 10485 10515
subst 10421 10424 10419 10453 10516
subst 10420 10407 10419 10517 10514
+ 10418 51
+ 5 127
+ 5 10520
+ 10521 51
= 10522 1
+ 10417 51
+ 1 10524
+ 10520 51
+ 5 10526
= 10527 8
= 10526 1
+ 1 10458
+ 5 10463
= 10531 8
refl 10530
law 10533
subst 10532 10458 10423 10462 10534
+ 10520 1
+ 5 128
= 10536 10537
spec 22 112 10449
spec 10538 51 10539
subst 10529 10530 10437 10535 10540
subst 10529 10437 10429 10442 10541
refl 10525
law 10543
subst 10528 10524 10429 10542 10544
+ 10521 1
+ 5 10536
= 10546 10547
spec 22 10417 10449
spec 10548 51 10549
subst 10523 10525 10430 10545 10550
subst 10523 10430 10419 10436 10551
s 10418
= 1 10522
+ 10418 0
s 10555
+ 10521 0
s 10557
= 10558 193
add0 10418
law 10560
refl 10556
law 10562
subst 10559 10555 10418 10561 10563
addS 10418 0
law 10565
subst 10523 10556 10553 10564 10566
refl 10519
law 10568
subst 10554 10519 10553 10567 10569
= 10284 193
= 10283 1
+ 10422 112
spec 10448 112 10450
= 10283 10459
refl 2600
law 10576
subst 10575 1700 10422 10512 10577
subst 10572 10573 10418 10574 10578
refl 10408
law 10580
subst 10571 2600 10418 10579 10581
subst 10413 10553 10519 10570 10582
subst 10413 10519 10419 10552 10583
subst 10413 10419 10407 10518 10584
mp 10412 10416 10585
mp 10373 10411 10586
+ 3227 1
= 10588 3227
imp 10589 89
all 10590
imp 10591 89
= 10382 3234
imp 10593 89
all 10594
imp 10595 89
= 3631 5
imp 10597 89
all 10598
imp 10599 89
imp 10600 10386
imp 10596 10601
+ 3227 1001
+ 10603 1
= 10604 17
imp 10605 89
all 10606
imp 10607 89
= 10604 5
imp 10609 89
all 10610
imp 10611 89
imp 108 10612
imp 10608 10613
all 10614
spec 125 10407 3632
spec 10615 2720 10616
spec 10602 2720 10617
+ 1868 450
+ 10619 1
= 10620 3227
imp 10621 89
all 10622
imp 10623 89
= 10365 10619
imp 10625 89
all 10626
imp 10627 89
+ 2720 450
= 10382 10629
imp 10630 89
all 10631
imp 10632 89
+ 10629 1
= 10634 5
imp 10635 89
all 10636
imp 10637 89
imp 10638 10386
imp 10633 10639
+ 1700 450
spec 10615 10641 10616
spec 10640 2720 10642
+ 1868 1
= 10644 1868
imp 10645 89
all 10646
imp 10647 89
+ 2720 1
= 10649 2720
imp 10650 89
all 10651
imp 10652 89
= 1589 5
imp 10654 89
all 10655
imp 10656 89
+ 2720 5
= 10382 10658
imp 10659 89
all 10660
imp 10661 89
imp 10657 10662
imp 10653 10663
+ 3227 17
+ 10665 1
+ 3227 5
= 10666 10667
imp 10668 89
all 10669
imp 10670 89
imp 108 10671
imp 10592 10672
all 10673
= 3631 112
imp 10675 89
all 10676
imp 10677 89
+ 3234 17
+ 10679 1
= 10680 135
imp 10681 89
all 10682
imp 10683 89
imp 108 10684
imp 10678 10685
all 10686
all 10687
spec 144 1700 3632
spec 10688 1700 10689
spec 10674 231 10690
spec 10664 450 10691
spec 92 1700 3632
mp 10648 10692 10693
= 2244 5
imp 10695 89
all 10696
imp 10697 89
= 1589 6
imp 10699 89
all 10700
imp 10701 89
imp 10698 10702
spec 175 112 3632
spec 10703 51 10704
mp 2008 10705 3632
mp 1699 10694 10706
mp 10628 10643 10707
* 450 6
+ 10709 1
= 10710 3227
imp 10711 89
all 10712
imp 10713 89
= 10620 10709
imp 10715 89
all 10716
imp 10717 89
* 450 168
= 10634 10719
imp 10720 89
all 10721
imp 10722 89
+ 10719 1
= 10724 5
imp 10725 89
all 10726
imp 10727 89
imp 10728 10638
imp 10723 10729
+ 3227 450
+ 10731 1
= 10732 17
imp 10733 89
all 10734
imp 10735 89
= 10732 5
imp 10737 89
all 10738
imp 10739 89
imp 108 10740
imp 10736 10741
all 10742
* 450 193
spec 125 10641 3632
spec 10743 10744 10745
spec 10730 2720 10746
= 10641 10744
= 10619 1
imp 10749 10638
spec 110 10641 3632
spec 10750 10744 10751
+ 51 10422
+ 51 10753
= 1 10709
= 10709 1
* 8622 219
* 8622 8647
= 10758 1
+ 219 219
+ 8647 8647
= 10761 1
+ 1 219
+ 51 10763
+ 5 8647
+ 51 10765
= 10766 219
spec 10433 1 10435
refl 10764
law 10769
subst 10767 10763 10753 10768 10770
+ 8647 1
= 10772 10432
all 10773
spec 23 51 3632
spec 10774 1 10775
spec 10773 219 10776
subst 10762 10764 10754 10771 10777
* 51 219
+ 10779 10779
* 51 8647
+ 10781 10781
= 10782 1
+ 219 10779
+ 8647 10781
= 10785 10772
= 10781 1
* 51 51
+ 10788 55
+ 10788 452
= 10790 1
+ 51 55
+ 51 452
= 10793 219
refl 10792
law 10795
subst 10794 55 1 10496 10796
= 10790 10500
spec 56 51 3632
refl 10789
law 10800
subst 10798 10788 51 10799 10801
subst 10791 10792 219 10797 10802
= 10779 10789
* 51 8
+ 452 55
= 10805 10806
all 10807
spec 74 51 3632
spec 10808 51 10809
spec 10804 1 10810
subst 10787 10789 219 10803 10811
refl 10784
law 10813
subst 10786 10779 219 10812 10814
+ 1 10781
= 10782 10816
refl 10780
law 10818
subst 10817 10779 219 10812 10819
subst 10783 10784 10760 10815 10820
spec 8646 219 8653
subst 10759 10780 10760 10821 10822
subst 10759 10760 10754 10778 10823
* 8622 193
* 8622 6
= 10826 8644
= 6 1
+ 1 51
spec 15 1 3632
spec 14 51 10830
+ 5 51
= 1 10832
= 10832 1
+ 1 0
s 10835
+ 5 0
s 10837
= 10838 193
add0 1
law 10840
refl 10836
law 10842
subst 10839 10835 1 10841 10843
addS 1 0
law 10845
subst 10834 10836 193 10844 10846
refl 10829
law 10848
subst 10833 10829 193 10847 10849
subst 10828 10829 219 10831 10850
refl 10825
law 10852
subst 10827 193 219 10851 10853
* 1 6
= 10709 10855
refl 10744
law 10857
subst 10856 450 8622 8673 10858
subst 10756 10825 10757 10854 10859
subst 10756 10757 10754 10824 10860
subst 10755 10744 10754 10861 10858
+ 10422 8622
+ 10425 8622
= 10864 1
+ 51 219
+ 1 10866
+ 51 8647
+ 5 10868
= 10869 1
spec 10433 219 10435
subst 10870 10764 10754 10771 10871
+ 1 8622
+ 1 10873
+ 5 8622
+ 5 10875
= 10876 8
= 10875 1
+ 51 10829
+ 51 10832
= 10880 219
refl 10879
law 10882
subst 10881 10829 219 10831 10883
spec 10433 51 10435
subst 10878 10879 10866 10884 10885
refl 10874
law 10887
subst 10877 10873 10866 10886 10888
spec 10448 8622 10450
subst 10865 10874 10867 10889 10890
subst 10865 10867 10754 10872 10891
+ 10422 450
+ 10425 450
= 10894 10446
refl 10893
law 10896
subst 10895 450 8622 8673 10897
+ 1 450
= 10619 10899
refl 10641
law 10901
subst 10900 1700 10422 10512 10902
subst 10749 10893 10863 10898 10903
subst 10749 10863 10754 10892 10904
subst 10749 10754 10744 10862 10905
mp 10748 10752 10906
mp 10718 10747 10907
= 10724 3234
imp 10909 89
all 10910
imp 10911 89
imp 10600 10728
imp 10912 10913
* 450 231
+ 10915 1
= 10916 17
imp 10917 89
all 10918
imp 10919 89
= 10916 5
imp 10921 89
all 10922
imp 10923 89
imp 108 10924
imp 10920 10925
all 10926
spec 125 10744 3632
spec 10927 2720 10928
spec 10914 2720 10929
= 10724 1868
imp 10931 89
all 10932
imp 10933 89
imp 186 10934
imp 2417 10935
= 10649 1868
imp 10937 89
all 10938
imp 10939 89
imp 108 10940
imp 2417 10941
all 10942
= 10649 148
imp 10944 89
all 10945
imp 10946 89
imp 108 10947
imp 1949 10948
all 10949
all 10950
spec 157 450 3632
spec 10951 450 10952
spec 10943 193 10953
spec 10936 17 10954
spec 92 450 3632
mp 2417 10955 10956
mp 253 10957 3632
mp 10714 10930 10958
= 2720 2720
imp 9876 10600
spec 110 2720 3632
spec 10961 2720 10962
mp 10960 10963 9902
mp 10592 10959 10964
mp 10714 10908 10965
mp 10624 10708 10966
mp 10369 10618 10967
mp 10592 10968 10964
mp 10369 10587 10969
mp 10289 3632 10970
+ 10269 10283
= 10972 1
* 450 254
+ 10974 112
* 450 687
+ 10976 127
= 10977 1701
refl 10975
law 10979
subst 10978 254 127 3632 10980
+ 2139 112
+ 2139 10982
+ 1 10983
+ 1 10984
= 1 10977
= 10977 1
+ 2139 2139
+ 1 10988
+ 1 10989
+ 10990 112
* 17 112
+ 10992 10992
+ 5 10993
+ 5 10994
+ 10995 127
= 10996 1
+ 10989 112
+ 1 10998
+ 10994 127
+ 5 11000
= 11001 8
= 11000 1
+ 10988 112
+ 1 11004
+ 10993 127
+ 5 11006
= 11007 8
+ 10993 1
+ 10992 1
+ 10992 11010
= 11009 11011
* 112 127
+ 11013 5
+ 11014 1
+ 11013 8
= 11015 11016
all 11017
spec 23 2139 3632
spec 11018 2139 11019
spec 11012 112 11020
refl 11005
law 11022
subst 11008 11004 10983 11021 11023
+ 10994 1
+ 5 11009
= 11025 11026
spec 22 10988 10449
spec 11027 112 11028
subst 11003 11005 10984 11024 11029
refl 10999
law 11031
subst 11002 10998 10984 11030 11032
+ 10995 1
+ 5 11025
= 11034 11035
spec 22 10989 10449
spec 11036 112 11037
subst 10997 10999 10985 11033 11038
= 10977 10459
= 10976 1
+ 1 2139
* 8622 11042
+ 5 10992
* 8622 11044
= 11045 1
+ 11042 11042
+ 11044 11044
= 11048 1
+ 2139 11042
+ 1 11050
+ 10992 11044
+ 5 11052
= 11053 8
+ 10992 8
+ 5 11010
= 11055 11056
+ 11013 1
+ 5 11058
= 11016 11059
all 11060
spec 34 2139 3632
spec 11061 1 11062
spec 11057 2139 11063
refl 11051
law 11065
subst 11054 11050 10989 11064 11066
+ 11044 1
= 11068 11056
spec 22 2139 10449
spec 11069 11042 11070
subst 11049 11051 10990 11067 11071
* 51 11042
+ 11073 11073
* 51 11044
+ 11075 11075
= 11076 1
+ 11042 11073
+ 11044 11075
= 11079 11068
= 11075 1
* 51 2139
+ 55 11082
* 51 10992
+ 452 11084
= 11085 1
+ 1 11082
+ 5 11084
= 11088 8
spec 56 2139 3632
refl 11087
law 11091
subst 11089 11082 2139 11090 11092
+ 1 11084
= 11085 11094
refl 11083
law 11096
subst 11095 55 1 10496 11097
subst 11086 11087 11042 11093 11098
spec 10808 1 10809
spec 10807 2139 11100
subst 11081 11083 11042 11099 11101
refl 11078
law 11103
subst 11080 11073 11042 11102 11104
+ 1 11075
= 11076 11106
refl 11074
law 11108
subst 11107 11073 11042 11102 11109
subst 11077 11078 11047 11105 11110
spec 8646 11042 8653
subst 11046 11074 11047 11111 11112
subst 11046 11047 10990 11072 11113
* 8622 254
* 8622 687
= 11116 8644
= 687 1
+ 2139 1
+ 1 10992
= 11010 11120
spec 15 2139 3632
spec 11121 1 11122
= 687 13
= 313 1209
spec 66 17 3632
spec 11125 5 11126
refl 254
law 11128
subst 11124 69 2139 11127 11129
subst 11118 11119 11042 11123 11130
refl 11115
law 11132
subst 11117 254 11042 11131 11133
= 10976 690
refl 10974
law 11136
subst 11135 450 8622 8673 11137
subst 11041 11115 11043 11134 11138
subst 11041 11043 10990 11114 11139
subst 11040 10974 10990 11140 10980
subst 10987 10991 10985 11039 11141
subst 10986 10975 10985 11142 10980
+ 10988 10418
+ 10993 10521
= 11145 1
+ 1 10982
+ 1 11147
+ 2139 11148
+ 10992 127
+ 5 11150
+ 5 11151
+ 10992 11152
= 11153 1
+ 2139 11147
+ 1 11155
+ 10992 11151
+ 5 11157
= 11158 8
spec 11057 10982 11063
refl 11156
law 11161
subst 11159 11155 10984 11160 11162
spec 11057 11147 11063
subst 11154 11156 10985 11163 11164
+ 2139 10418
+ 2139 11166
+ 10992 10521
+ 10992 11168
= 11169 11010
= 11168 1
+ 2139 10417
+ 1 11172
+ 10992 10520
+ 5 11174
= 11175 8
spec 11057 112 11063
refl 11173
law 11178
subst 11176 11172 11147 11177 11179
spec 11057 10417 11063
subst 11171 11173 11148 11180 11181
refl 11167
law 11183
subst 11170 11166 11148 11182 11184
spec 11012 10418 11020
subst 11146 11167 11149 11185 11186
subst 11146 11149 10985 11165 11187
+ 10988 2600
+ 10993 10283
= 11190 11009
refl 11189
law 11192
subst 11191 2600 10418 10579 11193
+ 1 10283
= 10972 11195
= 10269 1
* 9874 5
+ 112 112
* 11199 17
= 11200 1
+ 69 69
+ 279 279
= 11203 1
+ 2139 69
+ 10992 279
= 11206 11010
refl 11205
law 11208
subst 11207 69 2139 11127 11209
+ 1 279
= 11203 11211
refl 11202
law 11213
subst 11212 69 2139 11127 11214
subst 11204 11205 10988 11210 11215
* 11199 1
+ 313 313
= 11217 11218
+ 127 5
* 11220 1
+ 9931 59
= 11221 11222
all 11223
spec 80 17 3632
spec 11224 17 11225
spec 11219 5 11226
subst 11201 11202 10988 11216 11227
* 1 17
= 10269 11229
refl 3232
law 11231
subst 11230 2720 9874 9904 11232
subst 11197 11198 10988 11228 11233
refl 10290
law 11235
subst 11196 3232 10988 11234 11236
subst 10973 11189 11144 11194 11237
subst 10973 11144 10985 11188 11238
subst 10973 10985 10975 11143 11239
subst 10973 10975 3235 10981 11240
mp 10291 10971 11241
intro 11242
mp 10294 10363 11243
intro 11244
mp 3210 3632 3632
intro 11246
intro 11247
mp 3212 3632 11248
intro 11249
dne 11250
mp 3210 11245 11251
intro 11252
mp 253 3632 3632
intro 11254
intro 11255
mp 3212 3632 11256
intro 11257
dne 11258
mp 253 11253 11259
intro 11260
mp 3213 11261 3632
mp 10282 3632 11262
intro 11263
gen 11264
mp 3215 10258 11265
intro 11266
dne 11267
intro 11268
intro 11269
intro 11270
gen 11271
gen 11272
gen 11273
gen 11274
mp 3253 10251 11275
intro 11276
* 127 750
s 11278
+ 11279 1
= 11280 3177
imp 11281 89
all 11282
imp 11283 89
+ 3182 11278
= 17 11285
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 11284 11290
imp 11291 89
imp 11292 89
imp 3174 11293
imp 11294 89
imp 11295 89
imp 466 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
= 169 1414
imp 11305 89
all 11306
imp 11307 89
imp 11308 1266
all 11309
all 11310
s 1001
* 11312 5
s 11313
= 358 11314
imp 11315 89
all 11316
imp 11317 89
* 1 11314
+ 11319 127
= 17 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11318 11325
imp 11326 89
imp 11327 89
imp 11311 11328
imp 11329 89
imp 11330 89
imp 466 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 380 11314
imp 11340 89
all 11341
imp 11342 89
+ 11319 112
= 17 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11343 11349
imp 11350 89
imp 11351 89
imp 11311 11352
imp 11353 89
imp 11354 89
imp 466 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 104
imp 11339 11364
= 169 1478
imp 11366 89
all 11367
imp 11368 89
imp 11369 2265
all 11370
all 11371
s 3167
* 11373 5
s 11374
= 358 11375
imp 11376 89
all 11377
imp 11378 89
* 1 11375
+ 11380 127
= 17 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11379 11386
imp 11387 89
imp 11388 89
imp 11372 11389
imp 11390 89
imp 11391 89
imp 466 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
= 380 11375
imp 11401 89
all 11402
imp 11403 89
+ 11380 112
= 17 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11404 11410
imp 11411 89
imp 11412 89
imp 11372 11413
imp 11414 89
imp 11415 89
imp 466 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 104
imp 11400 11425
all 11426
* 5 1469
s 11428
+ 11429 1
= 11430 491
imp 11431 89
all 11432
imp 11433 89
+ 496 11428
= 127 11435
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 11434 11440
imp 11441 89
imp 485 11442
imp 1162 11443
all 11444
all 11445
imp 11446 1233
imp 11447 89
imp 11448 89
imp 466 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11446 1197
imp 11458 89
imp 11459 89
imp 466 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 104
imp 11457 11469
all 11470
all 11471
spec 1249 112 3632
spec 11472 168 11473
spec 11427 1 11474
spec 11365 1921 11475
mp 3202 11476 3632
imp 2194 2281
imp 11478 89
imp 11479 89
imp 466 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
* 112 757
s 11489
+ 11490 1
= 11491 11314
imp 11492 89
all 11493
imp 11494 89
+ 11319 11489
= 17 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 11503 89
imp 11311 11504
imp 11505 89
imp 11506 89
imp 466 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11488 11515
imp 895 2265
all 11517
all 11518
imp 11519 989
imp 11520 89
imp 11521 89
imp 466 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 1005 2265
all 11531
all 11532
* 112 902
s 11534
+ 11535 1
= 11536 1014
imp 11537 89
all 11538
imp 11539 89
+ 1019 11534
= 17 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
imp 11548 89
imp 11533 11549
imp 11550 89
imp 11551 89
imp 466 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11530 11560
all 11561
spec 1042 112 3632
spec 11562 17 11563
spec 11516 5 11564
mp 1244 11565 3632
mp 11304 11477 11566
intro 11567
intro 11568
gen 11569
gen 11570
gen 11571
gen 11572
mp 3209 11277 11573
intro 11574
imp 268 89
mp 3149 3632 3632
intro 11577
intro 11578
mp 3151 3632 11579
intro 11580
dne 11581
mp 3146 3632 3632
intro 11583
intro 11584
mp 3148 11582 11585
intro 11586
dne 11587
mp 3143 3632 3632
intro 11589
intro 11590
mp 3145 11588 11591
intro 11592
dne 11593
mp 3140 3632 3632
intro 11595
intro 11596
mp 3142 11594 11597
intro 11598
dne 11599
mp 3137 3632 3632
intro 11601
intro 11602
mp 3139 11600 11603
intro 11604
dne 11605
mp 2860 11606 3632
mp 2635 11607 3632
mp 2544 11608 3632
mp 2540 11609 3632
refl 1
law 11611
subst 1748 1 750 11610 11612
mp 3116 3632 3632
intro 11614
intro 11615
mp 3118 3632 11616
intro 11617
dne 11618
mp 3113 3632 3632
intro 11620
intro 11621
mp 3115 11619 11622
intro 11623
dne 11624
mp 3110 3632 3632
intro 11626
intro 11627
mp 3112 11625 11628
intro 11629
dne 11630
mp 3107 3632 3632
intro 11632
intro 11633
mp 3109 11631 11634
intro 11635
dne 11636
mp 3104 3632 3632
intro 11638
intro 11639
mp 3106 11637 11640
intro 11641
dne 11642
mp 2860 11643 3632
mp 2635 11644 3632
mp 2544 11645 3632
mp 2540 11646 3632
subst 402 750 1 11613 11647
intro 11648
imp 614 1766
imp 848 11650
spec 214 17 3632
spec 11651 51 11652
mp 1953 11653 3632
= 0 17
imp 11655 89
= 2 112
imp 11657 89
all 11658
imp 11659 89
imp 2531 89
imp 11661 223
imp 97 11662
spec 210 0 3632
spec 11663 17 11664
spec 97 17 3632
mp 11660 11665 11666
refl 0
law 11668
subst 191 0 17 3632 11669
mp 268 3632 11670
intro 11671
mp 11656 11667 11672
mp 274 11654 11673
mp 2540 11649 11674
mp 104 3632 11675
intro 11676
mp 3134 3632 3632
intro 11678
intro 11679
mp 3139 11600 11680
intro 11681
dne 11682
mp 2860 11683 3632
mp 2635 11684 3632
mp 2544 11685 3632
mp 268 11686 3632
subst 1748 1 757 11687 11612
mp 3101 3632 3632
intro 11689
intro 11690
mp 3106 11637 11691
intro 11692
dne 11693
mp 2860 11694 3632
mp 2635 11695 3632
mp 2544 11696 3632
mp 268 11697 3632
subst 402 757 1 11688 11698
mp 104 3632 11699
intro 11700
mp 11576 11677 11701
intro 11702
dne 11703
intro 11704
imp 2296 3629
imp 10698 11706
spec 214 112 3632
spec 11707 51 11708
mp 2008 11709 3632
= 0 112
imp 11711 89
= 2 127
imp 11713 89
all 11714
imp 11715 89
spec 11663 112 11664
spec 97 112 3632
mp 11716 11717 11718
subst 191 0 112 3632 11669
mp 1328 3632 11720
intro 11721
mp 11712 11719 11722
mp 610 11710 11723
mp 2544 11705 11724
mp 104 3632 11725
intro 11726
mp 3131 3632 3632
intro 11728
intro 11729
mp 3142 11594 11730
intro 11731
dne 11732
mp 2860 11733 3632
mp 2635 11734 3632
mp 1328 11735 3632
mp 2540 11736 3632
subst 1748 1 902 11737 11612
mp 3098 3632 3632
intro 11739
intro 11740
mp 3109 11631 11741
intro 11742
dne 11743
mp 2860 11744 3632
mp 2635 11745 3632
mp 1328 11746 3632
mp 2540 11747 3632
subst 402 902 1 11738 11748
intro 11749
mp 2540 11750 11674
mp 104 3632 11751
intro 11752
mp 3127 3632 3632
intro 11754
intro 11755
mp 3145 11588 11756
intro 11757
dne 11758
mp 2860 11759 3632
mp 2635 11760 3632
mp 1328 11761 3632
mp 268 11762 3632
subst 1748 1 935 11763 11612
mp 3093 3632 3632
intro 11765
intro 11766
mp 3112 11625 11767
intro 11768
dne 11769
mp 2860 11770 3632
mp 2635 11771 3632
mp 1328 11772 3632
mp 268 11773 3632
subst 402 935 1 11764 11774
mp 104 3632 11775
intro 11776
mp 11576 11753 11777
intro 11778
dne 11779
mp 104 3632 11780
intro 11781
mp 2636 11727 11782
intro 11783
dne 11784
mp 104 3632 11785
intro 11786
mp 3123 3632 3632
intro 11788
intro 11789
mp 3148 11582 11790
intro 11791
dne 11792
mp 1446 11793 3632
subst 1748 1 3086 11794 11612
mp 3088 3632 3632
intro 11796
intro 11797
mp 3115 11619 11798
intro 11799
dne 11800
mp 1446 11801 3632
subst 402 3086 1 11795 11802
mp 104 3632 11803
intro 11804
mp 2635 11787 11805
intro 11806
dne 11807
mp 104 3632 11808
intro 11809
mp 3121 3632 3632
intro 11811
intro 11812
mp 3151 3632 11813
intro 11814
dne 11815
mp 1445 11816 3632
subst 1748 1 3083 11817 11612
mp 3085 3632 3632
intro 11819
intro 11820
mp 3118 3632 11821
intro 11822
dne 11823
mp 1445 11824 3632
subst 402 3083 1 11818 11825
mp 104 3632 11826
intro 11827
mp 2860 11810 11828
intro 11829
dne 11830
intro 11831
intro 11832
intro 11833
intro 11834
gen 11835
gen 11836
gen 11837
gen 11838
gen 11839
gen 11840
gen 11841
gen 11842
gen 11843
gen 11844
mp 3166 11575 11845
intro 11846
+ 9823 750
= 1 11848
imp 1689 11849
= 1754 3042
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 1753 11855
imp 11856 89
imp 1695 11857
imp 11858 89
imp 11850 11859
imp 11860 89
= 1 3042
imp 1689 11862
= 1754 3558
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 1753 11868
imp 11869 89
imp 1695 11870
imp 11871 89
imp 11863 11872
imp 11873 89
imp 11874 2560
+ 1868 902
= 1 11876
imp 1689 11877
+ 2720 935
= 1754 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 1753 11884
imp 11885 89
imp 1695 11886
imp 11887 89
imp 11878 11888
imp 11889 89
imp 11890 2637
all 11891
imp 10102 11892
spec 2736 750 3632
spec 11893 1416 11894
mp 4901 11895 3632
spec 11875 1 11896
imp 1689 104
= 2617 5
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 2616 11903
imp 11904 89
imp 1695 11905
imp 11906 89
imp 11898 11907
imp 11908 89
imp 2692 269
+ 9880 1
= 11911 3042
imp 11912 89
imp 2701 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 2697 11918
imp 11919 89
imp 11910 11920
imp 11921 89
= 2702 3558
imp 11923 89
imp 2701 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 2697 11929
imp 11930 89
imp 2693 11931
imp 11932 89
imp 11933 11862
spec 2715 11848 3632
spec 11934 5 11935
= 9858 3558
imp 11937 89
imp 336 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 223 11943
imp 11944 89
imp 9857 11945
imp 11946 89
imp 2981 1119
imp 11948 89
imp 11949 89
imp 466 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 1131
spec 1133 450 3632
spec 11959 17 11960
mp 3040 11961 3632
subst 11947 17 51 11962 3632
mp 11922 11936 11963
subst 11909 5 11848 11964 3632
mp 11861 11897 11965
subst 1748 1 750 11966 11612
= 750 2856
imp 5972 11968
imp 2593 11969
= 757 51
= 750 1639
imp 11971 11972
imp 2593 11973
= 902 51
= 750 2789
imp 5972 11976
imp 11975 11977
= 750 1648
imp 11971 11979
imp 11975 11980
imp 11981 89
imp 11978 11982
imp 11983 89
imp 11984 89
imp 11974 11985
imp 11986 89
imp 11987 89
imp 11970 11988
imp 11989 89
= 112 2856
imp 5972 11991
imp 2593 11992
= 112 1639
imp 11971 11994
imp 2593 11995
= 112 2789
imp 5972 11997
imp 11975 11998
= 112 1648
imp 11971 12000
imp 11975 12001
imp 12002 89
imp 11999 12003
imp 12004 89
imp 12005 89
imp 11996 12006
imp 12007 89
imp 12008 89
imp 11993 12009
imp 12010 89
= 127 2852
imp 2593 12012
imp 5797 12013
= 127 2856
imp 11975 12015
imp 5797 12016
= 935 51
= 127 1639
imp 2593 12019
imp 12018 12020
= 127 2789
imp 11975 12022
imp 12018 12023
imp 12024 89
imp 12021 12025
imp 12026 89
imp 12027 89
imp 12017 12028
imp 12029 89
imp 12030 89
imp 12014 12031
imp 12032 89
imp 2593 2867
imp 5797 12034
imp 11975 2872
imp 5797 12036
imp 2593 2877
imp 12018 12038
imp 11975 4153
imp 12018 12040
imp 12041 89
imp 12039 12042
imp 12043 89
imp 12044 89
imp 12037 12045
imp 12046 89
imp 12047 89
imp 12035 12048
imp 12049 89
imp 12050 3629
imp 12033 12051
imp 10107 12052
imp 10150 12053
+ 1469 1
= 12055 51
imp 12056 89
all 12057
imp 12058 89
= 5 2861
imp 5797 12060
imp 2961 12061
= 5 2852
imp 12018 12063
imp 2961 12064
= 1416 51
= 5 2856
imp 5797 12067
imp 12066 12068
= 5 1639
imp 12018 12070
imp 12066 12071
imp 12072 89
imp 12069 12073
imp 12074 89
imp 12075 89
imp 12065 12076
imp 12077 89
imp 12078 89
imp 12062 12079
imp 12080 89
imp 5797 2862
imp 2961 12082
imp 12018 2867
imp 2961 12084
imp 5797 2872
imp 12066 12086
imp 12018 2877
imp 12066 12088
imp 12089 89
imp 12087 12090
imp 12091 89
imp 12092 89
imp 12085 12093
imp 12094 89
imp 12095 89
imp 12083 12096
imp 12097 89
imp 12098 104
imp 12081 12099
imp 10150 12100
imp 12059 12101
all 12102
+ 1390 1
= 12104 51
imp 12105 89
all 12106
imp 12107 89
= 5 3403
imp 268 12109
imp 3638 12110
imp 2540 12060
imp 3638 12112
= 1469 51
imp 268 12063
imp 12114 12115
imp 2540 12067
imp 12114 12117
imp 12118 89
imp 12116 12119
imp 12120 89
imp 12121 89
imp 12113 12122
imp 12123 89
imp 12124 89
imp 12111 12125
imp 12126 89
imp 268 3404
imp 3638 12128
imp 2540 2862
imp 3638 12130
imp 268 2867
imp 12114 12132
imp 2540 2872
imp 12114 12134
imp 12135 89
imp 12133 12136
imp 12137 89
imp 12138 89
imp 12131 12139
imp 12140 89
imp 12141 89
imp 12129 12142
imp 12143 89
imp 12144 104
imp 12127 12145
imp 1953 12146
imp 12108 12147
all 12148
all 12149
= 5 3724
imp 268 12151
imp 1328 12152
imp 2540 12109
imp 1328 12154
imp 268 12060
imp 2544 12156
imp 2540 12063
imp 2544 12158
imp 12159 89
imp 12157 12160
imp 12161 89
imp 12162 89
imp 12155 12163
imp 12164 89
imp 12165 89
imp 12153 12166
imp 12167 89
imp 268 3725
imp 1328 12169
imp 2540 3404
imp 1328 12171
imp 268 2862
imp 2544 12173
imp 2540 2867
imp 2544 12175
imp 12176 89
imp 12174 12177
imp 12178 89
imp 12179 89
imp 12172 12180
imp 12181 89
imp 12182 89
imp 12170 12183
imp 12184 89
imp 12185 104
imp 12168 12186
imp 1953 12187
imp 2008 12188
all 12189
all 12190
all 12191
= 5 3896
imp 268 12193
imp 1328 12194
imp 2540 12151
imp 1328 12196
imp 2544 12110
imp 12198 2551
imp 12199 89
imp 12200 89
imp 12197 12201
imp 12202 89
imp 12203 89
imp 12195 12204
imp 12205 89
imp 268 3897
imp 1328 12207
imp 2540 3725
imp 1328 12209
imp 2544 12128
imp 12211 2572
imp 12212 89
imp 12213 89
imp 12210 12214
imp 12215 89
imp 12216 89
imp 12208 12217
imp 12218 89
imp 12219 104
imp 12206 12220
imp 1953 12221
imp 2008 12222
all 12223
all 12224
all 12225
all 12226
= 5 4069
imp 268 12228
imp 1328 12229
imp 2540 12193
imp 1328 12231
imp 12232 2554
imp 12233 89
imp 12234 89
imp 12230 12235
imp 12236 89
imp 268 4070
imp 1328 12238
imp 2540 3897
imp 1328 12240
imp 12241 2575
imp 12242 89
imp 12243 89
imp 12239 12244
imp 12245 89
imp 12246 104
imp 12237 12247
imp 1953 12248
imp 2008 12249
all 12250
all 12251
all 12252
all 12253
all 12254
imp 268 6980
imp 1328 12256
imp 12257 2557
imp 12258 89
imp 1328 6931
imp 12260 2578
imp 12261 89
imp 12262 104
imp 12259 12263
imp 1953 12264
imp 2008 12265
all 12266
all 12267
all 12268
all 12269
all 12270
all 12271
spec 2591 2856 3632
spec 12272 1639 12273
spec 12255 2789 12274
spec 12227 1648 12275
spec 12192 902 12276
spec 12150 757 12277
spec 12103 112 12278
spec 12054 750 12279
mp 10107 12280 3632
mp 10102 12281 3632
= 3558 0
= 112 7775
imp 12283 12284
= 3042 0
* 2789 902
= 112 12287
imp 12286 12288
imp 12283 89
imp 12286 89
imp 12291 11993
imp 12290 12292
imp 12291 11996
imp 12290 12294
imp 12291 11999
imp 12290 12296
imp 12291 12002
imp 12290 12298
imp 12299 89
imp 12297 12300
imp 12301 89
imp 12302 89
imp 12295 12303
imp 12304 89
imp 12305 89
imp 12293 12306
imp 12307 89
imp 12308 89
imp 12289 12309
imp 12310 89
imp 12311 89
imp 12285 12312
imp 12313 89
= 757 3042
imp 1689 12315
= 5785 3558
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 5784 12321
imp 12322 89
imp 1695 12323
imp 12324 89
imp 12316 12325
imp 12326 89
= 902 3558
imp 1689 12328
= 5925 4801
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
imp 5924 12334
imp 12335 89
imp 1695 12336
imp 12337 89
imp 12329 12338
imp 12339 89
= 935 4801
imp 1689 12341
= 6081 2926
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 6080 12347
imp 12348 89
imp 1695 12349
imp 12350 89
imp 12342 12351
imp 12352 89
= 4801 0
= 1 7928
imp 12354 12355
* 1639 935
= 1 12357
imp 12283 12358
imp 12354 89
imp 12290 12035
imp 12360 12361
imp 12290 12037
imp 12360 12363
imp 12290 12039
imp 12360 12365
imp 12290 12041
imp 12360 12367
imp 12368 89
imp 12366 12369
imp 12370 89
imp 12371 89
imp 12364 12372
imp 12373 89
imp 12374 89
imp 12362 12375
imp 12376 89
imp 12377 89
imp 12359 12378
imp 12379 89
imp 12380 89
imp 12356 12381
imp 12382 89
imp 12383 12050
imp 12340 12384
imp 12353 12385
imp 4518 12386
= 1416 2926
imp 1689 12388
= 6225 2913
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 6224 12394
imp 12395 89
imp 1695 12396
imp 12397 89
imp 12389 12398
imp 12399 89
= 5 4801
imp 1689 12401
= 2617 2926
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 2616 12407
imp 12408 89
imp 1695 12409
imp 12410 89
imp 12402 12411
imp 12412 89
= 2926 0
imp 12414 2854
* 2856 1416
= 1 12416
imp 12354 12417
imp 12414 89
imp 2961 2863
imp 12360 12420
imp 12419 12421
imp 2961 2868
imp 12360 12423
imp 12419 12424
imp 12066 2873
imp 12360 12426
imp 12419 12427
imp 12066 2878
imp 12360 12429
imp 12419 12430
imp 12431 89
imp 12428 12432
imp 12433 89
imp 12434 89
imp 12425 12435
imp 12436 89
imp 12437 89
imp 12422 12438
imp 12439 89
imp 12440 89
imp 12418 12441
imp 12442 89
imp 12443 89
imp 12415 12444
imp 12445 89
imp 12429 89
imp 12426 12447
imp 12448 89
imp 12449 89
imp 12423 12450
imp 12451 89
imp 12452 89
imp 12420 12453
imp 12454 89
imp 12446 12455
imp 12413 12456
imp 12400 12457
imp 4605 12458
all 12459
= 17 2913
imp 1689 12461
= 2600 3452
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 2599 12467
imp 12468 89
imp 1695 12469
imp 12470 89
imp 12462 12471
imp 12472 89
= 5 2926
imp 1689 12474
= 2617 2913
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 2616 12480
imp 12481 89
imp 1695 12482
imp 12483 89
imp 12475 12484
imp 12485 89
= 2913 0
imp 12487 3398
imp 12414 3401
imp 12487 89
imp 12419 3406
imp 12490 12491
imp 12419 3410
imp 12490 12493
imp 12419 3414
imp 12490 12495
imp 12419 3418
imp 12490 12497
imp 12498 89
imp 12496 12499
imp 12500 89
imp 12501 89
imp 12494 12502
imp 12503 89
imp 12504 89
imp 12492 12505
imp 12506 89
imp 12507 89
imp 12489 12508
imp 12509 89
imp 12510 89
imp 12488 12511
imp 12512 89
imp 3418 89
imp 3414 12514
imp 12515 89
imp 12516 89
imp 3410 12517
imp 12518 89
imp 12519 89
imp 3406 12520
imp 12521 89
imp 12513 12522
imp 12486 12523
imp 12473 12524
imp 4679 12525
all 12526
all 12527
= 17 3452
imp 1689 12529
= 2600 3771
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 2599 12535
imp 12536 89
imp 1695 12537
imp 12538 89
imp 12530 12539
imp 12540 89
= 3452 0
imp 12542 3719
imp 1328 3722
imp 12542 89
imp 2636 3727
imp 12545 12546
imp 2636 3731
imp 12545 12548
imp 2636 3734
imp 12545 12550
imp 2636 3737
imp 12545 12552
imp 12553 89
imp 12551 12554
imp 12555 89
imp 12556 89
imp 12549 12557
imp 12558 89
imp 12559 89
imp 12547 12560
imp 12561 89
imp 12562 89
imp 12544 12563
imp 12564 89
imp 12565 89
imp 12543 12566
imp 12567 89
imp 3737 89
imp 3734 12569
imp 12570 89
imp 12571 89
imp 3731 12572
imp 12573 89
imp 12574 89
imp 3727 12575
imp 12576 89
imp 12568 12577
imp 2628 12578
imp 12541 12579
imp 4741 12580
all 12581
all 12582
all 12583
= 3896 0
imp 1446 3891
imp 1328 3894
imp 2636 3899
imp 2635 12588
imp 2636 3903
imp 2635 12590
imp 2636 3906
imp 2635 12592
imp 2636 3909
imp 2635 12594
imp 12595 89
imp 12593 12596
imp 12597 89
imp 12598 89
imp 12591 12599
imp 12600 89
imp 12601 89
imp 12589 12602
imp 12603 89
imp 12604 89
imp 12587 12605
imp 12606 89
imp 12607 89
imp 12586 12608
imp 12609 89
imp 3909 89
imp 3906 12611
imp 12612 89
imp 12613 89
imp 3903 12614
imp 12615 89
imp 12616 89
imp 3899 12617
imp 12618 89
imp 12610 12619
imp 2628 12620
imp 2611 12621
imp 12585 12622
all 12623
all 12624
all 12625
all 12626
= 4069 0
imp 1446 4064
imp 1328 4067
imp 2636 4072
imp 2635 12631
imp 2636 4076
imp 2635 12633
imp 2636 4079
imp 2635 12635
imp 12636 2655
imp 12637 89
imp 12638 89
imp 12634 12639
imp 12640 89
imp 12641 89
imp 12632 12642
imp 12643 89
imp 12644 89
imp 12630 12645
imp 12646 89
imp 12647 89
imp 12629 12648
imp 12649 89
imp 4079 2670
imp 12651 89
imp 12652 89
imp 4076 12653
imp 12654 89
imp 12655 89
imp 4072 12656
imp 12657 89
imp 12650 12658
imp 2628 12659
imp 2611 12660
imp 12628 12661
all 12662
all 12663
all 12664
all 12665
all 12666
= 4230 0
imp 1446 4225
imp 2636 4233
imp 2635 12670
imp 2636 4237
imp 2635 12672
imp 12673 2658
imp 12674 89
imp 12675 89
imp 12671 12676
imp 12677 89
imp 12678 89
imp 2634 12679
imp 12680 89
imp 12681 89
imp 12669 12682
imp 12683 89
imp 4237 2673
imp 12685 89
imp 12686 89
imp 4233 12687
imp 12688 89
imp 12684 12689
imp 2628 12690
imp 2611 12691
imp 12668 12692
all 12693
all 12694
all 12695
all 12696
all 12697
all 12698
= 4357 0
imp 2636 4360
imp 2635 12701
imp 12702 2661
imp 12703 89
imp 12704 89
imp 2634 12705
imp 12706 89
imp 12707 89
imp 2631 12708
imp 12709 89
imp 4360 2676
imp 12711 89
imp 12710 12712
imp 2628 12713
imp 2611 12714
imp 12700 12715
all 12716
all 12717
all 12718
all 12719
all 12720
all 12721
all 12722
spec 2690 2856 3632
spec 12723 1639 12724
spec 12699 2789 12725
spec 12667 1648 12726
spec 12627 3558 12727
spec 12584 3042 12728
spec 12528 902 12729
spec 12460 757 12730
spec 12387 112 12731
mp 4428 12732 3632
= 3558 3558
imp 12734 89
imp 5924 12735
imp 12736 89
+ 3825 1
= 12738 4801
imp 12739 89
imp 1753 12740
imp 12741 89
= 1 4801
imp 1689 12743
= 1754 2926
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 1753 12749
imp 12750 89
imp 1695 12751
imp 12752 89
imp 12744 12753
imp 12754 89
imp 12742 12755
= 10644 2926
imp 12757 89
imp 1753 12758
imp 12759 89
= 1 2926
imp 1689 12761
= 1754 2913
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 1753 12767
imp 12768 89
imp 1695 12769
imp 12770 89
imp 12762 12771
imp 12772 89
imp 12760 12773
all 12774
= 254 2913
imp 12776 89
imp 253 12777
imp 12778 89
= 1 2913
imp 268 12780
= 314 3452
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 253 12786
imp 12787 89
imp 274 12788
imp 12789 89
imp 12781 12790
imp 12791 89
imp 12779 12792
all 12793
all 12794
spec 329 3558 3632
spec 12795 450 12796
spec 12775 1390 12797
spec 12756 902 12798
= 10146 5
imp 12800 89
all 12801
imp 12802 89
= 5944 6
imp 12804 89
all 12805
imp 12806 89
imp 12803 12807
spec 175 902 3632
spec 12808 51 12809
mp 10107 12810 3632
mp 5924 3632 12811
refl 3558
law 12813
mp 12734 12812 12814
intro 12815
mp 12737 12799 12816
mp 12340 12733 12817
= 3042 3042
imp 12819 89
imp 5784 12820
imp 12821 89
+ 3557 1
= 12823 3558
imp 12824 89
imp 1753 12825
imp 12826 89
= 1 3558
imp 1689 12828
= 1754 4801
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 1753 12834
imp 12835 89
imp 1695 12836
imp 12837 89
imp 12829 12838
imp 12839 89
imp 12827 12840
= 10644 4801
imp 12842 89
imp 1753 12843
imp 12844 89
imp 12845 12755
all 12846
= 254 2926
imp 12848 89
imp 253 12849
imp 12850 89
imp 268 12761
= 314 2913
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 253 12857
imp 12858 89
imp 274 12859
imp 12860 89
imp 12852 12861
imp 12862 89
imp 12851 12863
all 12864
all 12865
spec 329 3042 3632
spec 12866 450 12867
spec 12847 1469 12868
spec 12841 757 12869
= 10103 5
imp 12871 89
all 12872
imp 12873 89
= 2738 6
imp 12875 89
all 12876
imp 12877 89
imp 12874 12878
spec 175 757 3632
spec 12879 51 12880
mp 10102 12881 3632
mp 5784 3632 12882
refl 3042
law 12884
mp 12819 12883 12885
intro 12886
mp 12822 12870 12887
mp 12327 12818 12888
= 112 935
imp 1689 12890
= 1701 1416
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 1699 12896
imp 12897 89
imp 1695 12898
imp 12899 89
imp 12891 12900
imp 12901 89
imp 2692 5797
* 51 1416
+ 12904 1
= 12905 1416
imp 12906 89
imp 2701 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 2697 12912
imp 12913 89
imp 12903 12914
imp 12915 89
imp 2692 12286
* 51 3558
+ 12918 1
= 12919 3558
imp 12920 89
imp 2701 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 2697 12926
imp 12927 89
imp 12917 12928
imp 12929 89
imp 2692 12283
* 51 4801
+ 12932 1
= 12933 4801
imp 12934 89
imp 2701 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 2697 12940
imp 12941 89
imp 12931 12942
imp 12943 89
imp 2981 509
imp 12945 89
imp 12946 89
imp 466 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 2692 12354
* 51 2926
+ 12957 1
= 12958 2926
imp 12959 89
imp 2701 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 2697 12965
imp 12966 89
imp 12956 12967
imp 12968 89
imp 2692 2961
* 51 1469
+ 12971 1
= 12972 1469
imp 12973 89
imp 2701 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 2697 12979
imp 12980 89
imp 12970 12981
imp 12982 89
imp 1689 2962
= 1754 1469
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 1753 12989
imp 12990 89
imp 1695 12991
imp 12992 89
imp 12984 12993
imp 12994 89
imp 12995 12383
imp 12340 12996
imp 12353 12997
imp 12983 12998
imp 12944 12999
imp 12969 13000
imp 12955 13001
imp 2692 12414
* 51 2913
+ 13004 1
= 13005 2913
imp 13006 89
imp 2701 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 2697 13012
imp 13013 89
imp 13003 13014
imp 13015 89
imp 2692 3638
* 51 1390
+ 13018 1
= 13019 1390
imp 13020 89
imp 2701 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 2697 13026
imp 13027 89
imp 13017 13028
imp 13029 89
imp 1689 3639
= 1754 1390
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
imp 13042 12446
imp 12413 13043
imp 12400 13044
imp 13030 13045
imp 12969 13046
imp 13016 13047
imp 12955 13048
all 13049
imp 2692 12487
* 51 3452
+ 13052 1
= 13053 3452
imp 13054 89
imp 2701 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 2697 13060
imp 13061 89
imp 13051 13062
imp 13063 89
imp 2692 3807
* 51 1648
+ 13066 1
= 13067 1648
imp 13068 89
imp 2701 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 2697 13074
imp 13075 89
imp 13065 13076
imp 13077 89
imp 7728 12513
imp 12486 13079
imp 12473 13080
imp 13078 13081
imp 13016 13082
imp 13064 13083
imp 12955 13084
all 13085
all 13086
imp 2692 12542
* 51 3771
+ 13089 1
= 13090 3771
imp 13091 89
imp 2701 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 2697 13097
imp 13098 89
imp 13088 13099
imp 13100 89
imp 2692 1328
* 51 127
+ 13103 1
= 13104 2789
imp 13105 89
imp 2701 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 2697 13111
imp 13112 89
imp 13102 13113
imp 13114 89
= 5 2913
imp 1689 13116
= 2617 3452
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 2616 13122
imp 13123 89
imp 1695 13124
imp 13125 89
imp 13117 13126
imp 13127 89
imp 12487 3722
imp 12490 3727
imp 12545 13130
imp 12490 3731
imp 12545 13132
imp 12490 3734
imp 12545 13134
imp 12490 3737
imp 12545 13136
imp 13137 89
imp 13135 13138
imp 13139 89
imp 13140 89
imp 13133 13141
imp 13142 89
imp 13143 89
imp 13131 13144
imp 13145 89
imp 13146 89
imp 13129 13147
imp 13148 89
imp 13149 89
imp 12543 13150
imp 13151 89
imp 2851 13152
imp 13128 13153
imp 12541 13154
imp 13115 13155
imp 13064 13156
imp 13101 13157
imp 12955 13158
all 13159
all 13160
all 13161
= 3771 0
imp 2692 13163
* 51 4834
+ 13165 1
= 13166 4834
imp 13167 89
imp 2701 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 2697 13173
imp 13174 89
imp 13164 13175
imp 13176 89
imp 2692 1446
* 51 359
+ 13179 1
= 13180 3771
imp 13181 89
imp 2701 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 2697 13187
imp 13188 89
imp 13178 13189
imp 13190 89
= 13104 1639
imp 13192 89
imp 2701 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 2697 13198
imp 13199 89
imp 13102 13200
imp 13201 89
= 17 3771
imp 1689 13203
= 2600 4834
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 2599 13209
imp 13210 89
imp 1695 13211
imp 13212 89
imp 13204 13213
imp 13214 89
imp 13163 3891
imp 13163 89
imp 13217 3900
imp 13217 3904
imp 13217 3907
imp 13217 3910
imp 13221 89
imp 13220 13222
imp 13223 89
imp 13224 89
imp 13219 13225
imp 13226 89
imp 13227 89
imp 13218 13228
imp 13229 89
imp 13230 89
imp 3895 13231
imp 13232 89
imp 13233 89
imp 13216 13234
imp 13235 89
imp 2851 13236
imp 2839 13237
imp 13215 13238
imp 13202 13239
imp 13191 13240
imp 13177 13241
imp 12955 13242
all 13243
all 13244
all 13245
all 13246
imp 2692 1445
+ 8626 1
= 13249 4902
imp 13250 89
imp 2701 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 2697 13256
imp 13257 89
imp 13248 13258
imp 13259 89
= 13180 4834
imp 13261 89
imp 2701 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 2697 13267
imp 13268 89
imp 13178 13269
imp 13270 89
= 13104 2856
imp 13272 89
imp 2701 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 2697 13278
imp 13279 89
imp 13102 13280
imp 13281 89
imp 13282 4102
imp 13271 13283
imp 13260 13284
imp 12955 13285
all 13286
all 13287
all 13288
all 13289
all 13290
= 2738 453
imp 13292 89
all 13293
imp 13294 89
+ 458 935
= 17 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 13295 13301
imp 13302 89
imp 13303 89
imp 2981 13304
imp 13305 89
imp 13306 89
imp 466 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
= 2774 5907
imp 13316 89
imp 2772 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 2768 13322
imp 13323 89
imp 2764 13324
imp 13325 89
= 2788 4902
imp 13327 89
imp 2772 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 2768 13333
imp 13334 89
imp 2786 13335
imp 13336 89
imp 13337 5024
imp 13326 13338
imp 13315 13339
all 13340
all 13341
all 13342
all 13343
all 13344
all 13345
= 2774 6063
imp 13347 89
imp 2772 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 2768 13353
imp 13354 89
imp 2764 13355
imp 13356 89
= 2788 5907
imp 13358 89
imp 2772 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 2768 13364
imp 13365 89
imp 2786 13366
imp 13367 89
imp 4988 4390
imp 13368 13369
imp 13357 13370
imp 2762 13371
all 13372
all 13373
all 13374
all 13375
all 13376
all 13377
all 13378
spec 13379 0 3632
spec 13346 51 13380
spec 13291 3558 13381
spec 13247 3042 13382
spec 13162 935 13383
spec 13087 902 13384
spec 13050 757 13385
spec 13002 112 13386
spec 520 450 3632
mp 12955 13387 13388
+ 12918 0
= 13390 3558
imp 13391 89
imp 2697 13392
imp 13393 89
imp 12937 12969
= 2702 2926
imp 13396 89
imp 2701 13397
imp 13398 89
= 11911 2913
imp 13400 89
imp 2701 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 2697 13406
imp 13407 89
imp 11910 13408
imp 13409 89
imp 13399 13410
all 13411
= 280 3452
imp 13413 89
imp 278 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 274 13419
imp 13420 89
imp 270 13421
imp 13422 89
imp 12779 13423
all 13424
all 13425
spec 295 3558 3632
spec 13426 51 13427
spec 13412 3558 13428
spec 13395 0 13429
spec 229 0 3632
mp 2697 3632 13431
+ 12932 0
= 13433 1
+ 1390 1390
+ 902 13435
= 4801 1
+ 13435 902
+ 1648 1648
+ 13439 935
= 13440 1
+ 902 1390
+ 1390 13442
+ 1648 10103
+ 1648 1
+ 935 13445
= 13444 13446
+ 2789 8
+ 2789 1
+ 5 13449
= 13448 13450
all 13451
spec 34 1390 3632
spec 13452 902 13453
spec 13447 1390 13454
+ 1390 902
+ 1390 13456
+ 1648 1649
= 13458 13445
+ 1 1648
= 13445 13460
spec 15 1390 3632
spec 13461 902 13462
refl 13457
law 13464
subst 13459 13456 13442 13463 13465
+ 13439 1
+ 1648 13445
= 13467 13468
+ 2789 5
+ 13470 1
= 13471 13448
all 13472
spec 23 1390 3632
spec 13473 1390 13474
spec 13469 902 13475
subst 13441 13457 13443 13466 13476
subst 13441 13443 13436 13455 13477
+ 1 935
= 4801 13479
= 3825 1
* 8622 1390
* 8622 1648
= 13483 1
+ 13018 13018
+ 13066 13066
= 13486 1
+ 1390 13018
+ 1648 13066
= 13489 13445
spec 56 1390 3632
refl 13488
law 13492
subst 13490 13018 1390 13491 13493
+ 1 13066
= 13486 13495
refl 13485
law 13497
subst 13496 13018 1390 13491 13498
subst 13487 13488 13435 13494 13499
spec 8646 1390 8653
subst 13484 13485 13435 13500 13501
* 1 1648
= 3825 13503
refl 3557
law 13505
subst 13504 450 8622 8673 13506
subst 13481 13482 13435 13502 13507
subst 13480 3557 13435 13508 12814
subst 13437 13438 13436 13478 13509
subst 12743 3558 13436 13510 12814
+ 13436 0
add0 13436
law 13513
= 13433 10835
= 12932 1
* 51 13436
+ 935 13439
* 51 13518
= 13519 1
* 51 902
* 51 13435
+ 13521 13522
* 51 935
* 51 13439
+ 13524 13525
= 13526 1
+ 902 13522
+ 935 13525
= 13529 10103
= 13525 1
* 51 13445
+ 13066 55
= 13532 13533
spec 10808 1390 10809
spec 13534 1390 13535
subst 13531 13485 13435 13500 13536
refl 13528
law 13538
subst 13530 13522 13435 13537 13539
+ 1 13525
= 13526 13541
spec 56 902 3632
refl 13523
law 13544
subst 13542 13521 902 13543 13545
subst 13527 13528 13436 13540 13546
* 51 10103
+ 13524 55
= 13548 13549
spec 10808 902 10809
spec 13550 13435 13551
subst 13520 13523 13436 13547 13552
= 12932 55
refl 12918
law 13555
subst 13554 3558 13436 13510 13556
subst 13516 13517 13436 13553 13557
refl 13390
law 13559
subst 13515 12918 13436 13558 13560
subst 13434 13512 13436 13514 13561
subst 13434 13436 3558 13511 13562
mp 13391 13432 13563
intro 13564
mp 13394 13430 13565
mp 12944 13389 13566
* 51 3042
+ 13568 0
= 13569 3042
imp 13570 89
imp 2697 13571
imp 13572 89
imp 12923 12944
= 2702 4801
imp 13575 89
imp 2701 13576
imp 13577 89
= 11911 2926
imp 13579 89
imp 2701 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 2697 13585
imp 13586 89
imp 11910 13587
imp 13588 89
imp 13578 13589
all 13590
= 280 2913
imp 13592 89
imp 278 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 274 13598
imp 13599 89
imp 270 13600
imp 13601 89
imp 12851 13602
all 13603
all 13604
spec 295 3042 3632
spec 13605 51 13606
spec 13591 3042 13607
spec 13574 0 13608
= 13390 1
+ 1469 1469
+ 757 13611
= 3558 1
+ 13611 757
= 13438 1
+ 757 1469
+ 1469 13616
+ 1390 10098
+ 902 12104
= 13618 13619
+ 1648 8
+ 5 13445
= 13621 13622
all 13623
spec 34 1469 3632
spec 13624 757 13625
spec 13620 1469 13626
+ 1469 757
+ 1469 13628
= 13457 12104
+ 1 1390
= 12104 13631
spec 15 1469 3632
spec 13632 757 13633
refl 13629
law 13635
subst 13630 13628 13616 13634 13636
+ 13435 1
+ 1390 12104
= 13638 13639
+ 1648 5
+ 13641 1
= 13642 13621
all 13643
spec 23 1469 3632
spec 13644 1469 13645
spec 13640 757 13646
subst 13615 13629 13617 13637 13647
subst 13615 13617 13612 13627 13648
+ 1 902
= 3558 13650
= 3557 1
* 8622 1469
= 13482 1
+ 12971 12971
= 13485 1
+ 1469 12971
= 13488 12104
spec 56 1469 3632
refl 13657
law 13660
subst 13658 12971 1469 13659 13661
+ 1 13018
= 13485 13663
refl 13655
law 13665
subst 13664 12971 1469 13659 13666
subst 13656 13657 13611 13662 13667
spec 8646 1469 8653
subst 13654 13655 13611 13668 13669
* 1 1390
= 3557 13671
refl 3041
law 13673
subst 13672 450 8622 8673 13674
subst 13652 13653 13611 13670 13675
subst 13651 3041 13611 13676 12885
subst 13613 13614 13612 13649 13677
subst 12828 3042 13612 13678 12885
+ 13612 0
add0 13612
law 13681
= 13390 10835
= 12918 1
* 51 13612
= 13517 1
* 51 13611
+ 8628 13687
= 13523 1
+ 757 13687
= 13528 10098
= 13522 1
* 51 12104
+ 13018 55
= 13693 13694
spec 10808 1469 10809
spec 13695 1469 13696
subst 13692 13655 13611 13668 13697
refl 13690
law 13699
subst 13691 13687 13611 13698 13700
+ 1 13522
= 13523 13702
spec 56 757 3632
refl 13688
law 13705
subst 13703 8628 757 13704 13706
subst 13689 13690 13612 13701 13707
* 51 10098
+ 13521 55
= 13709 13710
spec 10808 757 10809
spec 13711 13611 13712
subst 13686 13688 13612 13708 13713
= 12918 55
refl 13568
law 13716
subst 13715 3042 13612 13678 13717
subst 13684 13685 13612 13714 13718
refl 13569
law 13720
subst 13683 13568 13612 13719 13721
subst 13610 13680 13612 13682 13722
subst 13610 13612 3042 13679 13723
mp 13570 13432 13724
intro 13725
mp 13573 13609 13726
mp 12930 13567 13727
+ 13524 0
= 13729 935
imp 13730 89
imp 2697 13731
imp 13732 89
imp 12909 12983
= 2702 1469
imp 13735 89
imp 2701 13736
imp 13737 89
= 11911 1390
imp 13739 89
imp 2701 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 2697 13745
imp 13746 89
imp 11910 13747
imp 13748 89
imp 13738 13749
all 13750
= 254 1390
imp 13752 89
imp 253 13753
imp 13754 89
= 280 1648
imp 13756 89
imp 278 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 274 13762
imp 13763 89
imp 270 13764
imp 13765 89
imp 13755 13766
all 13767
all 13768
spec 295 935 3632
spec 13769 51 13770
spec 13751 935 13771
spec 13734 0 13772
+ 12904 0
= 13774 1
+ 935 0
add0 935
law 13777
= 13774 10835
spec 56 935 3632
refl 13729
law 13781
subst 13779 13524 935 13780 13782
subst 13775 13776 935 13778 13783
mp 13730 13432 13784
intro 13785
mp 13733 13773 13786
mp 12916 13728 13787
mp 12340 13788 12817
mp 12327 13789 12888
= 13180 1416
imp 13791 89
imp 2701 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 2697 13797
imp 13798 89
imp 13178 13799
imp 13800 89
imp 13738 89
all 13802
imp 13803 89
imp 2697 13804
imp 13805 89
imp 2693 13806
imp 13807 89
imp 13808 2962
spec 2715 935 3632
spec 13809 127 13810
= 8993 1469
imp 13812 89
imp 336 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 223 13818
imp 13819 89
imp 8992 13820
imp 13821 89
spec 11959 359 11960
mp 3005 13823 3632
subst 13822 359 51 13824 3632
mp 13801 13811 13825
subst 9753 127 935 13826 3632
mp 12902 13790 13827
mp 12314 12889 13828
mp 12011 12282 13829
mp 11990 13830 3632
subst 3629 750 1 11967 13831
intro 13832
intro 13833
intro 13834
intro 13835
intro 13836
intro 13837
gen 13838
gen 13839
gen 13840
gen 13841
gen 13842
gen 13843
intro 13844
intro 13845
intro 13846
intro 13847
intro 13848
intro 13849
intro 13850
gen 13851
gen 13852
gen 13853
gen 13854
gen 13855
gen 13856
gen 13857
gen 13858
gen 13859
gen 13860
gen 13861
mp 3082 11847 13862
intro 13863
= 17 2717
imp 1689 13865
= 2600 2721
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 2599 13871
imp 13872 89
imp 1695 13873
imp 13874 89
imp 13866 13875
imp 13876 89
= 5 2721
imp 1689 13878
+ 3227 127
= 2617 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 2616 13885
imp 13886 89
imp 1695 13887
imp 13888 89
imp 13879 13889
imp 13890 89
= 1 2721
imp 1689 13892
= 1754 13880
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 1753 13898
imp 13899 89
imp 1695 13900
imp 13901 89
imp 13893 13902
imp 13903 89
imp 13904 104
imp 13891 13905
= 5 13880
imp 1689 13907
+ 3234 359
= 2617 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 2616 13914
imp 13915 89
imp 1695 13916
imp 13917 89
imp 13908 13918
imp 13919 89
= 1 13880
imp 1689 13921
= 1754 13909
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 1753 13927
imp 13928 89
imp 1695 13929
imp 13930 89
imp 13922 13931
imp 13932 89
imp 13933 104
imp 13920 13934
all 13935
= 5 13909
imp 268 13937
+ 10125 750
= 1051 13939
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 952 13944
imp 13945 89
imp 274 13946
imp 13947 89
imp 13938 13948
imp 13949 89
= 1 13909
imp 268 13951
= 314 13939
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 253 13957
imp 13958 89
imp 274 13959
imp 13960 89
imp 13952 13961
imp 13962 89
imp 13963 104
imp 13950 13964
all 13965
all 13966
spec 1067 2717 3632
spec 13967 450 13968
spec 13936 1 13969
spec 13906 17 13970
mp 2732 13971 3632
= 2717 2717
imp 13973 89
imp 2599 13974
imp 13975 89
= 10649 2721
imp 13977 89
imp 1753 13978
imp 13979 89
imp 13980 13904
= 10644 13880
imp 13982 89
imp 1753 13983
imp 13984 89
imp 13985 13933
all 13986
= 254 13909
imp 13988 89
imp 253 13989
imp 13990 89
imp 13991 13963
all 13992
all 13993
spec 329 2717 3632
spec 13994 450 13995
spec 13987 5 13996
spec 13981 17 13997
imp 848 7536
spec 175 17 3632
spec 13999 51 14000
mp 1953 14001 3632
mp 2599 3632 14002
refl 2717
law 14004
mp 13973 14003 14005
intro 14006
mp 13976 13998 14007
mp 13877 13972 14008
intro 14009
gen 14010
intro 14011
gen 14012
gen 14013
mp 2737 13864 14014
intro 14015
= 11911 17
imp 14017 89
imp 2701 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 2697 14023
imp 14024 89
imp 11910 14025
imp 14026 89
= 11911 112
imp 14028 89
imp 2701 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 2697 14034
imp 14035 89
imp 11910 14036
imp 14037 89
= 2702 112
imp 14039 89
imp 2701 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 2697 14045
imp 14046 89
imp 2693 14047
imp 14048 89
imp 14049 104
imp 14038 14050
= 11911 127
imp 14052 89
imp 2701 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 2697 14058
imp 14059 89
imp 11910 14060
imp 14061 89
= 2702 127
imp 14063 89
imp 2701 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 2697 14069
imp 14070 89
imp 2693 14071
imp 14072 89
imp 14073 104
imp 14062 14074
all 14075
imp 1638 104
imp 2463 14077
all 14078
all 14079
spec 1086 5 3632
spec 14080 51 14081
spec 14076 1 14082
spec 14051 5 14083
mp 2713 14084 3632
+ 452 0
= 14086 5
imp 14087 89
imp 2697 14088
imp 14089 89
imp 2692 268
+ 9882 1
= 14092 112
imp 14093 89
imp 2701 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 2697 14099
imp 14100 89
imp 14091 14101
imp 14102 89
imp 14020 14103
imp 14042 14062
all 14105
imp 3213 2463
all 14107
all 14108
spec 295 5 3632
spec 14109 51 14110
spec 14106 5 14111
spec 14104 0 14112
+ 9880 0
= 14114 1
add0 5
law 14116
= 14114 10835
spec 56 5 3632
refl 14086
law 14120
subst 14118 452 5 14119 14121
subst 14115 10837 5 14117 14122
mp 14087 13432 14123
intro 14124
mp 14090 14113 14125
mp 14027 14085 14126
intro 14127
gen 14128
gen 14129
mp 2716 14016 14130
intro 14131
mp 2666 3632 3632
intro 14133
intro 14134
mp 2668 3632 14135
intro 14136
dne 14137
mp 2663 3632 3632
intro 14139
intro 14140
mp 2665 14138 14141
intro 14142
dne 14143
mp 2641 3632 3632
intro 14145
intro 14146
mp 2662 14144 14147
intro 14148
dne 14149
mp 2635 14150 3632
mp 2636 14151 3632
mp 268 14152 3632
mp 269 14153 3632
mp 2637 3632 14154
intro 14155
= 8701 935
refl 17
law 14158
subst 311 17 0 3632 14159
* 757 0
= 14161 1
refl 902
law 14163
subst 2965 902 0 3632 14164
mul0 750
law 14166
subst 14162 0 902 14165 14167
subst 14157 0 17 14160 14168
mp 2634 3632 3632
intro 14170
intro 14171
mp 2665 14138 14172
intro 14173
dne 14174
mp 1328 14175 3632
subst 104 2632 902 14169 14176
mp 2637 3632 14177
intro 14178
mp 2636 14156 14179
intro 14180
dne 14181
mp 2637 3632 14182
intro 14183
= 8706 935
refl 5
law 14186
subst 331 5 0 3632 14187
* 902 0
= 14189 1
mul0 757
law 14191
subst 14190 0 902 14165 14192
subst 14185 0 5 14188 14193
mp 2631 3632 3632
intro 14195
intro 14196
mp 2668 3632 14197
intro 14198
dne 14199
mp 1446 14200 3632
subst 104 2629 902 14194 14201
mp 2637 3632 14202
intro 14203
mp 2635 14184 14204
intro 14205
dne 14206
intro 14207
intro 14208
mp 2639 3632 14209
mp 2660 3632 3632
intro 14211
intro 14212
mp 2662 14144 14213
intro 14214
dne 14215
mp 2646 3632 3632
intro 14217
intro 14218
mp 2659 14216 14219
intro 14220
dne 14221
mp 2635 14222 3632
mp 2636 14223 3632
mp 268 14224 3632
mp 2642 14225 3632
mp 2560 3632 14226
intro 14227
= 0 51
imp 223 11661
spec 189 0 3632
spec 14230 51 14231
mp 2697 14232 13431
imp 1689 269
= 2617 0
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 2616 14239
imp 14240 89
imp 1695 14241
imp 14242 89
imp 14234 14243
imp 14244 89
imp 1689 191
= 1754 0
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 1753 14251
imp 14252 89
imp 1695 14253
imp 14254 89
imp 14246 14255
imp 14256 89
imp 14257 191
spec 2495 450 3632
spec 14258 5 14259
imp 1689 402
= 2600 5
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 2599 14266
imp 14267 89
imp 1695 14268
imp 14269 89
imp 14261 14270
imp 14271 89
subst 14272 112 0 3632 3632
mp 14245 14260 14273
subst 331 5 0 14274 14187
subst 2531 5 51 3632 14275
mp 14229 14233 14276
intro 14277
dne 14278
mp 2560 3632 14279
intro 14280
mp 2636 14228 14281
intro 14282
dne 14283
mp 2560 3632 14284
intro 14285
= 8706 902
subst 331 5 51 3632 14187
spec 53 757 3632
subst 14287 51 5 14288 14289
subst 104 2629 757 14290 14201
mp 2560 3632 14291
intro 14292
mp 2635 14286 14293
intro 14294
dne 14295
intro 14296
intro 14297
mp 2644 3632 14298
mp 2657 3632 3632
intro 14300
intro 14301
mp 2659 14216 14302
intro 14303
dne 14304
mp 2650 3632 3632
intro 14306
intro 14307
mp 2656 14305 14308
intro 14309
dne 14310
mp 2635 14311 3632
mp 2636 14312 3632
mp 2540 14313 3632
mp 269 14314 3632
mp 2563 3632 14315
intro 14316
= 8701 757
subst 311 17 51 3632 14159
subst 14318 51 17 14319 8690
subst 104 2632 750 14320 14176
mp 2563 3632 14321
intro 14322
mp 2636 14317 14323
intro 14324
dne 14325
mp 2563 3632 14326
intro 14327
imp 1689 268
= 2600 0
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 2599 14334
imp 14335 89
imp 1695 14336
imp 14337 89
imp 14329 14338
imp 14339 89
spec 14258 17 14259
imp 1689 1766
= 1701 5
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 1699 14347
imp 14348 89
imp 1695 14349
imp 14350 89
imp 14342 14351
imp 14352 89
subst 14353 127 0 3632 3632
mp 14340 14341 14354
subst 311 17 0 14355 14159
subst 2531 17 51 3632 14356
mp 14229 14233 14357
intro 14358
dne 14359
mp 2563 3632 14360
intro 14361
mp 2635 14328 14362
intro 14363
dne 14364
intro 14365
intro 14366
mp 2648 3632 14367
mp 2654 3632 3632
intro 14369
intro 14370
mp 2656 14305 14371
intro 14372
dne 14373
mp 2635 14374 3632
mp 2636 14375 3632
mp 2540 14376 3632
mp 2642 14377 3632
mp 2566 3632 14378
intro 14379
mp 2566 3632 14279
intro 14381
mp 2636 14380 14382
intro 14383
dne 14384
mp 2566 3632 14385
intro 14386
mp 2566 3632 14360
intro 14388
mp 2635 14387 14389
intro 14390
dne 14391
intro 14392
intro 14393
mp 2652 14368 14394
intro 14395
mp 2672 14299 14396
intro 14397
mp 2675 14210 14398
intro 14399
intro 14400
intro 14401
intro 14402
intro 14403
gen 14404
gen 14405
gen 14406
gen 14407
gen 14408
gen 14409
gen 14410
gen 14411
gen 14412
mp 2691 14132 14413
intro 14414
mp 2577 3632 3632
intro 14416
intro 14417
mp 2579 3632 14418
intro 14419
dne 14420
mp 2574 3632 3632
intro 14422
intro 14423
mp 2576 14421 14424
intro 14425
dne 14426
mp 2571 3632 3632
intro 14428
intro 14429
mp 2573 14427 14430
intro 14431
dne 14432
mp 2544 14433 3632
mp 2540 14434 3632
subst 1748 1 127 14435 11612
mp 2556 3632 3632
intro 14437
intro 14438
mp 2558 3632 14439
intro 14440
dne 14441
mp 2553 3632 3632
intro 14443
intro 14444
mp 2555 14442 14445
intro 14446
dne 14447
mp 2550 3632 3632
intro 14449
intro 14450
mp 2552 14448 14451
intro 14452
dne 14453
mp 2544 14454 3632
mp 2540 14455 3632
subst 402 127 1 14436 14456
intro 14457
mp 2540 14458 11674
mp 104 3632 14459
intro 14460
mp 2568 3632 3632
intro 14462
intro 14463
mp 2573 14427 14464
intro 14465
dne 14466
mp 2544 14467 3632
mp 268 14468 3632
subst 1748 1 359 14469 11612
mp 2547 3632 3632
intro 14471
intro 14472
mp 2552 14448 14473
intro 14474
dne 14475
mp 2544 14476 3632
mp 268 14477 3632
subst 402 359 1 14470 14478
mp 104 3632 14479
intro 14480
mp 11576 14461 14481
intro 14482
dne 14483
intro 14484
mp 2544 14485 11724
mp 104 3632 14486
intro 14487
mp 2565 3632 3632
intro 14489
intro 14490
mp 2576 14421 14491
intro 14492
dne 14493
mp 1328 14494 3632
mp 2540 14495 3632
subst 1748 1 750 14496 11612
mp 2543 3632 3632
intro 14498
intro 14499
mp 2555 14442 14500
intro 14501
dne 14502
mp 1328 14503 3632
mp 2540 14504 3632
subst 402 750 1 14497 14505
intro 14506
mp 2540 14507 11674
mp 104 3632 14508
intro 14509
mp 2562 3632 3632
intro 14511
intro 14512
mp 2579 3632 14513
intro 14514
dne 14515
mp 1328 14516 3632
mp 268 14517 3632
subst 1748 1 757 14518 11612
mp 2539 3632 3632
intro 14520
intro 14521
mp 2558 3632 14522
intro 14523
dne 14524
mp 1328 14525 3632
mp 268 14526 3632
subst 402 757 1 14519 14527
mp 104 3632 14528
intro 14529
mp 11576 14510 14530
intro 14531
dne 14532
mp 104 3632 14533
intro 14534
mp 2636 14488 14535
intro 14536
dne 14537
intro 14538
intro 14539
intro 14540
intro 14541
gen 14542
gen 14543
gen 14544
gen 14545
gen 14546
gen 14547
gen 14548
gen 14549
mp 2592 14415 14550
intro 14551
imp 336 2535
all 14553
all 14554
= 7 6
imp 14556 89
all 14557
imp 14558 89
= 7 168
imp 14560 89
all 14561
imp 14562 89
imp 14563 2535
spec 14554 193 3632
spec 14564 1 14565
spec 92 193 3632
mp 14559 14566 14567
gen 14568
intro 14569
all 14564
imp 14554 14571
all 14572
= 7 0
imp 14574 89
all 14575
imp 14576 89
imp 14577 2535
all 14578
ind 14554
spec 181 1 3632
imp 97 186
imp 470 14582
= 380 5
imp 14584 89
all 14585
imp 14586 89
imp 108 14587
imp 2321 14588
all 14589
spec 125 193 3632
spec 14590 0 14591
spec 14583 1 14592
mp 14577 14593 3632
spec 97 1 3632
mp 97 14594 14595
mp 180 14581 14596
intro 14597
dne 14598
intro 14599
gen 14600
mp 14579 14580 14601
= 10644 112
imp 14603 89
imp 1753 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 1695 14609
imp 14610 89
imp 14246 14611
imp 14612 89
imp 14613 89
all 14614
imp 3220 89
all 14616
imp 14617 89
spec 309 5 3632
spec 14618 450 14619
= 112 17
imp 6006 89
all 14622
imp 269 2566
= 337 750
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 336 14629
imp 14630 89
imp 301 14631
imp 14632 89
imp 14624 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
spec 352 112 3632
spec 14638 450 14639
= 127 112
= 359 127
= 10679 1
= 10588 359
imp 14644 89
imp 1753 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 1695 14650
imp 14651 89
imp 14329 14652
imp 14653 89
imp 1689 1328
= 3631 750
imp 14656 89
imp 1753 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 1695 14662
imp 14663 89
imp 14655 14664
imp 14665 89
imp 9175 14644
imp 14666 14667
= 10649 757
imp 14669 89
imp 1753 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 1695 14675
imp 14676 89
imp 14234 14677
imp 14678 89
= 10644 750
imp 9258 14680
imp 14679 14681
all 14682
= 314 902
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 253 14688
imp 14689 89
imp 274 14690
imp 14691 89
imp 2561 14692
imp 14693 89
= 254 757
imp 14694 14695
imp 1838 14696
all 14697
all 14698
spec 425 127 3632
spec 14699 450 14700
spec 14683 17 14701
spec 14668 1 14702
mp 14654 14703 3632
mp 6006 14704 3632
= 2617 10667
= 280 1416
imp 14707 89
imp 278 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 274 14713
imp 14714 89
imp 270 14715
imp 14716 89
imp 14717 1767
imp 1827 14718
imp 1712 14719
imp 3532 14720
imp 1803 14721
all 14722
all 14723
all 14724
all 14725
all 14726
all 14727
all 14728
= 358 750
imp 14730 89
all 14731
imp 14732 89
imp 1455 2535
spec 14734 112 3632
all 14657
imp 14736 89
= 358 3234
imp 14738 89
all 14739
imp 14740 89
= 1589 10125
imp 14742 89
all 14743
imp 14744 89
+ 10125 1
= 14746 5
imp 14747 89
all 14748
imp 14749 89
imp 14750 10657
imp 14745 14751
= 1477 17
imp 14753 89
all 14754
imp 14755 89
= 1477 5
imp 14757 89
all 14758
imp 14759 89
imp 108 14760
imp 14756 14761
all 14762
spec 125 231 3632
spec 14763 3227 14764
spec 14752 359 14765
s 13103
+ 14767 1
= 14768 3234
imp 14769 89
all 14770
imp 14771 89
= 358 14767
imp 14773 89
all 14774
imp 14775 89
s 13179
= 1589 14777
imp 14778 89
all 14779
imp 14780 89
+ 14777 1
= 14782 5
imp 14783 89
all 14784
imp 14785 89
imp 14786 10657
imp 14781 14787
s 9882
spec 14763 14789 14764
spec 14788 3227 14790
= 231 14789
imp 10457 10657
spec 110 231 3632
spec 14793 14789 14794
= 1 14767
= 14767 1
= 14767 193
spec 56 112 3632
refl 14789
law 14800
subst 14798 9882 112 14799 14801
subst 14797 231 10458 10481 14802
subst 14797 10458 10423 10462 14803
subst 14796 14789 10423 14804 14801
subst 10457 10423 14789 14805 10482
mp 14792 14795 14806
mp 14776 14791 14807
= 3631 3234
imp 14809 89
all 14810
imp 14811 89
= 14782 10125
imp 14813 89
all 14814
imp 14815 89
imp 14750 14786
imp 14816 14817
s 8626
+ 14819 1
= 14820 17
imp 14821 89
all 14822
imp 14823 89
= 14820 5
imp 14825 89
all 14826
imp 14827 89
imp 108 14828
imp 14824 14829
all 14830
spec 125 14789 3632
spec 14831 3227 14832
spec 14818 3227 14833
= 128 127
imp 14835 89
all 14836
imp 14837 89
= 14782 1868
imp 14839 89
all 14840
imp 14841 89
imp 10698 14842
imp 2230 14843
imp 2417 14844
s 9880
+ 14846 1
= 14847 1868
imp 14848 89
all 14849
imp 14850 89
imp 108 14851
imp 301 14852
imp 2417 14853
all 14854
= 14847 148
imp 14856 89
all 14857
imp 14858 89
imp 108 14859
imp 301 14860
imp 1949 14861
all 14862
all 14863
spec 442 51 3632
spec 14864 450 14865
spec 14855 112 14866
spec 14845 112 14867
mp 2417 14868 10956
mp 610 14869 11723
spec 92 112 3632
mp 14838 14870 14871
mp 14772 14834 14872
= 3227 3227
= 3234 1
imp 14875 14750
spec 110 3227 3632
spec 14876 3227 14877
refl 3227
law 14879
mp 14874 14878 14880
mp 14812 14873 14881
mp 14772 14808 14882
mp 14741 14766 14883
= 10644 757
imp 14885 89
imp 1753 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 1695 14891
imp 14892 89
imp 14246 14893
imp 14894 89
all 14886
imp 14896 89
imp 14895 14897
= 254 902
imp 14899 89
imp 253 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 301 14905
imp 14906 89
imp 297 14907
imp 14908 89
all 14900
imp 14910 89
imp 14909 14911
all 14912
spec 448 359 3632
spec 14913 450 14914
spec 14898 112 14915
mp 14666 14916 3632
mp 14737 14884 14917
mp 14733 3632 14918
intro 14919
refl 112
law 14921
subst 2569 112 0 3632 14922
= 0 359
imp 14924 89
= 2 750
imp 14926 89
all 14927
imp 14928 89
spec 11663 359 11664
spec 97 359 3632
mp 14929 14930 14931
subst 191 0 359 3632 11669
mp 1445 3632 14933
intro 14934
mp 14925 14932 14935
subst 1455 0 112 14923 14936
mp 14733 3632 14937
intro 14938
mp 2636 14920 14939
intro 14940
dne 14941
mp 14733 14735 14942
spec 3630 17 14943
+ 51 1469
= 169 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 1410
all 14950
all 14951
+ 51 935
s 14953
* 14954 5
s 14955
= 1415 14956
imp 14957 89
all 14958
imp 14959 89
* 1 14956
+ 14961 902
= 17 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14960 14967
imp 14968 89
imp 14969 89
imp 14952 14970
imp 14971 89
imp 14972 89
imp 466 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
= 1589 14956
imp 14982 89
all 14983
imp 14984 89
+ 14961 359
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 89
imp 14952 14994
imp 14995 89
imp 14996 89
imp 466 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 15005 1768
imp 1712 15006
imp 1688 15007
imp 14981 15008
all 15009
all 15010
all 15011
all 15012
all 15013
all 15014
all 15015
imp 1864 1410
all 15017
all 15018
s 450
+ 15020 1
= 15021 1869
imp 15022 89
all 15023
imp 15024 89
+ 1874 450
= 17 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15025 15031
imp 15032 89
imp 15033 89
imp 15019 15034
imp 15035 89
imp 15036 89
imp 466 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 1689 1446
= 14746 757
imp 15047 89
imp 1753 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 1695 15053
imp 15054 89
imp 15046 15055
imp 15056 89
imp 14680 89
imp 1753 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 1695 15063
imp 15064 89
imp 14246 15065
imp 15066 89
imp 13766 1767
imp 15005 15068
imp 1712 15069
imp 4947 15070
imp 14981 15071
all 15072
all 15073
all 15074
all 15075
all 15076
all 15077
all 15078
imp 15079 3628
imp 15067 15080
imp 15057 15081
imp 15045 15082
= 10649 902
imp 15084 89
imp 1753 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 1695 15090
imp 15091 89
imp 14234 15092
imp 15093 89
= 280 2789
imp 15095 89
imp 278 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 274 15101
imp 15102 89
imp 270 15103
imp 15104 89
imp 15105 1767
imp 15005 15106
imp 1712 15107
imp 5046 15108
imp 14981 15109
all 15110
all 15111
all 15112
all 15113
all 15114
all 15115
all 15116
imp 15117 1850
imp 14895 15118
imp 15094 15119
imp 15045 15120
all 15121
= 1589 1869
imp 15123 89
all 15124
imp 15125 89
+ 1874 359
= 17 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15126 15132
imp 15133 89
imp 15134 89
imp 15019 15135
imp 15136 89
imp 15137 89
imp 466 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
= 280 935
imp 15147 89
imp 278 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 274 15153
imp 15154 89
imp 270 15155
imp 15156 89
= 1070 902
imp 15158 89
imp 278 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 274 15164
imp 15165 89
imp 1069 15166
imp 15167 89
= 1457 2856
imp 15169 89
imp 1455 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 1451 15175
imp 15176 89
imp 1447 15177
imp 15178 89
= 280 1639
imp 15180 89
imp 278 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 274 15186
imp 15187 89
imp 270 15188
imp 15189 89
imp 15190 1767
imp 15005 15191
imp 1712 15192
imp 15179 15193
imp 14981 15194
all 15195
all 15196
all 15197
all 15198
all 15199
all 15200
all 15201
imp 15202 1850
imp 15168 15203
imp 15157 15204
imp 15146 15205
all 15206
all 15207
= 1070 935
imp 15209 89
imp 278 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 274 15215
imp 15216 89
imp 1069 15217
imp 15218 89
= 1457 2852
imp 15220 89
imp 1455 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 1451 15226
imp 15227 89
imp 1447 15228
imp 15229 89
= 280 2856
imp 15231 89
imp 278 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 274 15237
imp 15238 89
imp 270 15239
imp 15240 89
imp 15241 1767
imp 1736 15242
imp 1712 15243
imp 15230 15244
imp 1677 15245
all 15246
all 15247
all 15248
all 15249
all 15250
all 15251
all 15252
imp 15253 1850
imp 15219 15254
imp 14717 15255
imp 1616 15256
all 15257
all 15258
all 15259
= 280 1469
imp 15261 89
imp 278 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 274 15267
imp 15268 89
imp 270 15269
imp 15270 89
= 1457 2861
imp 15272 89
imp 1455 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 1451 15278
imp 15279 89
imp 1447 15280
imp 15281 89
imp 15282 1770
imp 1677 15283
all 15284
all 15285
all 15286
all 15287
all 15288
all 15289
all 15290
imp 15291 1850
imp 1638 15292
imp 15271 15293
imp 1616 15294
all 15295
all 15296
all 15297
all 15298
spec 1859 359 3632
spec 15299 127 15300
spec 15260 51 15301
spec 15208 450 15302
spec 15122 112 15303
spec 15083 17 15304
spec 1894 450 3632
mp 15045 15305 15306
mp 14666 15307 3632
mp 14654 15308 3632
imp 1827 15068
imp 1712 15310
imp 4947 15311
imp 1803 15312
all 15313
all 15314
all 15315
all 15316
all 15317
all 15318
spec 15319 219 3632
gen 15320
mp 15016 15309 15321
mp 14729 14944 15322
subst 2569 112 17 15323 14922
= 10588 10667
= 13180 359
imp 15326 89
imp 2701 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 2697 15332
imp 15333 89
imp 13178 15334
imp 15335 89
imp 1689 2545
= 2617 750
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 2616 15342
imp 15343 89
imp 1695 15344
imp 15345 89
imp 15337 15346
imp 15347 89
= 13249 750
imp 15349 89
imp 2701 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 2697 15355
imp 15356 89
imp 13248 15357
imp 15358 89
imp 2692 2763
+ 8628 1
= 15361 757
imp 15362 89
imp 2701 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 2697 15368
imp 15369 89
imp 15360 15370
imp 15371 89
= 17 750
imp 1689 15373
= 2600 757
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 2599 15379
imp 15380 89
imp 1695 15381
imp 15382 89
imp 15374 15383
imp 15384 89
imp 9175 402
imp 15359 15386
imp 12955 15387
imp 15385 15388
imp 15372 15389
imp 12955 15390
imp 2692 5972
+ 13521 1
= 15393 902
imp 15394 89
imp 2701 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 2697 15400
imp 15401 89
imp 15392 15402
imp 15403 89
= 112 757
imp 1689 15405
= 1701 902
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 1699 15411
imp 15412 89
imp 1695 15413
imp 15414 89
imp 15406 15415
imp 15416 89
= 11911 757
imp 15418 89
imp 2701 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 2697 15424
imp 15425 89
imp 11910 15426
imp 15427 89
imp 15428 1767
imp 12955 15429
imp 15417 15430
imp 15404 15431
imp 12955 15432
all 15433
imp 2692 2593
+ 13524 1
= 15436 935
imp 15437 89
imp 2701 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 2697 15443
imp 15444 89
imp 15435 15445
imp 15446 89
= 127 902
imp 1689 15448
= 7808 935
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 7807 15454
imp 15455 89
imp 1695 15456
imp 15457 89
imp 15449 15458
imp 15459 89
imp 1765 3629
imp 1838 15461
imp 3040 15462
imp 15460 15463
imp 15447 15464
imp 12955 15465
all 15466
all 15467
imp 15157 1767
imp 3040 15469
imp 12902 15470
imp 12916 15471
imp 12955 15472
all 15473
all 15474
all 15475
= 13180 1469
imp 15477 89
imp 2701 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 2697 15483
imp 15484 89
imp 13178 15485
imp 15486 89
imp 3040 14718
imp 1712 15488
imp 15487 15489
imp 12955 15490
all 15491
all 15492
all 15493
all 15494
imp 15271 1767
imp 3040 15496
imp 1712 15497
imp 3619 15498
imp 3005 15499
all 15500
all 15501
all 15502
all 15503
all 15504
imp 1827 1768
imp 1712 15506
imp 1688 15507
imp 1803 15508
all 15509
all 15510
all 15511
all 15512
all 15513
all 15514
spec 15515 0 3632
spec 15505 51 15516
spec 15495 359 15517
spec 15476 5 15518
spec 15468 51 15519
spec 15434 127 15520
spec 15391 1 15521
mp 12955 15522 13388
+ 13179 0
= 15524 359
imp 15525 89
imp 2697 15526
imp 15527 89
imp 15352 15372
= 2702 757
imp 15530 89
imp 2701 15531
imp 15532 89
= 11911 902
imp 15534 89
imp 2701 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 2697 15540
imp 15541 89
imp 11910 15542
imp 15543 89
imp 15533 15544
all 15545
imp 14902 15157
all 15547
all 15548
spec 295 359 3632
spec 15549 51 15550
spec 15546 359 15551
spec 15529 0 15552
+ 8626 0
= 15554 1
+ 359 0
add0 359
law 15557
= 15554 10835
spec 56 359 3632
refl 15524
law 15561
subst 15559 13179 359 15560 15562
subst 15555 15556 359 15558 15563
mp 15525 13432 15564
intro 15565
mp 15528 15553 15566
mp 15359 15523 15567
mp 15348 15568 3632
mp 12955 15569 13388
+ 13103 0
= 15571 127
imp 15572 89
imp 2697 15573
imp 15574 89
imp 15329 15359
= 2702 750
imp 15577 89
imp 2701 15578
imp 15579 89
imp 15580 15428
all 15581
imp 14695 89
imp 253 15583
imp 15584 89
imp 15585 1838
all 15586
all 15587
spec 295 127 3632
spec 15588 51 15589
spec 15582 127 15590
spec 15576 0 15591
= 15524 1
add0 127
law 15594
= 15524 10835
spec 56 127 3632
refl 15571
law 15598
subst 15596 13103 127 15597 15599
subst 15593 10468 127 15595 15600
mp 15572 13432 15601
intro 15602
mp 15575 15592 15603
mp 15336 15570 15604
mp 6006 15605 3632
subst 331 5 1 15606 14187
refl 10649
law 15608
subst 15325 1 5 15607 15609
subst 14706 17 112 15324 15610
subst 14643 10649 127 14705 15611
= 1 10679
imp 9258 14656
imp 15057 15614
imp 1689 2560
= 1754 902
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 1753 15621
imp 15622 89
imp 1695 15623
imp 15624 89
imp 15616 15625
imp 15626 89
imp 15627 14885
imp 15094 15628
all 15629
imp 268 2637
= 314 935
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
imp 253 15636
imp 15637 89
imp 274 15638
imp 15639 89
imp 15631 15640
imp 15641 89
imp 15642 14899
imp 15157 15643
all 15644
all 15645
spec 425 359 3632
spec 15646 450 15647
spec 15630 112 15648
spec 15615 5 15649
mp 14666 15650 3632
mp 15348 15651 3632
refl 10667
law 15653
subst 15613 10667 359 15652 15654
subst 9870 10667 127 15612 15655
mp 14642 3632 15656
intro 15657
gen 15658
mp 14623 14640 15659
intro 15660
dne 15661
mp 14641 3632 15662
intro 15663
gen 15664
mp 14623 14640 15665
intro 15666
dne 15667
mp 14621 3632 15668
intro 15669
gen 15670
mp 14615 14620 15671
intro 15672
dne 15673
mp 37 3632 15674
intro 15675
gen 15676
mp 14615 14620 15677
intro 15678
dne 15679
mp 104 3632 15680
intro 15681
spec 2532 1 3632
= 1457 902
imp 15684 89
imp 1455 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 1451 15690
imp 15691 89
imp 1447 15692
imp 15693 89
imp 1827 15469
imp 1712 15695
imp 15694 15696
imp 1803 15697
all 15698
all 15699
all 15700
all 15701
all 15702
all 15703
all 15704
subst 15705 5 0 3632 3632
mp 2530 15683 15706
subst 402 0 1 15707 3632
mp 104 3632 15708
intro 15709
mp 2408 15682 15710
intro 15711
dne 15712
intro 15713
gen 15714
intro 15715
imp 278 2535
spec 15717 1 3632
imp 121 186
imp 952 15719
spec 14590 5 14591
spec 15720 17 15721
mp 336 15722 3632
spec 7560 17 7561
mp 799 15724 3632
mp 625 15723 15725
mp 253 15718 15726
intro 15727
gen 15728
mp 14554 15716 15729
intro 15730
gen 15731
intro 15732
gen 15733
mp 14573 14602 15734
mp 14555 14570 15735
mp 2536 14552 15736
intro 15737
spec 2481 1 3632
= 169 935
imp 15740 89
all 15741
imp 15742 89
imp 15743 1410
all 15744
all 15745
* 3167 5
s 15747
= 380 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 112
= 17 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
imp 15761 89
imp 15746 15762
imp 15763 89
imp 15764 89
imp 466 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
spec 5656 112 5657
imp 2507 89
all 15777
imp 15778 89
spec 309 0 3632
spec 15779 1 15780
imp 1765 89
all 15782
spec 352 1 3632
spec 351 450 15784
spec 14258 1 14259
= 280 0
imp 15787 89
imp 278 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 274 15793
imp 15794 89
imp 270 15795
imp 15796 89
= 396 0
imp 15798 89
imp 394 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 610 15804
imp 15805 89
imp 5705 15806
imp 15807 89
imp 15808 191
spec 2509 17 3632
spec 15809 5 15810
mp 15797 15811 3632
subst 11909 5 0 15812 3632
mp 14257 15786 15813
= 1477 1419
imp 15815 89
all 15816
imp 15817 89
+ 1424 750
= 17 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15818 15824
imp 15825 89
imp 15826 89
imp 1413 15827
imp 15828 89
imp 15829 89
imp 466 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
= 1507 0
imp 15839 89
imp 394 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 610 15845
imp 15846 89
imp 1506 15847
imp 15848 89
= 5 17
imp 1689 15850
= 2617 112
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 2616 15856
imp 15857 89
imp 1695 15858
imp 15859 89
imp 15851 15860
imp 15861 89
= 2774 935
imp 15863 89
imp 2772 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 2768 15869
imp 15870 89
imp 2764 15871
imp 15872 89
imp 9175 104
imp 15873 15874
imp 2762 15875
imp 15862 15876
imp 15849 15877
imp 15838 15878
+ 3167 1
= 15880 3312
imp 15881 89
all 15882
imp 15883 89
+ 3317 757
= 17 15885
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 15884 15890
imp 15891 89
imp 15892 89
imp 3310 15893
imp 15894 89
imp 15895 89
imp 466 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 1446 1328
= 7 750
imp 15906 89
all 15907
imp 15908 89
+ 1358 1
= 15910 0
imp 15911 89
imp 15909 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 2230 15917
imp 15918 89
imp 15905 15919
imp 15920 89
= 17 112
imp 1689 15922
= 2600 127
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 2599 15928
imp 15929 89
imp 1695 15930
imp 15931 89
imp 15923 15932
imp 15933 89
= 5944 3312
imp 15935 89
all 15936
imp 15937 89
+ 3317 1416
= 17 15939
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15938 15944
imp 15945 89
imp 15946 89
imp 3310 15947
imp 15948 89
imp 15949 89
imp 466 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
= 9796 1416
imp 15959 89
imp 5981 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 5977 15965
imp 15966 89
imp 9795 15967
imp 15968 89
imp 1765 402
imp 15969 15970
imp 15958 15971
imp 15934 15972
imp 15921 15973
imp 15904 15974
all 15975
= 1415 9953
imp 15977 89
all 15978
imp 15979 89
+ 9958 902
= 17 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
imp 15988 89
imp 9951 15989
imp 15990 89
imp 15991 89
imp 466 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
= 1589 9953
imp 16001 89
all 16002
imp 16003 89
+ 9958 359
= 17 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16004 16010
imp 16011 89
imp 16012 89
imp 9951 16013
imp 16014 89
imp 16015 89
imp 466 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 15496
imp 1712 16025
imp 2521 16026
imp 16000 16027
all 16028
all 16029
= 2738 10025
imp 16031 89
all 16032
imp 16033 89
+ 10030 935
= 17 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 16034 16040
imp 16041 89
imp 16042 89
imp 10023 16043
imp 16044 89
imp 16045 89
imp 466 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
= 2774 0
imp 16055 89
imp 2772 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 2768 16061
imp 16062 89
imp 2764 16063
imp 16064 89
= 112 359
imp 1689 16066
= 1701 750
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 1699 16072
imp 16073 89
imp 1695 16074
imp 16075 89
imp 16067 16076
imp 16077 89
= 1589 10025
imp 16079 89
all 16080
imp 16081 89
+ 10030 359
= 17 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16082 16088
imp 16089 89
imp 16090 89
imp 10023 16091
imp 16092 89
imp 16093 89
imp 466 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 1768
imp 16078 16103
imp 16065 16104
imp 16054 16105
all 16106
all 16107
all 16108
= 169 2856
imp 16110 89
all 16111
imp 16112 89
imp 16113 1410
all 16114
all 16115
* 6022 5
s 16117
= 5944 16118
imp 16119 89
all 16120
imp 16121 89
* 1 16118
+ 16123 1416
= 17 16124
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 16122 16129
imp 16130 89
imp 16131 89
imp 16116 16132
imp 16133 89
imp 16134 89
imp 466 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
= 5983 0
imp 16144 89
imp 5981 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 5977 16150
imp 16151 89
imp 5973 16152
imp 16153 89
= 1589 16118
imp 16155 89
all 16156
imp 16157 89
+ 16123 359
= 17 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
imp 16166 89
imp 16116 16167
imp 16168 89
imp 16169 89
imp 466 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 15068
imp 1712 16179
imp 16154 16180
imp 16143 16181
all 16182
all 16183
all 16184
all 16185
= 169 2852
imp 16187 89
all 16188
imp 16189 89
imp 16190 1410
all 16191
all 16192
* 6166 5
s 16194
= 1415 16195
imp 16196 89
all 16197
imp 16198 89
* 1 16195
+ 16200 902
= 17 16201
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 16199 16206
imp 16207 89
imp 16208 89
imp 16193 16209
imp 16210 89
imp 16211 89
imp 466 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
= 1589 16195
imp 16221 89
all 16222
imp 16223 89
+ 16200 359
= 17 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 16232 89
imp 16193 16233
imp 16234 89
imp 16235 89
imp 466 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 15106
imp 1712 16245
imp 2521 16246
imp 16220 16247
all 16248
all 16249
all 16250
all 16251
all 16252
imp 1827 15191
imp 1712 16254
imp 2521 16255
imp 1803 16256
all 16257
all 16258
all 16259
all 16260
all 16261
all 16262
spec 16263 750 3632
spec 16253 17 16264
spec 16186 5 16265
spec 16109 1 16266
spec 16030 359 16267
spec 15976 127 16268
spec 15879 112 16269
mp 1827 16270 3632
mp 15797 16271 3632
mp 1765 16272 3632
mp 1803 16273 3632
mp 15694 16274 3632
mp 1712 16275 3632
subst 1748 1 112 16276 11612
subst 3629 1 0 15814 16277
mp 1328 3632 16278
intro 16279
gen 16280
mp 15783 15785 16281
intro 16282
dne 16283
mp 268 3632 16284
intro 16285
gen 16286
mp 15778 15781 16287
intro 16288
dne 16289
mp 269 3632 16290
intro 16291
gen 16292
mp 15775 15776 16293
intro 16294
dne 16295
intro 16296
intro 16297
intro 16298
gen 16299
gen 16300
gen 16301
gen 16302
mp 2480 15739 16303
subst 1748 1 0 16304 11612
intro 16305
gen 16306
mp 2533 15738 16307
intro 16308
imp 269 1900
* 17 0
+ 16311 1
= 16312 0
imp 16313 89
imp 253 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 301 16319
imp 16320 89
imp 16310 16321
imp 16322 89
= 1070 0
imp 16324 89
imp 278 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 274 16330
imp 16331 89
imp 1069 16332
imp 16333 89
imp 16334 104
imp 15797 16335
= 147 0
imp 16337 89
imp 394 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 610 16343
imp 16344 89
imp 1329 16345
imp 16346 89
imp 15808 104
imp 16347 16348
all 16349
all 16336
all 16351
spec 1086 0 3632
spec 16352 5 16353
spec 16350 1 16354
spec 16336 0 16355
mp 2507 16356 3632
intro 11669
mp 16310 3632 16358
* 5 0
+ 16360 0
= 16361 0
imp 16362 89
imp 301 16363
imp 16364 89
spec 16317 0 3632
mp 301 3632 3632
+ 16311 0
= 16368 1
+ 0 0
add0 0
law 16371
= 16368 10835
mul0 5
law 16374
refl 16361
law 16376
subst 16373 16360 0 16375 16377
subst 16369 16370 0 16372 16378
mp 16362 16367 16379
intro 16380
mp 16365 16366 16381
intro 16382
intro 16383
mp 16320 16359 16384
intro 16385
mp 16323 16357 16386
intro 16387
gen 16388
gen 16389
mp 2510 16309 16390
intro 16391
+ 70 0
= 16393 0
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 301 16398
imp 16399 89
imp 301 16400
imp 16401 89
imp 16310 16402
imp 16403 89
= 1051 0
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 952 16409
imp 16410 89
imp 274 16411
imp 16412 89
imp 270 16413
imp 16414 89
= 314 0
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 253 16420
imp 16421 89
imp 274 16422
imp 16423 89
imp 1069 16424
imp 16425 89
imp 16426 104
imp 16415 16427
= 169 127
imp 16429 89
all 16430
imp 16431 89
+ 9931 17
= 16433 0
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 16432 16438
imp 16439 89
imp 610 16440
imp 16441 89
imp 1329 16442
imp 16443 89
+ 9931 5
= 16445 0
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 278 16450
imp 16451 89
imp 610 16452
imp 16453 89
imp 5705 16454
imp 16455 89
imp 16456 104
imp 16444 16457
all 16458
all 16428
all 16460
spec 1067 0 3632
spec 16461 5 16462
spec 16459 1 16463
spec 16428 0 16464
mp 2493 16465 3632
spec 16395 0 3632
mp 16362 16467 16379
intro 16468
mp 16397 16367 16469
intro 16470
intro 16471
mp 16401 16359 16472
intro 16473
mp 16404 16466 16474
intro 16475
gen 16476
gen 16477
mp 2496 16392 16478
intro 16479
imp 2452 89
all 16481
imp 16482 89
spec 2168 450 3632
spec 16483 1 16484
spec 5656 1 5657
= 254 359
imp 16487 89
imp 253 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 301 16493
imp 16494 89
imp 297 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
spec 309 17 3632
spec 16500 1 16501
= 1477 15748
imp 16503 89
all 16504
imp 16505 89
+ 15753 750
= 17 16507
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 16506 16512
imp 16513 89
imp 16514 89
imp 15746 16515
imp 16516 89
imp 16517 89
imp 466 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
= 1507 750
imp 16527 89
imp 394 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 610 16533
imp 16534 89
imp 1506 16535
imp 16536 89
imp 9704 1131
imp 16537 16538
imp 16526 16539
= 169 1416
imp 16541 89
all 16542
imp 16543 89
imp 16544 1410
all 16545
all 16546
* 1414 5
s 16548
= 15880 16549
imp 16550 89
all 16551
imp 16552 89
* 1 16549
+ 16554 757
= 17 16555
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
imp 16553 16560
imp 16561 89
imp 16562 89
imp 16547 16563
imp 16564 89
imp 16565 89
imp 466 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 1446 269
* 359 17
+ 16576 1
= 16577 757
imp 16578 89
imp 15909 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 2230 16584
imp 16585 89
imp 16575 16586
imp 16587 89
imp 16588 2464
imp 16574 16589
all 16590
imp 1838 2464
imp 1827 16592
all 16593
all 16594
imp 2412 1328
= 8 750
imp 16597 89
all 16598
imp 16599 89
= 1477 1395
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16600 16605
imp 16606 89
imp 16607 89
imp 15773 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 2230 16613
imp 2417 16614
imp 16615 89
imp 15905 16616
imp 16617 89
imp 16618 89
imp 16596 16619
imp 16620 89
imp 1445 191
= 8 757
imp 16623 89
all 16624
imp 16625 89
= 15880 1395
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 16626 16631
imp 16632 89
imp 16633 89
imp 2431 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 1451 16639
imp 2417 16640
imp 16641 89
imp 16622 16642
imp 16643 89
imp 16644 89
imp 2413 16645
imp 16646 89
imp 15157 2464
imp 1616 16648
all 16649
all 16650
all 16651
imp 16647 16652
imp 2860 16653
spec 2472 127 3632
spec 16654 112 16655
mp 2635 16656 3632
mp 16621 16657 3632
spec 16595 17 16658
spec 16591 5 16659
spec 16540 1 16660
mp 1616 16661 3632
mp 2463 16662 3632
mp 1765 16663 3632
imp 9704 191
imp 16537 16665
imp 16526 16666
imp 16588 2474
imp 16574 16668
all 16669
imp 1838 2474
imp 1827 16671
all 16672
all 16673
imp 15157 2474
imp 1616 16675
all 16676
all 16677
all 16678
spec 16679 112 3632
spec 16674 17 16680
spec 16670 5 16681
spec 16667 1 16682
mp 1616 16683 3632
mp 2463 16684 3632
mp 1765 16685 3632
subst 1748 1 0 16686 11612
subst 2531 1 51 16664 16687
mp 14229 14233 16688
mp 89 3632 16689
intro 16690
gen 16691
mp 15783 15785 16692
intro 16693
dne 16694
mp 89 3632 16695
intro 16696
gen 16697
mp 14617 16502 16698
intro 16699
dne 16700
mp 89 3632 16701
intro 16702
gen 16703
mp 5655 16486 16704
intro 16705
dne 16706
mp 89 3632 16707
intro 16708
gen 16709
mp 16482 16485 16710
intro 16711
dne 16712
intro 16713
dne 16714
intro 16715
gen 16716
mp 2482 16480 16717
intro 16718
spec 2182 1 3632
imp 552 402
imp 121 16721
spec 214 5 3632
spec 16722 51 16723
imp 1906 89
imp 2085 89
imp 16726 2128
spec 1999 51 3632
spec 16727 5 16728
= 1589 359
imp 16730 89
all 16731
imp 16732 89
spec 181 127 3632
+ 9872 1
= 16735 359
imp 16736 89
all 16737
imp 16738 89
= 1589 9872
imp 16740 89
all 16741
imp 16742 89
* 127 450
= 1477 16744
imp 16745 89
all 16746
imp 16747 89
+ 16744 1
= 16749 5
imp 16750 89
all 16751
imp 16752 89
imp 16753 14760
imp 16748 16754
= 15880 17
imp 16756 89
all 16757
imp 16758 89
= 15880 5
imp 16760 89
all 16761
imp 16762 89
imp 108 16763
imp 16759 16764
all 16765
spec 125 357 3632
spec 16766 9871 16767
spec 16755 127 16768
subst 10014 9871 9874 9943 9941
subst 9876 9874 9871 16770 9904
imp 11308 1410
all 16772
all 16773
* 359 450
s 16775
+ 16776 1
= 16777 11314
imp 16778 89
all 16779
imp 16780 89
+ 11319 16775
= 17 16782
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 16781 16787
imp 16788 89
imp 16789 89
imp 16774 16790
imp 16791 89
imp 16792 89
imp 466 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
= 358 357
imp 16802 89
all 16803
imp 16804 89
imp 2412 1446
= 380 16549
imp 16807 89
all 16808
imp 16809 89
+ 16554 112
= 17 16811
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 16810 16816
imp 16817 89
imp 16818 89
imp 16547 16819
imp 16820 89
imp 16821 89
imp 466 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 16634
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 1451 16835
imp 2417 16836
imp 16837 89
imp 1447 16838
imp 16839 89
imp 16840 89
imp 16806 16841
imp 16842 89
= 1589 360
imp 16844 89
all 16845
imp 16846 89
imp 11369 1410
all 16848
all 16849
imp 16850 11413
imp 16851 89
imp 16852 89
imp 466 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 14760
imp 16847 16862
imp 16843 16863
imp 2417 16864
imp 2412 1445
= 380 1480
imp 16867 89
all 16868
imp 16869 89
+ 1485 112
= 17 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16870 16876
imp 16877 89
imp 16878 89
imp 1476 16879
imp 16880 89
imp 16881 89
imp 466 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
= 8 902
imp 16891 89
all 16892
imp 16893 89
= 1415 1395
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16894 16899
imp 16900 89
imp 16901 89
imp 16890 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 2768 16907
imp 2417 16908
imp 16909 89
imp 2764 16910
imp 16911 89
imp 16912 89
imp 16866 16913
imp 16914 89
imp 2431 16763
imp 14756 16916
imp 16915 16917
imp 2417 16918
all 16919
imp 2412 268
imp 5972 268
imp 1588 2281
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
= 8 935
imp 16934 89
all 16935
imp 16936 89
= 2738 1395
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
imp 16937 16942
imp 16943 89
imp 16944 89
imp 16933 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 5977 16950
imp 2417 16951
imp 16952 89
imp 16922 16953
imp 16954 89
imp 16955 89
imp 16921 16956
imp 16957 89
= 1415 5
imp 16959 89
all 16960
imp 16961 89
imp 2431 16962
imp 2321 16963
imp 16958 16964
imp 2417 16965
all 16966
all 16967
= 1589 1395
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 2296 16973
imp 16974 89
imp 16975 89
imp 16933 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 610 16981
imp 2417 16982
imp 16983 89
imp 1506 16984
imp 16985 89
imp 16986 89
imp 16921 16987
imp 16988 89
imp 2431 2325
imp 2321 16990
imp 16989 16991
imp 2417 16992
all 16993
all 16994
all 16995
spec 2349 450 3632
spec 16996 127 16997
spec 16968 112 16998
spec 16920 231 16999
spec 16865 9871 17000
mp 2417 17001 10956
mp 16621 17002 3632
spec 92 231 3632
mp 16805 17003 17004
s 9872
+ 17006 1
= 17007 11375
imp 17008 89
all 17009
imp 17010 89
+ 11380 9872
= 17 17012
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 17011 17017
imp 17018 89
imp 17019 89
imp 16850 17020
imp 17021 89
imp 17022 89
imp 466 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 15773 17031
imp 1005 1410
all 17033
all 17034
= 17007 1014
imp 17036 89
all 17037
imp 17038 89
+ 1019 9872
= 17 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17039 17045
imp 17046 89
imp 17047 89
imp 17035 17048
imp 17049 89
imp 17050 89
imp 466 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 2431 17059
all 17060
spec 1042 450 3632
spec 17061 112 17062
spec 17032 17 17063
mp 1616 17064 3632
mp 16801 17005 17065
subst 14760 9871 2720 9944 17066
subst 14760 2720 9871 16771 17067
mp 16743 16769 17068
imp 1906 16739
imp 16739 1906
imp 17071 89
imp 17070 17072
= 396 750
imp 17074 89
all 17075
imp 17076 89
imp 552 17077
imp 17077 552
imp 17079 89
imp 17078 17080
imp 17081 89
imp 16537 17082
imp 610 17083
* 359 5
+ 17085 1
= 17086 757
imp 17087 89
all 17088
imp 17089 89
imp 204 17090
imp 17090 204
imp 17092 89
imp 17091 17093
imp 17094 89
imp 16588 17095
imp 2230 17096
all 17097
all 15159
imp 17099 89
imp 204 17100
imp 17100 204
imp 17102 89
imp 17101 17103
imp 17104 89
imp 1838 17105
imp 274 17106
all 17107
all 17108
spec 2384 127 3632
spec 17109 17 17110
spec 17098 5 17111
spec 17084 450 17112
imp 15773 223
spec 8982 112 8984
spec 17114 17 17115
mp 1616 17116 3632
mp 274 17113 17117
mp 2463 17118 3632
mp 17070 3632 3632
intro 17120
intro 17121
mp 17073 17119 17122
intro 17123
dne 17124
mp 1906 17125 3632
mp 16739 17069 17126
mp 16733 16734 17127
intro 17128
mp 16725 16729 17129
mp 1899 16724 17130
+ 9911 1
= 17132 359
imp 17133 89
all 17134
imp 17135 89
imp 301 17136
imp 17136 301
imp 17138 89
imp 17137 17139
spec 17084 51 17112
mp 274 17141 17117
mp 2463 17142 3632
mp 17138 3632 3632
intro 17144
intro 17145
mp 17140 17143 17146
intro 17147
dne 17148
= 113 359
imp 17150 89
all 17151
imp 17152 89
= 17132 112
imp 17154 89
all 17155
imp 17156 89
* 127 51
+ 17158 1
= 17159 127
imp 17160 89
all 17161
imp 17162 89
= 17159 5
imp 17164 89
all 17165
imp 17166 89
imp 848 17167
imp 17163 17168
* 359 51
+ 17170 1
= 17171 17
imp 17172 89
all 17173
imp 17174 89
= 17171 5
imp 17176 89
all 17177
imp 17178 89
imp 108 17179
imp 17175 17180
all 17181
spec 125 9909 3632
spec 17182 17 17183
spec 17169 127 17184
= 9909 17
= 9911 1
imp 17187 17167
spec 110 9909 3632
spec 17188 17 17189
mp 17186 17190 9917
mp 17157 17185 17191
= 2244 359
imp 17193 89
all 17194
imp 17195 89
= 128 750
imp 17197 89
all 17198
imp 17199 89
= 4829 5
imp 17201 89
all 17202
imp 17203 89
imp 17204 848
imp 17200 17205
= 2244 17
imp 17207 89
all 17208
imp 17209 89
imp 108 10698
imp 17210 17211
all 17212
spec 125 17 3632
spec 17213 127 17214
spec 17206 127 17215
imp 15773 16600
imp 17196 17217
imp 16843 17218
imp 1451 17219
= 25 750
imp 17221 89
all 17222
imp 17223 89
imp 2431 16626
imp 17224 17225
imp 16915 17226
imp 2768 17227
all 17228
imp 2431 16894
imp 625 17230
imp 16958 17231
imp 5977 17232
all 17233
all 17234
imp 2431 614
imp 625 17236
imp 16989 17237
imp 610 17238
all 17239
all 17240
all 17241
spec 2406 450 3632
spec 17242 127 17243
spec 17235 112 17244
spec 17229 112 17245
spec 17220 17 17246
= 0 127
imp 17248 89
= 2 359
imp 17250 89
all 17251
imp 17252 89
spec 11663 127 11664
spec 97 127 3632
mp 17253 17254 17255
subst 191 0 127 3632 11669
mp 1446 3632 17257
intro 17258
mp 17249 17256 17259
mp 2230 17247 17260
mp 16621 17261 3632
mp 14838 17262 14871
mp 1616 17263 3632
mp 17153 17216 17264
= 127 127
imp 9792 17204
spec 110 127 3632
spec 17267 127 17268
refl 127
law 17270
mp 17266 17269 17271
mp 17196 17265 17272
mp 17153 17192 17273
mp 17136 17149 17274
mp 301 17131 17275
subst 11909 5 51 17276 3632
mp 2181 16720 17277
intro 17278
intro 17279
intro 17280
gen 17281
gen 17282
gen 17283
intro 17284
intro 17285
gen 17286
gen 17287
mp 2473 16719 17288
intro 17289
imp 2248 89
= 451 750
imp 17292 89
all 17293
imp 17294 89
imp 4833 1328
imp 15743 11443
all 17297
all 17298
imp 17299 15762
imp 17300 89
imp 17301 89
imp 466 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
= 1477 970
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 16600 17315
imp 17316 89
imp 17317 89
imp 17310 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 2230 17323
imp 17295 17324
imp 17325 89
imp 15905 17326
imp 17327 89
imp 17328 89
imp 17296 17329
imp 17330 89
= 113 127
imp 17332 89
all 17333
imp 17334 89
imp 1162 2265
all 17336
all 17337
imp 17338 1197
imp 17339 89
imp 17340 89
imp 466 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 17349 2296
imp 17335 17350
imp 17331 17351
imp 2230 17352
imp 17295 17353
= 451 757
imp 17355 89
all 17356
imp 17357 89
imp 4901 1446
* 5 1390
s 17360
+ 17361 1
= 17362 491
imp 17363 89
all 17364
imp 17365 89
+ 496 17360
= 127 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17366 17372
imp 17373 89
imp 485 17374
imp 16544 17375
all 17376
all 17377
imp 17378 16819
imp 17379 89
imp 17380 89
imp 466 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
= 15880 1163
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 16626 17394
imp 17395 89
imp 17396 89
imp 17389 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 1451 17402
imp 17358 17403
imp 17404 89
imp 1447 17405
imp 17406 89
imp 17407 89
imp 17359 17408
imp 17409 89
= 25 359
imp 17411 89
all 17412
imp 17413 89
imp 895 11443
all 17415
all 17416
imp 17417 989
imp 17418 89
imp 17419 89
imp 466 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 16600
imp 17414 17429
imp 17410 17430
imp 1451 17431
imp 17358 17432
all 17433
= 451 902
imp 17435 89
all 17436
imp 17437 89
imp 10102 268
imp 2763 268
* 5 1648
s 17441
+ 17442 1
= 17443 491
imp 17444 89
all 17445
imp 17446 89
+ 496 17441
= 127 17448
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
imp 17447 17453
imp 17454 89
imp 485 17455
imp 1585 17456
all 17457
all 17458
imp 17459 2281
imp 17460 89
imp 17461 89
imp 466 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
= 1415 1251
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 16894 17475
imp 17476 89
imp 17477 89
imp 17470 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 2768 17483
imp 17438 17484
imp 17485 89
imp 17440 17486
imp 17487 89
imp 17488 89
imp 17439 17489
imp 17490 89
imp 895 17375
all 17492
all 17493
imp 17494 989
imp 17495 89
imp 17496 89
imp 466 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 16626
imp 625 17506
imp 17491 17507
imp 2768 17508
imp 17438 17509
all 17510
all 17511
= 451 935
imp 17513 89
all 17514
imp 17515 89
imp 10107 268
* 5 2789
s 17518
+ 17519 1
= 17520 491
imp 17521 89
all 17522
imp 17523 89
+ 496 17518
= 127 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17524 17530
imp 17531 89
imp 485 17532
imp 1585 17533
all 17534
all 17535
imp 17536 2281
imp 17537 89
imp 17538 89
imp 466 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
= 1589 2250
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 2296 17552
imp 17553 89
imp 17554 89
imp 17547 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 610 17560
imp 17516 17561
imp 17562 89
imp 1506 17563
imp 17564 89
imp 17565 89
imp 17517 17566
imp 17567 89
imp 895 17456
all 17569
all 17570
imp 17571 989
imp 17572 89
imp 17573 89
imp 466 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 614
imp 625 17583
imp 17568 17584
imp 610 17585
imp 17516 17586
all 17587
all 17588
all 17589
spec 2394 127 3632
spec 17590 112 17591
spec 17512 17 17592
spec 17434 5 17593
spec 17354 1 17594
imp 17204 89
imp 17596 15909
spec 355 127 3632
spec 17597 51 17598
mp 17291 17599 3632
mp 2243 17595 17600
mp 610 17601 3632
mp 2317 17602 3632
mp 625 17603 3632
mp 1280 17604 3632
mp 614 3632 17605
intro 17606
imp 470 1266
all 17608
all 17609
imp 17610 1119
imp 17611 89
imp 17612 89
imp 466 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 470 2265
all 17622
all 17623
imp 17624 1119
imp 17625 89
imp 17626 89
imp 466 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17635 1131
spec 1133 127 3632
spec 17636 1 17637
imp 749 2265
all 17639
all 17640
* 231 5
s 17642
= 358 17643
imp 17644 89
all 17645
imp 17646 89
* 1 17643
+ 17648 127
= 17 17649
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17647 17654
imp 17655 89
imp 17656 89
imp 17641 17657
imp 17658 89
imp 17659 89
imp 466 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
= 25 0
imp 17669 89
all 17670
imp 17671 89
spec 2396 5 3632
imp 4833 191
imp 1446 191
imp 17428 17318
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 2230 17680
imp 17295 17681
imp 17682 89
imp 17675 17683
imp 17684 89
imp 17685 89
imp 17674 17686
imp 17687 89
imp 17688 191
imp 4833 17689
imp 4901 191
= 380 1163
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 552 17696
imp 17697 89
imp 17698 89
imp 17505 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 301 17704
imp 17358 17705
imp 17706 89
imp 297 17707
imp 17708 89
imp 17709 89
imp 17691 17710
imp 17711 89
imp 17712 191
imp 4901 17713
all 17714
spec 2401 127 3632
spec 17715 112 17716
spec 17690 17 17717
mp 2248 17718 3632
mp 2317 17719 3632
subst 121 17 0 17720 3632
mp 17672 17673 17721
subst 17668 5 0 17722 3632
mp 17621 17638 17723
subst 1748 1 51 17724 11612
subst 2296 51 1 17725 3632
mp 614 3632 17726
intro 17727
mp 17291 17607 17728
intro 17729
dne 17730
intro 17731
intro 17732
intro 17733
intro 17734
gen 17735
gen 17736
gen 17737
gen 17738
gen 17739
mp 2407 17290 17740
intro 17741
mp 1954 3632 3632
intro 17743
intro 17744
mp 1989 3632 17745
intro 17746
dne 17747
mp 1953 17748 3632
intro 17749
intro 17750
gen 17751
gen 17752
gen 17753
mp 2402 17742 17754
intro 17755
spec 214 1 3632
spec 213 0 17757
mp 2138 17758 3632
mp 97 17759 14595
intro 17760
gen 17761
mp 2397 17756 17762
intro 17763
imp 17688 17680
imp 2230 17765
imp 17295 17766
imp 17712 17704
imp 301 17768
imp 17358 17769
all 17770
spec 1995 127 3632
spec 17771 112 17772
spec 17767 17 17773
mp 2243 17774 3632
mp 610 17775 3632
mp 2317 17776 3632
= 128 17
imp 17778 89
all 17779
imp 17780 89
imp 108 848
imp 17781 17782
all 17783
spec 125 5 3632
spec 17784 1 17785
spec 123 127 17786
imp 17338 1233
imp 17788 89
imp 17789 89
imp 466 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
= 128 359
imp 17799 89
all 17800
imp 17801 89
imp 1585 11443
all 17803
all 17804
imp 17805 1605
imp 17806 89
imp 17807 89
imp 466 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17310 121
imp 17816 17817
imp 17802 17818
imp 2768 17819
= 2244 750
imp 17821 89
all 17822
imp 17823 89
imp 15743 17375
all 17825
all 17826
= 358 15748
imp 17828 89
all 17829
imp 17830 89
+ 15753 127
= 17 17832
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17831 17837
imp 17838 89
imp 17839 89
imp 17827 17840
imp 17841 89
imp 17842 89
imp 466 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17389 108
imp 17851 17852
imp 17824 17853
imp 5977 17854
all 17855
= 4829 112
imp 17857 89
all 17858
imp 17859 89
imp 16544 17456
all 17861
all 17862
= 358 16549
imp 17864 89
all 17865
imp 17866 89
+ 16554 127
= 17 17868
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
imp 17867 17873
imp 17874 89
imp 17875 89
imp 17863 17876
imp 17877 89
imp 17878 89
imp 466 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 1162 17456
all 17888
all 17889
imp 17890 1197
imp 17891 89
imp 17892 89
imp 466 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 108
imp 17887 17902
imp 17860 17903
imp 6132 17904
all 17905
all 17906
imp 17536 2207
imp 17908 89
imp 17909 89
imp 466 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 1162 17533
all 17919
all 17920
imp 17921 1197
imp 17922 89
imp 17923 89
imp 466 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 108
imp 17918 17933
imp 132 17934
imp 5802 17935
all 17936
all 17937
all 17938
spec 2238 359 3632
spec 17939 17 17940
spec 17907 112 17941
spec 17856 5 17942
spec 17820 1 17943
imp 2085 223
imp 1695 17945
imp 108 223
imp 301 17947
all 17948
spec 125 51 3632
spec 17949 450 17950
spec 17946 359 17951
spec 102 51 3632
mp 1695 17952 17953
mp 17295 17954 3632
mp 1451 17944 17955
mp 17335 17956 3632
mp 17798 17957 3632
mp 2292 17958 3632
mp 108 17787 17959
mp 2296 17960 3632
intro 17961
mp 2300 3632 3632
intro 17963
intro 17964
mp 2302 3632 17965
intro 17966
dne 17967
mp 2300 17962 17968
intro 17969
mp 2296 3632 3632
intro 17971
intro 17972
mp 2302 3632 17973
intro 17974
dne 17975
mp 2296 17970 17976
intro 17977
mp 2303 3632 3632
intro 17979
intro 17980
mp 2305 3632 17981
intro 17982
dne 17983
mp 2303 17978 17984
intro 17985
mp 2292 3632 3632
intro 17987
intro 17988
mp 2305 3632 17989
intro 17990
dne 17991
mp 2292 17986 17992
intro 17993
mp 2306 17994 3632
mp 17414 3632 17995
intro 17996
gen 17997
mp 2308 17777 17998
intro 17999
dne 18000
intro 18001
intro 18002
intro 18003
intro 18004
intro 18005
gen 18006
gen 18007
gen 18008
gen 18009
gen 18010
mp 2395 17764 18011
intro 18012
all 282
imp 18014 89
= 1070 279
imp 18016 89
all 18017
imp 18018 89
= 147 385
imp 18020 89
all 18021
imp 18022 89
= 1507 5
imp 18024 89
all 18025
imp 18026 89
= 147 5
imp 18028 89
all 18029
imp 18030 89
imp 18027 18031
imp 18023 18032
+ 1289 1
= 18034 17
imp 18035 89
all 18036
imp 18037 89
= 18034 5
imp 18039 89
all 18040
imp 18041 89
imp 108 18042
imp 18038 18043
all 18044
spec 125 70 3632
spec 18045 69 18046
spec 18033 112 18047
= 113 112
imp 18049 89
all 18050
imp 18051 89
= 147 395
imp 18053 89
all 18054
imp 18055 89
imp 108 18056
imp 14838 18057
= 16577 17085
imp 18059 89
all 18060
imp 18061 89
imp 108 18062
imp 17196 18063
all 18064
= 9755 148
imp 18066 89
all 18067
imp 18068 89
imp 108 18069
imp 17860 18070
all 18071
all 18072
spec 157 17 3632
spec 18073 17 18074
spec 18065 1 18075
spec 18058 5 18076
spec 92 17 3632
mp 18052 18077 18078
mp 204 18079 3632
mp 18019 18048 18080
imp 400 89
all 18082
imp 18083 89
imp 610 18084
imp 18085 89
imp 5705 18086
imp 18087 89
all 398
imp 18089 89
imp 18088 18090
= 254 750
imp 18092 89
imp 253 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 301 18098
imp 18099 89
imp 297 18100
imp 18101 89
all 18093
imp 18103 89
imp 18102 18104
all 18105
spec 448 112 3632
spec 18106 17 18107
spec 18091 5 18108
mp 291 18109 3632
mp 18015 18081 18110
intro 18111
mp 2375 3632 18112
= 358 127
imp 18114 89
all 18115
imp 18116 89
spec 181 112 3632
= 358 148
imp 18119 89
all 18120
imp 18121 89
= 1589 146
imp 18123 89
all 18124
imp 18125 89
imp 18031 10657
imp 18126 18127
spec 14763 70 14764
spec 18128 112 18129
* 112 168
+ 18131 1
= 18132 148
imp 18133 89
all 18134
imp 18135 89
= 358 18131
imp 18137 89
all 18138
imp 18139 89
* 127 231
= 1589 18141
imp 18142 89
all 18143
imp 18144 89
+ 18141 1
= 18146 5
imp 18147 89
all 18148
imp 18149 89
imp 18150 10657
imp 18145 18151
spec 14763 2363 14764
spec 18152 70 18153
* 127 6
= 1589 18155
imp 18156 89
all 18157
imp 18158 89
imp 18088 18159
imp 610 18160
= 1477 2363
imp 18162 89
all 18163
imp 18164 89
imp 18102 18165
imp 301 18166
all 18167
spec 2371 112 3632
spec 18168 17 18169
spec 18161 5 18170
mp 274 18171 3632
mp 291 18172 3632
mp 18140 18154 18173
= 18146 395
imp 18175 89
all 18176
imp 18177 89
imp 14587 18178
imp 14838 18179
spec 18065 6 18075
spec 18180 1 18181
mp 18052 18182 18078
imp 204 89
spec 355 1 3632
spec 354 5 18185
mp 18184 18186 3632
mp 186 18183 18187
mp 18136 18174 18188
mp 18122 18130 18189
mp 2374 18190 3632
mp 18117 18118 18191
intro 18192
dne 18193
intro 18194
mp 2376 18113 18195
intro 18196
intro 18197
intro 18198
gen 18199
gen 18200
gen 18201
gen 18202
mp 2385 18013 18203
intro 18204
mp 302 3632 3632
intro 18206
intro 18207
mp 304 3632 18208
intro 18209
dne 18210
mp 301 18211 3632
+ 5 279
s 18213
+ 18214 1
= 18215 18131
imp 18216 89
all 18217
imp 18218 89
= 358 18214
imp 18220 89
all 18221
imp 18222 89
+ 17 385
s 18224
= 1589 18225
imp 18226 89
all 18227
imp 18228 89
+ 18225 1
= 18230 5
imp 18231 89
all 18232
imp 18233 89
imp 18234 10657
imp 18229 18235
+ 1 69
s 18237
spec 14763 18238 14764
spec 18236 2363 18239
= 231 18238
spec 14793 18238 14794
= 357 193
= 1 18213
= 18213 8
refl 18237
law 18246
subst 18245 69 2139 11127 18247
subst 18244 18237 11042 18248 18247
subst 11118 11042 18237 18249 11131
= 1 687
subst 18251 254 112 3632 11129
subst 3629 254 18237 18250 18252
refl 231
law 18254
subst 18243 112 18237 18253 18255
mp 18241 18242 18256
mp 18223 18240 18257
+ 112 279
+ 18259 1
= 18260 18131
imp 18261 89
all 18262
imp 18263 89
= 18215 18259
imp 18265 89
all 18266
imp 18267 89
+ 127 385
= 18230 18269
imp 18270 89
all 18271
imp 18272 89
+ 18269 1
= 18274 5
imp 18275 89
all 18276
imp 18277 89
imp 18278 18234
imp 18273 18279
+ 112 1358
s 18281
+ 18282 1
= 18283 17
imp 18284 89
all 18285
imp 18286 89
= 18283 5
imp 18288 89
all 18289
imp 18290 89
imp 108 18291
imp 18287 18292
all 18293
+ 17 69
spec 125 18238 3632
spec 18294 18295 18296
spec 18280 2363 18297
= 280 279
imp 18299 89
all 18300
imp 18301 89
= 18230 11220
imp 18303 89
all 18304
imp 18305 89
imp 18027 18306
imp 16432 18307
+ 112 17
s 18309
+ 18310 1
= 18311 717
imp 18312 89
all 18313
imp 18314 89
imp 108 18315
imp 384 18316
all 18317
spec 2361 1 3632
spec 2360 17 18319
spec 18318 69 18320
spec 18308 69 18321
mp 253 18322 3632
spec 92 69 3632
mp 18302 18323 18324
mp 18268 18298 18325
= 18295 2363
= 18259 1
imp 18328 18278
spec 110 18295 3632
spec 18329 2363 18330
+ 2139 17
= 1 18131
= 18131 1
* 17 8647
+ 51 17
* 112 18336
= 18337 1
+ 17 2139
= 113 10417
spec 15 17 3632
spec 18340 2139 18341
+ 9909 69
+ 9911 279
= 18344 1
= 18259 113
refl 18295
law 18347
subst 18346 69 2139 11127 18348
= 18344 11211
refl 18343
law 18351
subst 18350 9909 17 9917 18352
subst 18345 18295 18339 18349 18353
spec 9929 5 9936
subst 18338 18343 18339 18354 18355
subst 18338 18339 18332 18342 18356
= 18131 313
= 168 1
= 25 42
spec 15 5 3632
spec 18360 51 18361
+ 17 51
= 1 18363
= 18363 1
+ 17 0
s 18366
= 18367 193
refl 10838
law 18369
subst 18368 10837 5 14117 18370
addS 5 0
law 18372
subst 18365 10838 6 18371 18373
refl 10832
law 18375
subst 18364 10832 6 18374 18376
subst 18359 10832 8647 18362 18377
refl 2363
law 18379
subst 18358 6 8647 18378 18380
subst 18334 18335 18332 18357 18381
subst 18333 2363 18332 18382 18380
subst 18328 18339 18332 18342 18349
subst 18328 18332 2363 18383 18384
mp 18327 18331 18385
mp 18264 18326 18386
mp 18219 18258 18387
intro 18388
mp 255 3632 3632
intro 18390
intro 18391
mp 257 3632 18392
intro 18393
dne 18394
mp 255 18389 18395
intro 18396
mp 257 3632 11256
intro 18398
dne 18399
mp 253 18397 18400
intro 18401
mp 258 18402 3632
mp 18140 3632 18403
intro 18404
gen 18405
mp 260 18212 18406
intro 18407
dne 18408
intro 18409
intro 18410
gen 18411
gen 18412
gen 18413
mp 2372 18205 18414
intro 18415
+ 357 17
+ 18417 1
= 18418 135
imp 18419 89
all 18420
imp 18421 89
= 2352 18417
imp 18423 89
all 18424
imp 18425 89
+ 359 112
s 18427
+ 18428 1
+ 360 112
= 18429 18430
imp 18431 89
all 18432
imp 18433 89
+ 18430 1
= 18435 5
imp 18436 89
all 18437
imp 18438 89
= 18429 5
imp 18440 89
all 18441
imp 18442 89
imp 18439 18443
imp 18434 18444
+ 1293 1
= 18446 17
imp 18447 89
all 18448
imp 18449 89
= 18446 5
imp 18451 89
all 18452
imp 18453 89
imp 108 18454
imp 18450 18455
all 18456
+ 231 5
s 135
spec 125 18459 3632
spec 18457 18458 18460
spec 18445 25 18461
= 18459 18458
= 2351 1
imp 18464 18443
spec 110 18459 3632
spec 18465 18458 18466
= 1 18417
s 128
= 358 18469
spec 11 112 3632
spec 18470 5 18471
refl 18458
law 18473
subst 18468 18458 18459 18472 18474
mp 18463 18467 18475
mp 18426 18462 18476
= 1589 127
imp 18478 89
all 18479
imp 18480 89
= 18435 11220
imp 18482 89
all 18483
imp 18484 89
imp 121 18485
imp 18481 18486
= 1477 359
imp 18488 89
all 18489
imp 18490 89
+ 1001 17
+ 18492 1
= 18493 717
imp 18494 89
all 18495
imp 18496 89
imp 108 18497
imp 18491 18498
all 18499
= 15880 112
imp 18501 89
all 18502
imp 18503 89
+ 3167 17
+ 18505 1
= 18506 135
imp 18507 89
all 18508
imp 18509 89
imp 108 18510
imp 18504 18511
all 18512
all 18513
spec 144 231 3632
spec 18514 17 18515
spec 18500 5 18516
spec 18487 1 18517
mp 430 18518 3632
mp 108 18519 3632
mp 18422 18477 18520
intro 18521
intro 18522
gen 18523
gen 18524
gen 18525
gen 18526
mp 2362 18416 18527
intro 18528
imp 614 89
spec 354 112 18185
= 380 112
imp 18532 89
all 18533
imp 18534 89
spec 181 17 3632
imp 121 2325
imp 430 18537
= 1589 17
imp 18539 89
all 18540
imp 18541 89
imp 108 10657
imp 18542 18543
all 18544
spec 125 168 3632
spec 18545 5 18546
spec 18538 17 18547
mp 2321 18548 3632
imp 2296 17335
imp 17349 18550
imp 17331 18551
imp 17295 18552
imp 16600 17414
imp 17428 18554
imp 17410 18555
imp 17358 18556
all 18557
imp 16626 625
imp 17505 18559
imp 17491 18560
imp 17438 18561
all 18562
all 18563
imp 17582 2336
imp 17568 18565
imp 17516 18566
all 18567
all 18568
all 18569
spec 2343 127 3632
spec 18570 112 18571
spec 18564 17 18572
spec 18558 5 18573
spec 18553 1 18574
mp 2243 18575 3632
mp 2317 18576 3632
mp 1280 18577 3632
mp 614 18578 3632
mp 625 18549 18579
mp 18535 18536 18580
intro 18581
mp 18530 18531 18582
intro 18583
intro 18584
intro 18585
intro 18586
gen 18587
gen 18588
gen 18589
gen 18590
gen 18591
mp 2350 18529 18592
intro 18593
imp 2321 89
imp 2325 89
imp 18596 614
spec 1999 17 3632
spec 18597 5 18598
spec 14763 1 14764
spec 18544 112 18600
imp 17349 10657
imp 430 18602
imp 17331 18603
imp 2230 18604
imp 17295 18605
imp 17428 14760
imp 18542 18607
imp 17410 18608
imp 1451 18609
imp 17358 18610
all 18611
imp 17505 16763
imp 2321 18613
imp 17491 18614
imp 2768 18615
imp 17438 18616
all 18617
all 18618
imp 17582 2325
imp 2321 18620
imp 17568 18621
imp 610 18622
imp 17516 18623
all 18624
all 18625
all 18626
spec 2334 127 3632
spec 18627 112 18628
spec 18619 17 18629
spec 18612 5 18630
spec 18606 1 18631
mp 2243 18632 3632
spec 17949 1 17950
spec 17948 112 18634
imp 17349 223
imp 17428 223
all 18637
spec 1388 127 3632
spec 17946 127 17951
mp 1695 18640 17953
mp 2243 18641 3632
mp 2230 18639 18642
spec 18638 5 18643
spec 18636 1 18644
mp 1280 18645 3632
mp 223 18635 18646
mp 614 18647 3632
mp 610 18633 18648
mp 2317 18649 3632
mp 2321 18650 3632
mp 1280 18651 3632
mp 2325 18601 18652
mp 614 18653 3632
mp 18117 18118 18654
intro 18655
mp 18595 18599 18656
intro 18657
intro 18658
intro 18659
intro 18660
gen 18661
gen 18662
gen 18663
gen 18664
gen 18665
mp 2344 18594 18666
intro 18667
= 8993 17
imp 18669 89
all 18670
imp 18671 89
* 17 757
= 1477 18673
imp 18674 89
all 18675
imp 18676 89
+ 18673 1
= 18678 5
imp 18679 89
all 18680
imp 18681 89
imp 18682 14760
imp 18677 18683
* 1 359
spec 16766 18685 16767
spec 18684 5 18686
mp 2300 18687 3632
imp 11308 2265
all 18689
all 18690
= 11536 11314
imp 18692 89
all 18693
imp 18694 89
+ 11319 11534
= 17 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18695 18701
imp 18702 89
imp 18703 89
imp 18691 18704
imp 18705 89
imp 18706 89
imp 466 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 11369 11443
all 18716
all 18717
* 127 935
s 18719
+ 18720 1
= 18721 11375
imp 18722 89
all 18723
imp 18724 89
+ 11380 18719
= 17 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 18725 18731
imp 18732 89
imp 18733 89
imp 18718 18734
imp 18735 89
imp 18736 89
imp 466 18737
imp 18738 89
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
all 18743
imp 18744 89
imp 17805 2281
imp 18746 89
imp 18747 89
imp 466 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 18682
imp 18745 18757
imp 18481 18758
imp 2768 18759
= 169 1417
imp 18761 89
all 18762
imp 18763 89
imp 18764 17375
all 18765
all 18766
s 1414
* 18768 5
s 18769
= 358 18770
imp 18771 89
all 18772
imp 18773 89
* 1 18770
+ 18775 127
= 17 18776
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
imp 18774 18781
imp 18782 89
imp 18783 89
imp 18767 18784
imp 18785 89
imp 18786 89
imp 466 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 17827 15762
imp 18796 89
imp 18797 89
imp 466 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 108
imp 18795 18807
imp 18491 18808
imp 5977 18809
all 18810
imp 3490 17456
all 18812
all 18813
= 358 3496
imp 18815 89
all 18816
imp 18817 89
+ 3501 127
= 17 18819
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18818 18824
imp 18825 89
imp 18826 89
imp 18814 18827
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
imp 18838 17902
imp 18504 18839
imp 6132 18840
all 18841
all 18842
spec 17939 231 17940
spec 18843 17 18844
spec 18811 18685 18845
spec 18760 5 18846
mp 1451 18847 17955
mp 430 18848 3632
* 112 935
s 18850
+ 18851 1
= 18852 11375
imp 18853 89
all 18854
imp 18855 89
+ 11380 18850
= 17 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
imp 18856 18862
imp 18863 89
imp 18864 89
imp 18718 18865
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
imp 17310 18876
imp 1005 17375
all 18878
all 18879
* 112 1416
s 18881
+ 18882 1
= 18883 1014
imp 18884 89
all 18885
imp 18886 89
+ 1019 18881
= 17 18888
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 18887 18893
imp 18894 89
imp 18895 89
imp 18880 18896
imp 18897 89
imp 18898 89
imp 466 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 17505 18907
all 18908
spec 1042 359 3632
spec 18909 112 18910
spec 18877 1 18911
mp 2292 18912 3632
mp 18715 18849 18913
mp 17798 18914 3632
mp 18672 18688 18915
intro 18916
mp 2300 18917 17968
intro 18918
mp 2296 18919 17976
intro 18920
mp 2303 18921 17984
intro 18922
mp 2292 18923 17992
intro 18924
mp 2306 18925 3632
mp 18542 3632 18926
intro 18927
gen 18928
mp 2308 17777 18929
intro 18930
dne 18931
intro 18932
intro 18933
intro 18934
intro 18935
intro 18936
gen 18937
gen 18938
gen 18939
gen 18940
gen 18941
mp 2335 18668 18942
intro 18943
= 313 5
imp 18945 89
all 18946
imp 18947 89
imp 192 121
imp 18948 18949
spec 2190 5 3632
spec 18950 1 18951
= 2244 127
imp 18953 89
all 18954
imp 18955 89
imp 15743 2265
all 18957
all 18958
= 1589 15748
imp 18960 89
all 18961
imp 18962 89
+ 15753 359
= 17 18964
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
imp 18963 18969
imp 18970 89
imp 18971 89
imp 18959 18972
imp 18973 89
imp 18974 89
imp 466 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 2292 18948
imp 18983 18984
imp 18956 18985
= 4829 359
imp 18987 89
all 18988
imp 18989 89
imp 16544 11443
all 18991
all 18992
imp 18993 17876
imp 18994 89
imp 18995 89
imp 466 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 17310 2187
imp 19004 19005
imp 18990 19006
all 19007
= 4897 112
imp 19009 89
all 19010
imp 19011 89
imp 1473 17375
all 19013
all 19014
= 358 1480
imp 19016 89
all 19017
imp 19018 89
+ 1485 127
= 17 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19019 19025
imp 19026 89
imp 19027 89
imp 19015 19028
imp 19029 89
imp 19030 89
imp 466 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 1162 17375
all 19040
all 19041
imp 19042 1197
imp 19043 89
imp 19044 89
imp 466 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 19053 2187
imp 19039 19054
imp 19012 19055
all 19056
all 19057
imp 17459 2207
imp 19059 89
imp 19060 89
imp 466 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 17901 2187
imp 19069 19070
imp 132 19071
all 19072
all 19073
all 19074
spec 2225 127 3632
spec 19075 112 19076
spec 19058 17 19077
spec 19008 5 19078
spec 18986 1 19079
mp 132 19080 3632
mp 2218 19081 3632
mp 2023 19082 3632
mp 2187 18952 19083
spec 14230 1 14231
imp 2292 223
mp 2230 18639 3632
spec 18638 17 19087
spec 19086 1 19088
mp 2023 19089 3632
mp 223 19085 19090
subst 1748 1 0 3632 11612
mp 2531 19091 19092
intro 19093
mp 192 19084 19094
intro 19095
intro 19096
intro 19097
intro 19098
gen 19099
gen 19100
gen 19101
gen 19102
gen 19103
mp 2239 18944 19104
intro 19105
imp 17428 89
all 19107
imp 17505 89
all 19109
imp 19110 89
spec 1047 359 3632
spec 19111 1 19112
= 9931 112
imp 19114 89
all 19115
imp 19116 89
* 359 1
= 19118 5
imp 19119 89
all 19120
imp 19121 89
imp 17299 18972
imp 19123 89
imp 19124 89
imp 466 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
* 750 112
s 19134
+ 19135 1
= 19136 15748
imp 19137 89
all 19138
imp 19139 89
+ 15753 19134
= 17 19141
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 19140 19146
imp 19147 89
imp 19148 89
imp 17299 19149
imp 19150 89
imp 19151 89
imp 466 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
s 2802
+ 19161 1
= 19162 16549
imp 19163 89
all 19164
imp 19165 89
+ 16554 2802
= 17 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 19166 19172
imp 19173 89
imp 19174 89
imp 17378 19175
imp 19176 89
imp 19177 89
imp 466 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
= 395 1
imp 17389 19187
imp 19186 19188
imp 1473 17456
all 19190
all 19191
imp 19192 19028
imp 19193 89
imp 19194 89
imp 466 19195
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 19192 16879
imp 19204 89
imp 19205 89
imp 466 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
all 19212
imp 19213 89
imp 19214 104
imp 19203 19215
all 19216
imp 17921 1233
imp 19218 89
imp 19219 89
imp 466 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 17932 104
imp 19228 19229
all 19230
all 19231
spec 1249 750 3632
spec 19232 127 19233
spec 19217 313 19234
spec 19189 17 19235
imp 749 17375
all 19237
all 19238
= 19162 17643
imp 19240 89
all 19241
imp 19242 89
+ 17648 2802
= 17 19244
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
imp 19243 19249
imp 19250 89
imp 19251 89
imp 19239 19252
imp 19253 89
imp 19254 89
imp 466 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
= 169 13628
imp 19264 89
all 19265
imp 19266 89
imp 19267 17375
all 19268
all 19269
s 3086
+ 19271 1
+ 935 359
s 19273
* 19274 5
s 19275
= 19272 19276
imp 19277 89
all 19278
imp 19279 89
* 1 19276
+ 19281 3086
= 17 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 19280 19287
imp 19288 89
imp 19289 89
imp 19270 19290
imp 19291 89
imp 19292 89
imp 466 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19053 19301
+ 1390 750
= 169 19303
imp 19304 89
all 19305
imp 19306 89
imp 19307 17456
all 19308
all 19309
* 902 112
s 19311
+ 19312 1
+ 1416 127
s 19314
* 19315 5
s 19316
= 19313 19317
imp 19318 89
all 19319
imp 19320 89
* 1 19317
+ 19322 19311
= 17 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 19321 19328
imp 19329 89
imp 19330 89
imp 19310 19331
imp 19332 89
imp 19333 89
imp 466 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 17582 19342
all 19343
= 1477 16549
imp 19345 89
all 19346
imp 19347 89
+ 16554 750
= 17 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19348 19354
imp 19355 89
imp 19356 89
imp 18993 19357
imp 19358 89
imp 19359 89
imp 466 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19015 16879
imp 19369 89
imp 19370 89
imp 466 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 895 17533
all 19380
all 19381
imp 19382 989
imp 19383 89
imp 19384 89
imp 466 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
+ 1648 750
= 169 19394
imp 19395 89
all 19396
imp 19397 89
imp 19398 17533
all 19399
all 19400
+ 1469 127
s 19402
* 19403 5
s 19404
= 1291 19405
imp 19406 89
all 19407
imp 19408 89
* 1 19405
+ 19410 1289
= 17 19411
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 19409 19416
imp 19417 89
imp 19418 89
imp 19401 19419
imp 19420 89
imp 19421 89
imp 466 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 19393 19430
all 19431
all 19432
imp 19379 19433
* 5 1639
s 19435
+ 19436 1
= 19437 491
imp 19438 89
all 19439
imp 19440 89
+ 496 19435
= 127 19442
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 19441 19447
imp 19448 89
imp 485 19449
imp 895 19450
all 19451
all 19452
imp 19453 989
imp 19454 89
imp 19455 89
imp 466 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 1285 19450
all 19465
all 19466
imp 19467 1309
imp 19468 89
imp 19469 89
imp 466 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19464 19478
all 19479
all 19480
imp 17582 19481
all 19482
spec 1326 750 3632
spec 19483 359 19484
spec 19434 112 19485
mp 19368 19486 3632
spec 19344 5 19487
spec 19302 1 19488
mp 17428 19489 3632
subst 19263 717 127 3632 19490
mp 19160 19236 19491
mp 19133 19492 3632
= 313 313
= 9931 395
imp 19495 89
spec 19496 1 3632
refl 313
law 19498
mp 19494 19497 19499
intro 19500
subst 19122 313 17 19493 19501
mp 19117 3632 19502
intro 19503
gen 19504
mp 19108 19113 19505
intro 19506
dne 19507
mp 533 3632 19508
intro 19509
gen 19510
mp 131 3632 19511
intro 19512
dne 19513
intro 19514
intro 19515
intro 19516
gen 19517
gen 19518
gen 19519
gen 19520
gen 19521
mp 2226 19106 19522
intro 19523
all 1342
imp 19525 89
= 113 148
imp 19527 89
all 19528
imp 19529 89
= 128 146
imp 19531 89
all 19532
imp 19533 89
imp 18031 848
imp 19534 19535
spec 17213 70 17214
spec 19536 5 19537
= 128 395
imp 19539 89
all 19540
imp 19541 89
imp 223 19542
spec 547 17 3632
spec 19543 1 19544
spec 11663 1 11664
mp 97 19546 14595
subst 191 0 1 3632 11669
mp 191 3632 19548
intro 19549
mp 11661 19547 19550
mp 223 19545 19551
mp 19530 19538 19552
= 148 1
imp 19554 18031
spec 110 70 3632
spec 19555 5 19556
mp 2184 19557 3632
mp 19526 19553 19558
intro 19559
mul0 17
law 19561
= 148 313
refl 70
law 19564
subst 19563 1 0 3632 19565
subst 19554 16311 0 19562 19566
= 1 148
subst 19568 70 5 3632 19565
subst 402 70 0 19567 19569
mp 269 3632 19570
intro 19571
mp 192 19560 19572
mp 117 3632 19573
intro 19574
gen 19575
mp 2186 3632 19576
intro 19577
dne 19578
intro 19579
intro 19580
gen 19581
gen 19582
mp 2191 19524 19583
intro 19584
= 51 51
imp 1689 19586
+ 1700 51
= 19588 51
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
imp 2417 19593
imp 19594 89
imp 1695 19595
imp 19596 89
imp 19587 19597
imp 19598 89
imp 1689 2642
= 2617 51
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 2616 19605
imp 19606 89
imp 1695 19607
imp 19608 89
imp 19600 19609
imp 19610 89
imp 2181 104
imp 19611 19612
all 19613
imp 268 2642
= 1051 51
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 952 19620
imp 19621 89
imp 274 19622
imp 19623 89
imp 19615 19624
imp 19625 89
imp 268 1131
= 314 51
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 253 19632
imp 19633 89
imp 274 19634
imp 19635 89
imp 19627 19636
imp 19637 89
imp 19638 104
imp 19626 19639
all 19640
all 19641
spec 1067 51 3632
spec 19642 450 19643
spec 19614 1 19644
spec 19613 51 19645
mp 2181 19646 3632
* 450 0
+ 19648 51
= 19649 51
imp 19650 89
imp 2417 19651
imp 19652 89
+ 19648 1
= 19654 51
imp 19655 89
imp 1753 19656
imp 19657 89
imp 19658 2181
= 10644 51
imp 19660 89
imp 1753 19661
imp 19662 89
imp 19663 2181
all 19664
= 254 51
imp 19666 89
imp 253 19667
imp 19668 89
imp 19669 19638
all 19670
all 19671
spec 329 51 3632
spec 19672 450 19673
spec 19665 0 19674
spec 19659 51 19675
= 451 6
imp 19677 89
all 19678
imp 19679 89
imp 223 19680
spec 175 51 3632
spec 19681 51 19682
spec 92 51 3632
mp 2697 19683 19684
mp 2417 3632 19685
= 19649 1
+ 0 51
spec 3 51 3632
= 19649 10829
= 19648 1
* 8622 0
mul0 8622
law 19693
* 1 0
= 19648 19695
refl 19648
law 19697
subst 19696 450 8622 8673 19698
subst 19691 19692 0 19694 19699
refl 19649
law 19701
subst 19690 19648 0 19700 19702
subst 19687 19688 51 19689 19703
mp 19650 19686 19704
intro 19705
mp 19653 19676 19706
mp 19599 19647 19707
intro 19708
gen 19709
mp 2183 19585 19710
intro 19711
imp 1899 89
spec 198 1 3632
mp 192 19714 3632
imp 2008 191
imp 1280 2031
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 274 19721
imp 2004 19722
imp 19723 89
imp 1069 19724
imp 19725 89
imp 19726 89
imp 19716 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 2248 191
= 380 1088
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 552 19738
imp 19739 89
imp 19740 89
imp 11530 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 301 19746
imp 2243 19747
imp 19748 89
imp 297 19749
imp 19750 89
imp 19751 89
imp 19733 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
subst 331 5 193 3632 14187
= 2097 1088
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 2095 19763
imp 19764 89
imp 19765 89
imp 11530 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 2091 19771
imp 2243 19772
imp 19773 89
imp 2087 19774
imp 19775 89
imp 19776 89
imp 19733 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
spec 2123 17 3632
imp 1953 89
imp 848 89
imp 19785 278
spec 355 17 3632
spec 19786 51 19787
mp 19784 19788 3632
mp 1949 19783 19789
spec 19782 1 19790
subst 19757 193 5 19758 19791
mp 19732 3632 19792
intro 19793
gen 19794
mp 196 19715 19795
intro 19796
dne 19797
mp 2167 3632 19798
intro 19799
spec 2165 0 3632
imp 1953 1900
imp 470 1178
all 19803
all 19804
imp 19805 1119
imp 19806 89
imp 19807 89
imp 466 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19816 2063
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 223 19821
imp 1949 19822
imp 19823 89
imp 1902 19824
imp 19825 89
imp 19826 89
imp 19802 19827
imp 19828 89
spec 2160 5 3632
subst 19829 0 1 19092 19830
mp 1942 19801 19831
intro 19832
mp 2167 3632 19833
intro 19834
mp 192 19800 19835
intro 19836
dne 19837
mp 2167 3632 19838
intro 19839
imp 1953 19829
spec 2163 5 3632
spec 19841 1 19842
mp 1899 19843 3632
mp 1942 19801 19844
intro 19845
mp 2167 3632 19846
intro 19847
mp 19713 19840 19848
intro 19849
dne 19850
gen 19851
gen 19852
mp 2169 19712 19853
intro 19854
mp 1901 3632 16358
mp 1902 3632 16358
spec 181 51 3632
imp 121 2085
imp 1949 19859
imp 108 2085
imp 1906 19861
all 19862
spec 125 450 3632
spec 19863 5 19864
spec 19860 51 19865
mp 1906 19866 3632
mp 1899 19867 3632
mp 2412 19858 19868
intro 19869
dne 19870
intro 19871
intro 19872
mp 1936 19857 19873
intro 19874
mp 1939 19856 19875
intro 19876
intro 19877
gen 19878
gen 19879
mp 2164 19855 19880
intro 19881
mp 2129 3632 16358
mp 2130 3632 16358
spec 181 0 3632
= 2 0
imp 19886 89
all 19887
imp 19888 89
imp 97 223
imp 2134 19890
spec 17949 0 17950
spec 19891 0 19892
mp 2134 19893 3632
spec 92 0 3632
mp 19889 19894 19895
mp 2134 19885 19896
intro 19897
dne 19898
intro 19899
intro 19900
mp 2154 19884 19901
intro 19902
mp 2157 19883 19903
intro 19904
gen 19905
mp 2161 19882 19906
intro 19907
s 6
= 19909 0
imp 19910 191
= 219 489
imp 19912 89
all 19913
imp 19914 89
= 8 2096
imp 19916 89
all 19917
imp 19918 89
s 2096
+ 19920 1
= 19921 1969
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 19919 19926
imp 19927 89
imp 19928 89
imp 1968 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19915 19934
imp 1949 19935
imp 19936 89
imp 19911 19937
imp 19938 89
imp 19939 89
imp 1954 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
imp 2121 19945
all 19946
imp 1899 191
= 451 1921
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
imp 2128 19953
imp 19954 89
imp 19955 89
imp 1000 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 2697 19961
imp 1906 19962
imp 19963 89
imp 2693 19964
imp 19965 89
imp 19966 89
imp 19948 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
ind 2121
imp 2692 1900
= 451 2139
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 2128 19979
imp 19980 89
imp 19981 89
imp 1130 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 2697 19987
imp 2085 19988
imp 19989 89
imp 19974 19990
imp 19991 89
imp 19992 89
imp 2129 19993
imp 19994 89
spec 19970 0 3632
spec 1944 1 3632
spec 1943 51 19997
mp 2085 19998 3632
mp 19995 19996 19999
intro 20000
mp 19972 19973 20001
= 489 0
imp 20003 191
= 219 2096
imp 20005 89
all 20006
imp 20007 89
= 8 1012
imp 20009 89
all 20010
imp 20011 89
s 1012
+ 20013 1
= 20014 486
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 20012 20019
imp 20020 89
imp 20021 89
imp 1280 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20008 20027
imp 2004 20028
imp 20029 89
imp 20004 20030
imp 20031 89
imp 20032 89
imp 19716 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
= 219 231
imp 20039 89
all 20040
imp 20041 89
= 168 0
imp 20043 191
= 8 357
imp 20045 89
all 20046
imp 20047 89
+ 1012 1
= 20049 486
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20048 20054
imp 20055 89
imp 20056 89
imp 1280 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
imp 20042 20062
imp 2004 20063
imp 20064 89
imp 20044 20065
imp 20066 89
imp 20067 89
imp 19716 20068
imp 20069 89
imp 20070 20062
imp 20042 20071
imp 2004 20072
imp 19754 19746
imp 301 20074
imp 2243 20075
all 20076
spec 1995 17 3632
spec 20077 6 20078
spec 20073 1 20079
mp 1949 20080 3632
spec 229 5 3632
mp 2091 20081 20082
mp 2118 20083 3632
= 2096 0
imp 20085 191
= 219 1012
imp 20087 89
all 20088
imp 20089 89
= 8 3175
imp 20091 89
all 20092
imp 20093 89
s 3175
+ 20095 1
= 20096 1088
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
imp 20094 20101
imp 20102 89
imp 20103 89
imp 11530 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 20090 20109
imp 2243 20110
imp 20111 89
imp 20086 20112
imp 20113 89
imp 20114 89
imp 19733 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 2008 2086
imp 20003 2086
imp 3171 1266
all 20123
all 20124
imp 20125 3191
imp 20126 89
imp 20127 89
imp 466 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 20022
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20008 20141
imp 2004 20142
imp 20143 89
imp 20122 20144
imp 20145 89
imp 20146 89
imp 20121 20147
imp 20148 89
spec 20118 6 3632
imp 2248 20043
imp 191 20043
imp 18691 11352
imp 20153 89
imp 20154 89
imp 466 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
= 169 1088
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
imp 204 20168
imp 20169 89
imp 20170 89
imp 20163 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
imp 223 20176
imp 2243 20177
imp 20178 89
imp 20152 20179
imp 20180 89
imp 20181 89
imp 20151 20182
imp 20183 89
+ 1969 1
= 20185 2096
imp 20186 89
all 20187
imp 20188 89
* 17 359
+ 20190 1
= 20191 5
imp 20192 89
all 20193
imp 20194 89
= 8 20190
imp 20196 89
all 20197
imp 20198 89
= 1969 1
imp 20199 20200
imp 20195 20201
spec 214 1209 3632
spec 20202 489 20203
= 20014 5
imp 20205 89
all 20206
imp 20207 89
imp 20208 89
imp 20209 20012
spec 1999 489 3632
spec 20210 1209 20211
mp 19926 20212 3632
mp 20189 20204 20213
mp 2101 20214 3632
imp 1005 1178
all 20216
all 20217
* 112 750
s 20219
+ 20220 1
= 20221 1014
imp 20222 89
all 20223
imp 20224 89
+ 1019 20219
= 17 20226
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
imp 20225 20231
imp 20232 89
imp 20233 89
imp 20218 20234
imp 20235 89
imp 20236 89
imp 466 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20136 20184
imp 2243 20246
imp 4833 269
= 169 970
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
imp 204 20253
imp 20254 89
imp 20255 89
imp 11468 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 223 20261
imp 17295 20262
imp 20263 89
imp 2055 20264
imp 20265 89
imp 20266 89
imp 20248 20267
imp 20268 89
imp 11530 20269
imp 17295 20270
all 20271
spec 2080 112 3632
spec 20272 6 20273
spec 20247 1209 20274
mp 2004 20275 3632
= 11491 3177
imp 20277 89
all 20278
imp 20279 89
+ 3182 11489
= 17 20281
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
imp 20280 20286
imp 20287 89
imp 20288 89
imp 20125 20289
imp 20290 89
imp 20291 89
imp 466 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 2023 20300
spec 11562 5 11563
spec 20301 1 20302
mp 1968 20303 3632
mp 20245 20276 20304
subst 20184 1209 489 20215 20305
mp 20149 20150 20306
intro 20307
mp 20120 3632 20308
intro 20309
imp 20003 269
imp 2023 20022
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20008 20316
imp 2004 20317
imp 20318 89
imp 20311 20319
imp 20320 89
imp 20321 89
imp 2009 20322
imp 20323 89
spec 20118 5 3632
imp 20085 268
imp 2292 20104
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20090 20331
imp 2243 20332
imp 20333 89
imp 20326 20334
imp 20335 89
imp 20336 89
imp 2249 20337
imp 20338 89
imp 20018 20339
imp 20012 20340
imp 2023 20341
imp 20090 20342
imp 2243 20343
= 219 3175
imp 20345 89
all 20346
imp 20347 89
= 1012 0
imp 20349 269
= 8 11312
imp 20351 89
all 20352
imp 20353 89
s 11312
+ 20355 1
= 20356 970
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
imp 20354 20361
imp 20362 89
imp 20363 89
imp 11468 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20348 20369
imp 17295 20370
imp 20371 89
imp 20350 20372
imp 20373 89
imp 20374 89
imp 20248 20375
imp 20376 89
imp 20100 20377
imp 20094 20378
imp 11530 20379
imp 20348 20380
imp 17295 20381
all 20382
= 380 970
imp 20384 89
all 20385
imp 20386 89
imp 4901 269
= 358 1163
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 614 20393
imp 20394 89
imp 20395 89
imp 19053 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
imp 274 20401
imp 17358 20402
imp 20403 89
imp 270 20404
imp 20405 89
imp 20406 89
imp 20388 20407
imp 20408 89
imp 20387 20409
imp 552 20410
imp 17428 20411
imp 274 20412
imp 17358 20413
all 20414
all 20415
spec 2052 112 3632
spec 20416 489 20417
spec 20383 5 20418
spec 20344 1 20419
mp 2004 20420 3632
spec 229 168 3632
mp 20008 20421 20422
mp 1968 20423 3632
= 380 2096
imp 20425 89
all 20426
imp 20427 89
= 25 357
imp 20429 89
all 20430
imp 20431 89
imp 2325 108
imp 20432 20433
spec 125 1 3632
spec 124 168 20435
spec 20434 489 20436
mp 2095 20437 3632
spec 102 168 3632
mp 20428 20438 20439
mp 19919 20424 20440
mp 19925 20441 3632
mp 20324 20325 20442
intro 20443
mp 20120 3632 20444
intro 20445
mp 19926 20310 20446
intro 20447
dne 20448
intro 20449
mp 2101 3632 3632
intro 20451
intro 20452
mp 2103 3632 20453
intro 20454
dne 20455
mp 2101 20450 20456
intro 20457
mp 2095 3632 3632
intro 20459
intro 20460
mp 2103 3632 20461
intro 20462
dne 20463
mp 2095 20458 20464
intro 20465
mp 2104 3632 3632
intro 20467
intro 20468
mp 2106 3632 20469
intro 20470
dne 20471
mp 2104 20466 20472
intro 20473
mp 1968 3632 3632
intro 20475
intro 20476
mp 2106 3632 20477
intro 20478
dne 20479
mp 1968 20474 20480
intro 20481
mp 2107 20482 3632
mp 20120 3632 20483
intro 20484
gen 20485
mp 2109 20084 20486
intro 20487
dne 20488
mp 20038 3632 20489
intro 20490
gen 20491
mp 2120 3632 20492
intro 20493
dne 20494
intro 20495
gen 20496
mp 19947 20002 20497
intro 20498
gen 20499
mp 2124 19908 20500
intro 20501
= 7 1921
imp 20503 89
all 20504
imp 20505 89
imp 2008 268
imp 269 268
= 380 486
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
imp 552 20513
imp 20514 89
imp 20515 89
imp 11488 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 301 20521
imp 2004 20522
imp 20523 89
imp 20508 20524
imp 20525 89
imp 20526 89
imp 20507 20527
imp 20528 89
imp 2059 20529
imp 204 20530
imp 1208 20531
imp 301 20532
imp 2004 20533
imp 2248 269
= 358 1088
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 614 20540
imp 20541 89
imp 20542 89
imp 17349 20543
imp 20544 89
imp 20545 89
all 20546
imp 20547 89
imp 274 20548
imp 2243 20549
imp 20550 89
imp 270 20551
imp 20552 89
imp 20553 89
imp 20535 20554
imp 20555 89
imp 20512 20556
imp 552 20557
imp 1280 20558
imp 274 20559
imp 2243 20560
all 20561
= 358 970
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
imp 614 20567
imp 20568 89
imp 20569 89
imp 11468 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 274 20575
imp 17295 20576
imp 20577 89
imp 270 20578
imp 20579 89
imp 20580 89
imp 20248 20581
imp 20582 89
imp 19737 20583
imp 552 20584
imp 11530 20585
imp 274 20586
imp 17295 20587
all 20588
all 20589
spec 2052 17 3632
spec 20590 1 20591
spec 20562 5 20592
spec 20534 1 20593
mp 1949 20594 3632
imp 1208 223
imp 1280 223
all 20597
spec 1388 17 3632
spec 17946 17 17951
mp 1695 20600 17953
mp 1949 20601 3632
mp 274 20599 20602
spec 20598 5 20603
spec 20596 1 20604
mp 1000 20605 3632
mp 223 20595 20606
mp 1000 20607 3632
spec 92 1 3632
mp 92 20608 20609
+ 453 1
= 20611 1921
imp 20612 89
all 20613
imp 20614 89
= 7 453
imp 20616 89
all 20617
imp 20618 89
= 169 14846
imp 20620 89
all 20621
imp 20622 89
= 14847 5
imp 20624 89
all 20625
imp 20626 89
imp 20627 186
imp 20623 20628
s 55
spec 14590 20630 14591
spec 20629 11229 20631
= 193 20630
imp 10828 186
spec 110 193 3632
spec 20634 20630 20635
= 1 453
= 453 1
= 453 193
refl 20630
law 20640
subst 20639 55 1 10496 20641
subst 20638 193 10829 10850 20642
subst 20638 10829 219 10831 20643
subst 20637 20630 219 20644 20641
subst 10828 219 20630 20645 10851
mp 20633 20636 20646
mp 20619 20632 20647
= 1070 1921
imp 20649 89
all 20650
imp 20651 89
= 20611 148
imp 20653 89
all 20654
imp 20655 89
= 14847 146
imp 20657 89
all 20658
imp 20659 89
imp 18031 20627
imp 20660 20661
+ 14789 1
= 20663 17
imp 20664 89
all 20665
imp 20666 89
= 20663 5
imp 20668 89
all 20669
imp 20670 89
imp 108 20671
imp 20667 20672
all 20673
spec 125 20630 3632
spec 20674 70 20675
spec 20662 11229 20676
= 14847 395
imp 20678 89
all 20679
imp 20680 89
imp 108 20681
imp 301 20682
imp 2004 20683
= 14847 17085
imp 20685 89
all 20686
imp 20687 89
imp 108 20688
imp 301 20689
imp 2243 20690
all 20691
spec 14864 17 14865
spec 20692 1 20693
spec 20684 1 20694
mp 1949 20695 3632
mp 223 20696 20606
mp 92 20697 20609
mp 20656 20677 20698
= 70 11229
spec 19555 11229 19556
spec 11125 1 11126
mp 20700 20701 20702
mp 20652 20699 20703
mp 20615 20648 20704
mp 20506 20610 20705
intro 20706
intro 20707
gen 20708
gen 20709
gen 20710
mp 2081 20502 20711
intro 20712
imp 10698 2085
imp 2243 20714
spec 19863 112 19864
spec 20715 51 20716
mp 2004 20717 3632
mp 2008 20718 3632
mp 2412 19858 20719
intro 20720
dne 20721
intro 20722
mp 2009 3632 20723
= 113 0
imp 20725 89
all 20726
imp 20727 89
imp 848 223
imp 610 20729
spec 17949 17 17950
spec 20730 0 20731
mp 274 20732 3632
imp 1766 848
spec 110 17 3632
spec 20734 0 20735
mp 268 20736 3632
mp 20728 20733 20737
mp 2134 19885 20738
intro 20739
dne 20740
intro 20741
mp 270 3632 20742
spec 2034 1 3632
mp 552 3632 3632
mp 1973 20745 3632
intro 20746
mp 1976 20475 20747
intro 20748
mp 1979 20744 20749
intro 20750
intro 20751
intro 20752
mp 2038 20743 20753
intro 20754
mp 2041 20724 20755
intro 20756
intro 20757
intro 20758
intro 20759
intro 20760
intro 20761
gen 20762
gen 20763
gen 20764
gen 20765
mp 2053 20713 20766
intro 20767
mp 186 3632 18187
intro 20769
dne 20770
intro 20771
gen 20772
gen 20773
mp 2000 20768 20774
intro 20775
mp 1987 3632 3632
intro 20777
intro 20778
mp 1989 3632 20779
intro 20780
dne 20781
mp 1984 3632 3632
intro 20783
intro 20784
mp 1986 20782 20785
intro 20786
dne 20787
mp 1949 20788 3632
mp 301 20789 3632
intro 20790
intro 20791
intro 20792
gen 20793
gen 20794
gen 20795
mp 1996 20776 20796
intro 20797
imp 1106 509
imp 20799 89
imp 20800 89
imp 466 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
= 7 9880
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 223 20814
imp 20815 89
imp 20816 89
imp 20809 20817
imp 20818 89
spec 1932 51 3632
spec 520 5 3632
mp 20809 3632 20821
mp 223 3632 3632
= 1 9880
refl 452
law 20825
subst 20824 452 5 14119 20826
subst 186 5 452 20827 3632
mp 20813 20823 20828
intro 20829
mp 20816 20822 20830
intro 20831
mp 20819 20820 20832
intro 20833
intro 20834
intro 20835
mp 1936 19857 20836
intro 20837
mp 1939 19856 20838
intro 20839
intro 20840
gen 20841
gen 20842
mp 1945 20798 20843
intro 20844
imp 1864 1103
all 20846
all 20847
imp 20848 1883
imp 20849 89
imp 20850 89
imp 466 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
s 11013
+ 20860 1
= 20861 1869
imp 20862 89
all 20863
imp 20864 89
+ 1874 11013
= 17 20866
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 20865 20871
imp 20872 89
imp 20873 89
imp 20848 20874
imp 20875 89
imp 20876 89
imp 466 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 1130 20885
spec 1042 1 3632
spec 1041 0 20887
spec 20886 51 20888
spec 520 1 3632
mp 520 20889 20890
subst 20859 55 1 10496 20891
gen 20892
mp 1895 20845 20893
intro 20894
+ 2856 1390
= 169 20896
imp 20897 89
all 20898
imp 20899 89
imp 20900 1410
all 20901
all 20902
+ 2789 1416
s 20904
* 20905 5
s 20906
= 380 20907
imp 20908 89
all 20909
imp 20910 89
* 1 20907
+ 20912 112
= 17 20913
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 20911 20918
imp 20919 89
imp 20920 89
imp 20903 20921
imp 20922 89
imp 20923 89
imp 466 20924
imp 20925 89
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
all 20933
+ 1416 750
spec 5656 20935 5657
= 254 1639
imp 20937 89
imp 253 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 301 20943
imp 20944 89
imp 297 20945
imp 20946 89
imp 20947 89
all 20948
imp 5672 89
spec 309 1648 3632
spec 20950 1 20951
+ 3403 1639
= 169 20953
imp 20954 89
all 20955
imp 20956 89
imp 20957 1410
all 20958
all 20959
+ 2852 1648
s 20961
* 20962 5
s 20963
= 380 20964
imp 20965 89
all 20966
imp 20967 89
* 1 20964
+ 20969 112
= 17 20970
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
imp 20968 20975
imp 20976 89
imp 20977 89
imp 20960 20978
imp 20979 89
imp 20980 89
imp 466 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
all 20990
spec 5656 1649 5657
= 254 2861
imp 20993 89
imp 253 20994
imp 20995 89
imp 20996 89
all 20997
imp 20998 89
imp 301 20999
imp 21000 89
imp 297 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
spec 309 1639 3632
spec 21006 1 21007
= 750 5
imp 1689 21009
= 15880 450
imp 21011 89
all 21012
imp 21013 89
+ 1700 757
= 21015 17
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 21014 21020
imp 21021 89
imp 1695 21022
imp 21023 89
imp 21010 21024
imp 21025 89
= 757 17
imp 1689 21027
= 5785 112
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
imp 5784 21033
imp 21034 89
imp 1695 21035
imp 21036 89
imp 21028 21037
imp 21038 89
= 757 1
imp 9704 21040
imp 21039 21041
spec 9709 750 9739
spec 21042 1 21043
imp 1689 21040
= 5785 5
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
imp 5784 21050
imp 21051 89
imp 1695 21052
imp 21053 89
imp 21045 21054
imp 21055 89
= 280 2861
imp 21057 89
imp 278 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 274 21063
imp 21064 89
imp 270 21065
imp 21066 89
+ 3896 2852
= 169 21068
imp 21069 89
all 21070
imp 21071 89
imp 21072 1410
all 21073
all 21074
s 20953
* 21076 5
s 21077
= 1589 21078
imp 21079 89
all 21080
imp 21081 89
* 1 21078
+ 21083 359
= 17 21084
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
imp 21082 21089
imp 21090 89
imp 21091 89
imp 21075 21092
imp 21093 89
imp 21094 89
imp 466 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
= 9124 2789
imp 21104 89
imp 6136 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 6132 21110
imp 21111 89
imp 9122 21112
imp 21113 89
= 6100 16195
imp 21115 89
all 21116
imp 21117 89
+ 16200 1469
= 17 21119
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
imp 21118 21124
imp 21125 89
imp 21126 89
imp 16193 21127
imp 21128 89
imp 21129 89
imp 466 21130
imp 21131 89
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
imp 4313 3979
* 2856 2789
+ 21140 1
= 21141 2861
imp 21142 89
imp 7913 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 7909 21148
imp 21149 89
imp 21139 21150
imp 21151 89
= 7880 6245
imp 21153 89
all 21154
imp 21155 89
+ 6250 2861
= 17 21157
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
imp 21156 21162
imp 21163 89
imp 21164 89
imp 6243 21165
imp 21166 89
imp 21167 89
imp 466 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
= 8026 6372
imp 21177 89
all 21178
imp 21179 89
+ 6377 3403
= 17 21181
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
imp 21180 21186
imp 21187 89
imp 21188 89
imp 6370 21189
imp 21190 89
imp 21191 89
imp 466 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
imp 4428 4152
* 2852 1639
+ 21202 1
= 21203 3403
imp 21204 89
imp 8059 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 8055 21210
imp 21211 89
imp 21201 21212
imp 21213 89
= 5829 5753
imp 21215 89
all 21216
imp 21217 89
+ 5758 1390
= 17 21219
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 21218 21224
imp 21225 89
imp 21226 89
imp 5750 21227
imp 21228 89
imp 21229 89
imp 466 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
= 5808 1639
imp 21239 89
imp 5806 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 5802 21245
imp 21246 89
imp 5798 21247
imp 21248 89
+ 4069 2861
= 169 21250
imp 21251 89
all 21252
imp 21253 89
imp 21254 1410
all 21255
all 21256
+ 3724 2856
s 21258
* 21259 5
s 21260
= 1477 21261
imp 21262 89
all 21263
imp 21264 89
* 1 21261
+ 21266 750
= 17 21267
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
imp 21265 21272
imp 21273 89
imp 21274 89
imp 21257 21275
imp 21276 89
imp 21277 89
imp 466 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
all 21284
imp 21285 89
= 396 3403
imp 21287 89
imp 394 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 610 21293
imp 21294 89
imp 5705 21295
imp 21296 89
imp 21297 6007
imp 21286 21298
imp 21249 21299
imp 21238 21300
imp 21214 21301
imp 21200 21302
= 8161 6486
imp 21304 89
all 21305
imp 21306 89
+ 6491 3724
= 17 21308
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
imp 21307 21313
imp 21314 89
imp 21315 89
imp 6484 21316
imp 21317 89
imp 21318 89
imp 466 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
all 21325
imp 21326 89
imp 4518 4313
* 2861 2856
+ 21329 1
= 21330 3724
imp 21331 89
imp 8194 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 8190 21337
imp 21338 89
imp 21328 21339
imp 21340 89
= 5866 5946
imp 21342 89
all 21343
imp 21344 89
+ 5951 1648
= 17 21346
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 21345 21351
imp 21352 89
imp 21353 89
imp 5943 21354
imp 21355 89
imp 21356 89
imp 466 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
= 5906 2856
imp 21366 89
imp 5904 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 5900 21372
imp 21373 89
imp 5896 21374
imp 21375 89
+ 4230 3403
= 169 21377
imp 21378 89
all 21379
imp 21380 89
imp 21381 1410
all 21382
all 21383
s 21068
* 21385 5
s 21386
= 358 21387
imp 21388 89
all 21389
imp 21390 89
* 1 21387
+ 21392 127
= 17 21393
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 21391 21398
imp 21399 89
imp 21400 89
imp 21384 21401
imp 21402 89
imp 21403 89
imp 466 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
= 254 3724
imp 21413 89
imp 253 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 301 21419
imp 21420 89
imp 297 21421
imp 21422 89
imp 21423 6150
imp 21412 21424
imp 21376 21425
imp 21365 21426
imp 21341 21427
imp 21327 21428
all 21429
= 8287 6589
imp 21431 89
all 21432
imp 21433 89
+ 6594 3896
= 17 21435
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
imp 21434 21440
imp 21441 89
imp 21442 89
imp 6587 21443
imp 21444 89
imp 21445 89
imp 466 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 4605 4428
* 3403 2852
+ 21456 1
= 21457 3896
imp 21458 89
imp 8320 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 8316 21464
imp 21465 89
imp 21455 21466
imp 21467 89
= 6023 6102
imp 21469 89
all 21470
imp 21471 89
+ 6107 2789
= 17 21473
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
imp 21472 21478
imp 21479 89
imp 21480 89
imp 6099 21481
imp 21482 89
imp 21483 89
imp 466 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 3638 268
* 1390 112
+ 21494 1
= 21495 2852
imp 21496 89
imp 6060 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 6056 21502
imp 21503 89
imp 21493 21504
imp 21505 89
+ 4357 3724
= 169 21507
imp 21508 89
all 21509
imp 21510 89
imp 21511 1410
all 21512
all 21513
s 21250
* 21515 5
s 21516
= 358 21517
imp 21518 89
all 21519
imp 21520 89
* 1 21517
+ 21522 127
= 17 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21521 21528
imp 21529 89
imp 21530 89
imp 21514 21531
imp 21532 89
imp 21533 89
imp 466 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
= 254 3896
imp 21543 89
imp 253 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 301 21549
imp 21550 89
imp 297 21551
imp 21552 89
imp 21553 402
imp 21542 21554
imp 21506 21555
imp 21492 21556
imp 21468 21557
imp 21454 21558
all 21559
all 21560
+ 6291 1
= 21562 6702
imp 21563 89
all 21564
imp 21565 89
+ 6707 4069
= 17 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 21566 21572
imp 21573 89
imp 21574 89
imp 6700 21575
imp 21576 89
imp 21577 89
imp 466 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
imp 4679 4518
= 219 3724
imp 21588 89
all 21589
imp 21590 89
= 7 3896
imp 21592 89
all 21593
imp 21594 89
* 3724 2861
+ 21596 1
= 21597 4069
imp 21598 89
imp 21595 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 21591 21604
imp 21605 89
imp 21587 21606
imp 21607 89
= 1477 6245
imp 21609 89
all 21610
imp 21611 89
+ 6250 750
= 17 21613
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 21612 21618
imp 21619 89
imp 21620 89
imp 6243 21621
imp 21622 89
imp 21623 89
imp 466 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
= 1507 2861
imp 21633 89
imp 394 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 610 21639
imp 21640 89
imp 1506 21641
imp 21642 89
+ 4460 3896
= 169 21644
imp 21645 89
all 21646
imp 21647 89
imp 21648 1410
all 21649
all 21650
s 21377
* 21652 5
s 21653
= 358 21654
imp 21655 89
all 21656
imp 21657 89
* 1 21654
+ 21659 127
= 17 21660
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
imp 21658 21665
imp 21666 89
imp 21667 89
imp 21651 21668
imp 21669 89
imp 21670 89
imp 466 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
imp 9040 402
imp 21679 21680
imp 21643 21681
imp 21632 21682
imp 21608 21683
imp 21586 21684
all 21685
all 21686
all 21687
+ 6417 1
= 21689 6783
imp 21690 89
all 21691
imp 21692 89
+ 6788 4230
= 17 21694
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
imp 21693 21699
imp 21700 89
imp 21701 89
imp 6781 21702
imp 21703 89
imp 21704 89
imp 466 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 4741 1446
= 219 3896
imp 21715 89
all 21716
imp 21717 89
= 7 4069
imp 21719 89
all 21720
imp 21721 89
* 3896 359
+ 21723 1
= 21724 4230
imp 21725 89
imp 21722 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21718 21731
imp 21732 89
imp 21714 21733
imp 21734 89
= 1477 6372
imp 21736 89
all 21737
imp 21738 89
+ 6377 750
= 17 21740
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
imp 21739 21745
imp 21746 89
imp 21747 89
imp 6370 21748
imp 21749 89
imp 21750 89
imp 466 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
+ 4551 4069
= 169 21760
imp 21761 89
all 21762
imp 21763 89
imp 21764 1410
all 21765
all 21766
s 21507
* 21768 5
s 21769
= 358 21770
imp 21771 89
all 21772
imp 21773 89
* 1 21770
+ 21775 127
= 17 21776
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21774 21781
imp 21782 89
imp 21783 89
imp 21767 21784
imp 21785 89
imp 21786 89
imp 466 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 8907 402
imp 21795 21796
imp 1518 21797
imp 21759 21798
imp 21735 21799
imp 21713 21800
all 21801
all 21802
all 21803
all 21804
= 169 4631
imp 21806 89
all 21807
imp 21808 89
imp 21809 1410
all 21810
all 21811
* 6646 5
s 21813
= 1415 21814
imp 21815 89
all 21816
imp 21817 89
* 1 21814
+ 21819 902
= 17 21820
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 21818 21825
imp 21826 89
imp 21827 89
imp 21812 21828
imp 21829 89
imp 21830 89
imp 466 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
= 1457 4357
imp 21840 89
imp 1455 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
imp 1451 21846
imp 21847 89
imp 1447 21848
imp 21849 89
= 1477 6486
imp 21851 89
all 21852
imp 21853 89
+ 6491 750
= 17 21855
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
imp 21854 21860
imp 21861 89
imp 21862 89
imp 6484 21863
imp 21864 89
imp 21865 89
imp 466 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
+ 4631 4230
= 169 21875
imp 21876 89
all 21877
imp 21878 89
imp 21879 1410
all 21880
all 21881
s 21644
* 21883 5
s 21884
= 358 21885
imp 21886 89
all 21887
imp 21888 89
* 1 21885
+ 21890 127
= 17 21891
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21889 21896
imp 21897 89
imp 21898 89
imp 21882 21899
imp 21900 89
imp 21901 89
imp 466 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 8933 402
imp 21910 21911
imp 1518 21912
imp 21874 21913
imp 21850 21914
imp 21839 21915
all 21916
all 21917
all 21918
all 21919
all 21920
= 169 4700
imp 21922 89
all 21923
imp 21924 89
imp 21925 1410
all 21926
all 21927
* 6739 5
s 21929
= 1415 21930
imp 21931 89
all 21932
imp 21933 89
* 1 21930
+ 21935 902
= 17 21936
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
imp 21934 21941
imp 21942 89
imp 21943 89
imp 21928 21944
imp 21945 89
imp 21946 89
imp 466 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
= 1457 4460
imp 21956 89
imp 1455 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 1451 21962
imp 21963 89
imp 1447 21964
imp 21965 89
+ 4700 1469
= 169 21967
imp 21968 89
all 21969
imp 21970 89
imp 21971 1410
all 21972
all 21973
+ 4551 935
s 21975
* 21976 5
s 21977
= 358 21978
imp 21979 89
all 21980
imp 21981 89
* 1 21978
+ 21983 127
= 17 21984
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
imp 21982 21989
imp 21990 89
imp 21991 89
imp 21974 21992
imp 21993 89
imp 21994 89
imp 466 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
all 22001
imp 22002 89
= 254 4460
imp 22004 89
imp 253 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 301 22010
imp 22011 89
imp 297 22012
imp 22013 89
imp 22014 402
imp 22003 22015
imp 1518 22016
imp 1505 22017
imp 21966 22018
imp 21955 22019
all 22020
all 22021
all 22022
all 22023
all 22024
all 22025
= 1457 4551
imp 22027 89
imp 1455 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
imp 1451 22033
imp 22034 89
imp 1447 22035
imp 22036 89
= 254 4551
imp 22038 89
imp 253 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 301 22044
imp 22045 89
imp 297 22046
imp 22047 89
imp 22048 402
imp 1555 22049
imp 1518 22050
imp 1505 22051
imp 22037 22052
imp 1444 22053
all 22054
all 22055
all 22056
all 22057
all 22058
all 22059
all 22060
spec 1580 2852 3632
spec 22061 2856 22062
spec 22026 1390 22063
spec 21921 1639 22064
spec 21805 1648 22065
spec 21688 902 22066
spec 21561 757 22067
spec 21430 17 22068
spec 21303 5 22069
mp 21176 22070 3632
mp 21152 22071 3632
mp 21138 22072 3632
mp 21114 22073 3632
mp 21103 22074 3632
mp 21067 22075 3632
subst 21056 757 5 22076 3632
mp 21026 21044 22077
mp 1765 22078 3632
refl 750
law 22080
subst 2560 750 1 22079 22081
= 1457 3403
imp 22083 89
imp 1455 22084
imp 22085 89
imp 22086 89
all 22087
imp 22088 89
imp 1451 22089
imp 22090 89
imp 1447 22091
imp 22092 89
= 1415 21078
imp 22094 89
all 22095
imp 22096 89
+ 21083 902
= 17 22098
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
imp 22097 22103
imp 22104 89
imp 22105 89
imp 21075 22106
imp 22107 89
imp 22108 89
imp 466 22109
imp 22110 89
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
= 2738 21261
imp 22118 89
all 22119
imp 22120 89
+ 21266 935
= 17 22122
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
imp 22121 22127
imp 22128 89
imp 22129 89
imp 21257 22130
imp 22131 89
imp 22132 89
imp 466 22133
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
= 127 359
imp 1689 22142
= 7808 750
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
imp 7807 22148
imp 22149 89
imp 1695 22150
imp 22151 89
imp 22143 22152
imp 22153 89
= 1507 3403
imp 22155 89
imp 394 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 610 22161
imp 22162 89
imp 1506 22163
imp 22164 89
imp 22165 9705
imp 21286 22166
imp 22154 22167
imp 4212 22168
imp 22141 22169
= 5944 21387
imp 22171 89
all 22172
imp 22173 89
+ 21392 1416
= 17 22175
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 22174 22180
imp 22181 89
imp 22182 89
imp 21384 22183
imp 22184 89
imp 22185 89
imp 466 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
= 9089 3896
imp 22195 89
imp 5981 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 5977 22201
imp 22202 89
imp 9087 22203
imp 22204 89
= 359 750
imp 1689 22206
= 1477 450
imp 22208 89
all 22209
imp 22210 89
+ 1700 750
= 22212 757
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
imp 22211 22217
imp 22218 89
imp 1695 22219
imp 22220 89
imp 22207 22221
imp 22222 89
= 15880 21387
imp 22224 89
all 22225
imp 22226 89
+ 21392 757
= 17 22228
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
imp 22227 22233
imp 22234 89
imp 22235 89
imp 21384 22236
imp 22237 89
imp 22238 89
imp 466 22239
imp 22240 89
imp 22241 89
all 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
= 16577 3724
imp 22248 89
imp 15909 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 2230 22254
imp 22255 89
imp 16575 22256
imp 22257 89
imp 1765 9792
imp 22258 22259
imp 22247 22260
imp 22223 22261
imp 22205 22262
imp 22194 22263
all 22264
= 6100 21517
imp 22266 89
all 22267
imp 22268 89
+ 21522 1469
= 17 22270
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
imp 22269 22275
imp 22276 89
imp 22277 89
imp 21514 22278
imp 22279 89
imp 22280 89
imp 466 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
= 9124 4069
imp 22290 89
imp 6136 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 6132 22296
imp 22297 89
imp 9122 22298
imp 22299 89
= 750 757
imp 1689 22301
= 21015 902
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
imp 21014 22307
imp 22308 89
imp 1695 22309
imp 22310 89
imp 22302 22311
imp 22312 89
= 1589 21517
imp 22314 89
all 22315
imp 22316 89
+ 21522 359
= 17 22318
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 22317 22323
imp 22324 89
imp 22325 89
imp 21514 22326
imp 22327 89
imp 22328 89
imp 466 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
= 280 3896
imp 22338 89
imp 278 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 274 22344
imp 22345 89
imp 270 22346
imp 22347 89
imp 1765 9870
imp 22348 22349
imp 22337 22350
imp 22313 22351
imp 22300 22352
imp 22289 22353
all 22354
all 22355
= 5829 21654
imp 22357 89
all 22358
imp 22359 89
+ 21659 1390
= 17 22361
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 22360 22366
imp 22367 89
imp 22368 89
imp 21651 22369
imp 22370 89
imp 22371 89
imp 466 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
= 5808 4230
imp 22381 89
imp 5806 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 5802 22387
imp 22388 89
imp 5798 22389
imp 22390 89
= 112 902
imp 1689 22392
= 1701 935
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
imp 1699 22398
imp 22399 89
imp 1695 22400
imp 22401 89
imp 22393 22402
imp 22403 89
= 1589 21654
imp 22405 89
all 22406
imp 22407 89
+ 21659 359
= 17 22409
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
imp 22408 22414
imp 22415 89
imp 22416 89
imp 21651 22417
imp 22418 89
imp 22419 89
imp 466 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
imp 6281 1767
imp 22428 22429
imp 22404 22430
imp 22391 22431
imp 22380 22432
all 22433
all 22434
all 22435
= 5866 21770
imp 22437 89
all 22438
imp 22439 89
+ 21775 1648
= 17 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 22440 22446
imp 22447 89
imp 22448 89
imp 21767 22449
imp 22450 89
imp 22451 89
imp 466 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
imp 2961 1446
* 1469 359
+ 22462 1
= 22463 4357
imp 22464 89
imp 5904 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
imp 5900 22470
imp 22471 89
imp 22461 22472
imp 22473 89
= 1589 21770
imp 22475 89
all 22476
imp 22477 89
+ 21775 359
= 17 22479
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
imp 22478 22484
imp 22485 89
imp 22486 89
imp 21767 22487
imp 22488 89
imp 22489 89
imp 466 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 22498 6409
imp 1712 22499
imp 22474 22500
imp 22460 22501
all 22502
all 22503
all 22504
all 22505
= 1415 21885
imp 22507 89
all 22508
imp 22509 89
+ 21890 902
= 17 22511
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 22510 22516
imp 22517 89
imp 22518 89
imp 21882 22519
imp 22520 89
imp 22521 89
imp 466 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
= 1589 21885
imp 22531 89
all 22532
imp 22533 89
+ 21890 359
= 17 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
imp 22534 22540
imp 22541 89
imp 22542 89
imp 21882 22543
imp 22544 89
imp 22545 89
imp 466 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
imp 22554 6523
imp 1712 22555
imp 21966 22556
imp 22530 22557
all 22558
all 22559
all 22560
all 22561
all 22562
= 1415 21978
imp 22564 89
all 22565
imp 22566 89
+ 21983 902
= 17 22568
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 22567 22573
imp 22574 89
imp 22575 89
imp 21974 22576
imp 22577 89
imp 22578 89
imp 466 22579
imp 22580 89
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
= 1589 21978
imp 22588 89
all 22589
imp 22590 89
+ 21983 359
= 17 22592
imp 22593 89
all 22594
imp 22595 89
imp 22596 89
imp 22591 22597
imp 22598 89
imp 22599 89
imp 21974 22600
imp 22601 89
imp 22602 89
imp 466 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 22611 6626
imp 1712 22612
imp 22037 22613
imp 22587 22614
all 22615
all 22616
all 22617
all 22618
all 22619
all 22620
spec 22621 1390 3632
spec 22563 359 22622
spec 22506 127 22623
spec 22436 112 22624
spec 22356 17 22625
spec 22265 5 22626
spec 22170 1 22627
mp 22117 22628 3632
mp 22093 22629 3632
mp 1712 22630 3632
mp 21103 22631 3632
mp 21067 22632 3632
mp 1765 22633 3632
subst 3629 1 750 22082 22634
= 935 127
imp 1689 22636
= 6081 359
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 6080 22642
imp 22643 89
imp 1695 22644
imp 22645 89
imp 22637 22646
imp 22647 89
= 1416 359
imp 1689 22649
= 6225 750
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
imp 6224 22655
imp 22656 89
imp 1695 22657
imp 22658 89
imp 22650 22659
imp 22660 89
imp 9175 6282
imp 22661 22662
imp 9258 104
imp 7831 22664
all 22665
= 1051 902
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
imp 952 22671
imp 22672 89
imp 274 22673
imp 22674 89
imp 2538 22675
imp 22676 89
imp 14694 104
imp 22677 22678
all 22679
all 22680
spec 1067 127 3632
spec 22681 450 22682
spec 22666 935 22683
spec 22663 112 22684
imp 1689 6282
= 6225 5
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
imp 6224 22691
imp 22692 89
imp 1695 22693
imp 22694 89
imp 22686 22695
imp 22696 89
= 6062 1639
imp 22698 89
imp 6060 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
imp 6056 22704
imp 22705 89
imp 6052 22706
imp 22707 89
= 6023 16195
imp 22709 89
all 22710
imp 22711 89
+ 16200 2789
= 17 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22712 22718
imp 22719 89
imp 22720 89
imp 16193 22721
imp 22722 89
imp 22723 89
imp 466 22724
imp 22725 89
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
= 7943 3403
imp 22733 89
imp 7913 22734
imp 22735 89
imp 22736 89
all 22737
imp 22738 89
imp 7909 22739
imp 22740 89
imp 7941 22741
imp 22742 89
imp 4428 4313
* 2852 2856
+ 22745 1
= 22746 3724
imp 22747 89
imp 8059 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 8055 22753
imp 22754 89
imp 22744 22755
imp 22756 89
= 6167 5753
imp 22758 89
all 22759
imp 22760 89
+ 5758 1639
= 17 22762
imp 22763 89
all 22764
imp 22765 89
imp 22766 89
imp 22761 22767
imp 22768 89
imp 22769 89
imp 5750 22770
imp 22771 89
imp 22772 89
imp 466 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
= 6206 2856
imp 22782 89
imp 6204 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 6200 22788
imp 22789 89
imp 6196 22790
imp 22791 89
= 9780 3724
imp 22793 89
imp 2772 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 2768 22799
imp 22800 89
imp 9779 22801
imp 22802 89
imp 22803 5743
imp 22141 22804
imp 22792 22805
imp 22781 22806
imp 22757 22807
imp 21200 22808
imp 4518 4428
* 2861 2852
+ 22811 1
= 22812 3896
imp 22813 89
imp 8194 22814
imp 22815 89
imp 22816 89
all 22817
imp 22818 89
imp 8190 22819
imp 22820 89
imp 22810 22821
imp 22822 89
= 6299 5946
imp 22824 89
all 22825
imp 22826 89
+ 5951 2856
= 17 22828
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 22827 22833
imp 22834 89
imp 22835 89
imp 5943 22836
imp 22837 89
imp 22838 89
imp 466 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
= 6338 2852
imp 22848 89
imp 6336 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 6332 22854
imp 22855 89
imp 6328 22856
imp 22857 89
= 1390 1
imp 21553 22859
imp 21412 22860
imp 22858 22861
imp 22847 22862
imp 22823 22863
imp 21327 22864
all 22865
imp 4605 4518
* 3403 2861
+ 22868 1
= 22869 4069
imp 22870 89
imp 8320 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 8316 22876
imp 22877 89
imp 22867 22878
imp 22879 89
= 6425 6102
imp 22881 89
all 22882
imp 22883 89
+ 6107 2852
= 17 22885
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
imp 22884 22890
imp 22891 89
imp 22892 89
imp 6099 22893
imp 22894 89
imp 22895 89
imp 466 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
imp 4152 268
* 1639 112
+ 22906 1
= 22907 2861
imp 22908 89
imp 6462 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
imp 6458 22914
imp 22915 89
imp 22905 22916
imp 22917 89
imp 21542 21680
imp 22918 22919
imp 22904 22920
imp 22880 22921
imp 21454 22922
all 22923
all 22924
imp 4679 4605
* 3724 3403
+ 22927 1
= 22928 4230
imp 22929 89
imp 21595 22930
imp 22931 89
imp 22932 89
all 22933
imp 22934 89
imp 21591 22935
imp 22936 89
imp 22926 22937
imp 22938 89
imp 21679 21796
imp 22165 22940
imp 21632 22941
imp 22939 22942
imp 21586 22943
all 22944
all 22945
all 22946
= 21724 4357
imp 22948 89
imp 21722 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 21718 22954
imp 22955 89
imp 21714 22956
imp 22957 89
imp 21795 21911
imp 1518 22959
imp 21759 22960
imp 22958 22961
imp 21713 22962
all 22963
all 22964
all 22965
all 22966
imp 21910 22015
imp 1518 22968
imp 21874 22969
imp 21966 22970
imp 21839 22971
all 22972
all 22973
all 22974
all 22975
all 22976
imp 22003 22049
imp 1518 22978
imp 1505 22979
imp 22037 22980
imp 21955 22981
all 22982
all 22983
all 22984
all 22985
all 22986
all 22987
= 1457 4631
imp 22989 89
imp 1455 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
imp 1451 22995
imp 22996 89
imp 1447 22997
imp 22998 89
= 254 4631
imp 23000 89
imp 253 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 301 23006
imp 23007 89
imp 297 23008
imp 23009 89
imp 23010 402
imp 1555 23011
imp 1518 23012
imp 1505 23013
imp 22999 23014
imp 1444 23015
all 23016
all 23017
all 23018
all 23019
all 23020
all 23021
all 23022
spec 1580 2861 3632
spec 23023 2856 23024
spec 22988 1390 23025
spec 22977 1639 23026
spec 22967 2789 23027
spec 22947 1469 23028
spec 22925 1416 23029
spec 22866 359 23030
spec 22809 127 23031
mp 21176 23032 3632
mp 22743 23033 3632
mp 22732 23034 3632
mp 22708 23035 3632
mp 22117 23036 3632
mp 22093 23037 3632
subst 22697 1416 127 23038 3632
mp 22648 22685 23039
mp 1712 23040 3632
subst 6282 112 750 22635 23041
mp 5741 3632 23042
intro 23043
gen 23044
mp 15783 15785 23045
intro 23046
dne 23047
mp 5740 3632 23048
intro 23049
gen 23050
mp 5685 21008 23051
intro 23052
dne 23053
mp 5720 3632 23054
intro 23055
gen 23056
mp 20991 20992 23057
intro 23058
dne 23059
mp 5704 3632 23060
intro 23061
gen 23062
mp 15783 15785 23063
intro 23064
dne 23065
mp 5689 3632 23066
intro 23067
gen 23068
mp 20949 20952 23069
intro 23070
dne 23071
mp 5659 3632 23072
intro 23073
gen 23074
mp 20934 20936 23075
intro 23076
dne 23077
intro 23078
intro 23079
intro 23080
intro 23081
intro 23082
intro 23083
gen 23084
gen 23085
gen 23086
gen 23087
gen 23088
gen 23089
gen 23090
intro 23091
intro 23092
intro 23093
intro 23094
gen 23095
gen 23096
gen 23097
gen 23098
gen 23099
gen 23100
mp 1860 20895 23101
intro 23102
= 11010 935
imp 23104 89
imp 253 23105
imp 23106 89
imp 23107 89
all 23108
imp 23109 89
imp 301 23110
imp 23111 89
imp 20508 23112
imp 23113 89
imp 268 1328
= 11058 1416
imp 23116 89
imp 278 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
imp 274 23122
imp 23123 89
imp 23115 23124
imp 23125 89
= 1070 1416
imp 23127 89
imp 278 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 274 23133
imp 23134 89
imp 1069 23135
imp 23136 89
imp 23137 1766
imp 23126 23138
= 147 1469
imp 23140 89
imp 394 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
imp 610 23146
imp 23147 89
imp 1329 23148
imp 23149 89
= 396 1469
imp 23151 89
imp 394 23152
imp 23153 89
imp 23154 89
all 23155
imp 23156 89
imp 610 23157
imp 23158 89
imp 5705 23159
imp 23160 89
imp 23161 104
imp 23150 23162
all 23163
= 1070 1390
imp 23165 89
imp 278 23166
imp 23167 89
imp 23168 89
all 23169
imp 23170 89
imp 274 23171
imp 23172 89
imp 1069 23173
imp 23174 89
imp 23175 104
imp 1747 23176
all 23177
all 23178
spec 1086 902 3632
spec 23179 5 23180
spec 23164 17 23181
spec 23139 1 23182
imp 191 1328
= 20185 1416
imp 23185 89
imp 336 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 223 23191
imp 23192 89
imp 23184 23193
imp 23194 89
s 9102
+ 23196 1
= 23197 1530
imp 23198 89
all 23199
imp 23200 89
+ 1535 9102
= 17 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23201 23207
imp 23208 89
imp 23209 89
imp 1526 23210
imp 23211 89
imp 23212 89
imp 466 23213
imp 23214 89
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
+ 1648 1390
= 169 23222
imp 23223 89
all 23224
imp 23225 89
imp 23226 1410
all 23227
all 23228
+ 1469 1416
s 23230
* 23231 5
s 23232
= 1589 23233
imp 23234 89
all 23235
imp 23236 89
* 1 23233
+ 23238 359
= 17 23239
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
imp 23237 23244
imp 23245 89
imp 23246 89
imp 23229 23247
imp 23248 89
imp 23249 89
imp 466 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
= 380 23233
imp 23259 89
all 23260
imp 23261 89
+ 23238 112
= 17 23263
imp 23264 89
all 23265
imp 23266 89
imp 23267 89
imp 23262 23268
imp 23269 89
imp 23270 89
imp 23229 23271
imp 23272 89
imp 23273 89
imp 466 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
imp 23282 402
imp 23258 23283
+ 2789 1648
= 169 23285
imp 23286 89
all 23287
imp 23288 89
imp 23289 1410
all 23290
all 23291
s 1519
* 23293 5
s 23294
= 358 23295
imp 23296 89
all 23297
imp 23298 89
* 1 23295
+ 23300 127
= 17 23301
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
imp 23299 23306
imp 23307 89
imp 23308 89
imp 23292 23309
imp 23310 89
imp 23311 89
imp 466 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
all 23318
imp 23319 89
= 380 23295
imp 23321 89
all 23322
imp 23323 89
+ 23300 112
= 17 23325
imp 23326 89
all 23327
imp 23328 89
imp 23329 89
imp 23324 23330
imp 23331 89
imp 23332 89
imp 23292 23333
imp 23334 89
imp 23335 89
imp 466 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
imp 23344 104
imp 23320 23345
all 23346
imp 8801 1197
imp 23348 89
imp 23349 89
imp 466 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 104
imp 8812 23359
all 23360
all 23361
+ 757 750
spec 1249 450 3632
spec 23362 23363 23364
spec 23347 5 23365
spec 23284 1289 23366
mp 1555 23367 3632
* 935 112
s 23369
+ 23370 1
= 23371 23233
imp 23372 89
all 23373
imp 23374 89
+ 23238 23369
= 17 23376
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 23375 23381
imp 23382 89
imp 23383 89
imp 23229 23384
imp 23385 89
imp 23386 89
imp 466 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
imp 5651 23395
+ 2789 750
= 169 23397
imp 23398 89
all 23399
imp 23400 89
imp 23401 1410
all 23402
all 23403
* 1416 112
s 23405
+ 23406 1
+ 1390 127
s 23408
* 23409 5
s 23410
= 23407 23411
imp 23412 89
all 23413
imp 23414 89
* 1 23411
+ 23416 23405
= 17 23417
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
imp 23415 23422
imp 23423 89
imp 23424 89
imp 23404 23425
imp 23426 89
imp 23427 89
imp 466 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 2431 23436
all 23437
= 380 3312
imp 23439 89
all 23440
imp 23441 89
+ 3317 112
= 17 23443
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 23442 23448
imp 23449 89
imp 23450 89
imp 3310 23451
imp 23452 89
imp 23453 89
imp 466 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
+ 1639 750
= 169 23463
imp 23464 89
all 23465
imp 23466 89
imp 23467 1410
all 23468
all 23469
+ 1648 127
s 23471
* 23472 5
s 23473
= 1291 23474
imp 23475 89
all 23476
imp 23477 89
* 1 23474
+ 23479 1289
= 17 23480
imp 23481 89
all 23482
imp 23483 89
imp 23484 89
imp 23478 23485
imp 23486 89
imp 23487 89
imp 23470 23488
imp 23489 89
imp 23490 89
imp 466 23491
imp 23492 89
imp 23493 89
all 23494
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
imp 2431 23499
all 23500
all 23501
imp 23462 23502
imp 1285 1410
all 23504
all 23505
imp 23506 1309
imp 23507 89
imp 23508 89
imp 466 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 2431 23517
all 23518
all 23519
imp 2431 23520
all 23521
spec 1326 450 3632
spec 23522 757 23523
spec 23503 359 23524
mp 1444 23525 3632
spec 23438 750 23526
spec 23396 112 23527
mp 1505 23528 3632
mp 23221 23368 23529
subst 331 5 1289 23530 14187
= 2774 1416
imp 23532 89
imp 2772 23533
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 2768 23538
imp 23539 89
imp 2764 23540
imp 23541 89
= 17086 750
imp 23543 89
imp 15909 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 2230 23549
imp 23550 89
imp 17675 23551
imp 23552 89
* 750 127
= 23554 0
imp 23555 191
= 219 2787
imp 23557 89
all 23558
imp 23559 89
= 7 9102
imp 23561 89
all 23562
imp 23563 89
* 2787 5
+ 23565 1
= 23566 1416
imp 23567 89
imp 23564 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23560 23573
imp 23574 89
imp 23556 23575
imp 23576 89
imp 23553 23577
imp 23542 23578
imp 2230 23579
imp 2768 23580
= 9796 1469
imp 23582 89
imp 5981 23583
imp 23584 89
imp 23585 89
all 23586
imp 23587 89
imp 5977 23588
imp 23589 89
imp 9795 23590
imp 23591 89
* 750 5
+ 23593 1
= 23594 17
imp 23595 89
imp 1455 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 1451 23601
imp 23602 89
imp 16622 23603
imp 23604 89
= 2787 0
imp 23606 191
= 219 9102
imp 23608 89
all 23609
imp 23610 89
= 7 9137
imp 23612 89
all 23613
imp 23614 89
* 9102 5
+ 23616 1
= 23617 1469
imp 23618 89
imp 23615 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 23611 23624
imp 23625 89
imp 23607 23626
imp 23627 89
imp 23605 23628
imp 23592 23629
imp 1451 23630
imp 5977 23631
all 23632
= 6138 1390
imp 23634 89
imp 6136 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 6132 23640
imp 23641 89
imp 6128 23642
imp 23643 89
= 3083 0
imp 23645 191
= 219 23369
imp 23647 89
all 23648
imp 23649 89
* 1416 127
= 7 23651
imp 23652 89
all 23653
imp 23654 89
* 23369 5
+ 23656 1
= 23657 1390
imp 23658 89
imp 23655 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 23650 23664
imp 23665 89
imp 23646 23666
imp 23667 89
imp 1351 23668
imp 23644 23669
imp 274 23670
imp 6132 23671
all 23672
all 23673
= 147 1648
imp 23675 89
imp 394 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 610 23681
imp 23682 89
imp 1329 23683
imp 23684 89
= 1364 1648
imp 23686 89
imp 1362 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 1357 23692
imp 23693 89
imp 1353 23694
imp 23695 89
imp 1351 23696
imp 23685 23697
imp 274 23698
imp 610 23699
all 23700
all 23701
all 23702
spec 1383 902 3632
spec 23703 359 23704
spec 23674 112 23705
spec 23633 127 23706
spec 23581 17 23707
imp 23462 223
spec 8982 757 8984
spec 23709 359 23710
mp 1444 23711 3632
mp 1451 23708 23712
imp 5651 223
spec 8982 750 8984
spec 23714 112 23715
mp 1505 23716 3632
mp 610 23713 23717
mp 1468 23718 3632
mp 1518 23719 3632
subst 23195 1289 5 23531 23720
mp 23114 23183 23721
mp 1566 23722 3632
intro 23723
intro 23724
intro 23725
intro 23726
intro 23727
intro 23728
gen 23729
gen 23730
gen 23731
gen 23732
gen 23733
gen 23734
gen 23735
gen 23736
gen 23737
mp 1581 23103 23738
intro 23739
imp 1158 223
all 23741
imp 1386 23742
all 23743
imp 1130 223
all 23745
ind 1386
imp 1920 1131
spec 1133 5 3632
spec 23748 1 23749
mp 1130 23750 3632
subst 1748 1 51 23751 11612
subst 223 51 1 23752 19684
intro 23753
gen 23754
mp 23746 23747 23755
* 1 127
= 5 23757
imp 23758 89
imp 11488 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
imp 3202 23764
imp 1005 1266
all 23766
all 23767
imp 23768 1147
imp 23769 89
imp 23770 89
imp 466 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
= 5 18685
imp 23780 89
imp 17349 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 23779 23786
all 23787
spec 1219 17 3632
spec 23788 5 23789
spec 23765 1 23790
mp 1158 23791 3632
mp 1210 3632 3632
intro 23793
intro 23794
mp 1212 3632 23795
intro 23796
dne 23797
subst 331 5 1209 23798 14187
spec 528 1 3632
spec 527 112 23800
imp 11488 223
spec 23802 1 3632
mp 1208 3632 3632
intro 23804
intro 23805
mp 1212 3632 23806
intro 23807
dne 23808
mp 1208 23803 23809
mp 223 23801 23810
mp 610 23811 3632
subst 223 1209 5 23799 23812
mp 301 3632 23813
intro 23814
gen 23815
mp 1215 23792 23816
intro 23817
dne 23818
intro 23819
gen 23820
intro 23821
gen 23822
mp 23744 23756 23823
intro 23824
gen 23825
mp 1389 23740 23826
intro 23827
mp 1337 3632 3632
intro 23829
intro 23830
mp 1339 3632 23831
intro 23832
dne 23833
mp 610 23834 3632
= 385 0
imp 23836 269
= 219 1358
imp 23838 89
all 23839
imp 23840 89
= 7 1456
imp 23842 89
all 23843
imp 23844 89
* 1358 17
+ 23846 1
= 23847 750
imp 23848 89
imp 23845 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 23841 23854
imp 23855 89
imp 23837 23856
imp 23857 89
= 147 112
imp 23859 89
imp 394 23860
imp 23861 89
imp 23862 89
all 23863
imp 23864 89
imp 610 23865
imp 23866 89
imp 1329 23867
mp 23866 3632 3632
intro 23869
intro 23870
mp 23868 3632 23871
intro 23872
dne 23873
mp 610 23874 3632
= 1358 0
imp 23876 268
= 219 1456
imp 23878 89
all 23879
imp 23880 89
= 7 2773
imp 23882 89
all 23883
imp 23884 89
* 1456 112
+ 23886 1
= 23887 757
imp 23888 89
imp 23885 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23881 23894
imp 23895 89
imp 23877 23896
imp 23897 89
+ 23593 17
s 23899
+ 23900 1
= 23901 1456
imp 23902 89
all 23903
imp 23904 89
+ 19118 5
+ 23846 23906
= 23907 750
imp 23908 89
imp 23905 23909
imp 23910 89
= 1456 0
imp 23912 1328
= 219 2773
imp 23914 89
all 23915
imp 23916 89
= 7 9088
imp 23918 89
all 23919
imp 23920 89
* 2773 127
+ 23922 1
= 23923 902
imp 23924 89
imp 23921 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23917 23930
imp 23931 89
imp 23913 23932
imp 23933 89
imp 23891 23934
* 2773 5
+ 23936 1
= 23937 902
imp 23938 89
imp 23921 23939
imp 23940 89
= 2773 0
imp 23942 269
= 219 9088
imp 23944 89
all 23945
imp 23946 89
= 7 9123
imp 23948 89
all 23949
imp 23950 89
* 9088 17
+ 23952 1
= 23953 935
imp 23954 89
imp 23951 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
imp 23947 23960
imp 23961 89
imp 23943 23962
imp 23963 89
imp 23941 23964
all 23965
imp 1559 14717
all 23967
all 23968
spec 295 750 3632
spec 23969 1358 23970
spec 23966 17 23971
spec 23935 23906 23972
* 750 6
+ 23974 1
= 23975 1456
imp 23976 89
all 23977
imp 23978 89
= 23901 23974
imp 23980 89
all 23981
imp 23982 89
* 757 17
+ 23984 112
s 23985
+ 23986 1
* 757 168
= 23987 23988
imp 23989 89
all 23990
imp 23991 89
+ 23988 1
= 23993 5
imp 23994 89
all 23995
imp 23996 89
= 23987 5
imp 23998 89
all 23999
imp 24000 89
imp 23997 24001
imp 23992 24002
+ 19311 127
s 24004
+ 24005 1
= 24006 17
imp 24007 89
all 24008
imp 24009 89
= 24006 5
imp 24011 89
all 24012
imp 24013 89
imp 108 24014
imp 24010 24015
all 24016
* 359 193
s 23906
spec 125 24019 3632
spec 24017 24018 24020
spec 24003 1358 24021
+ 23593 168
+ 24023 1
= 24024 23974
imp 24025 89
all 24026
imp 24027 89
= 23901 24023
imp 24029 89
all 24030
imp 24031 89
+ 23984 231
= 23987 24033
imp 24034 89
all 24035
imp 24036 89
+ 24033 1
= 24038 5
imp 24039 89
all 24040
imp 24041 89
imp 24042 24001
imp 24037 24043
+ 19118 6
spec 24017 24045 24020
spec 24044 24018 24046
= 24019 24045
= 23900 1
imp 24049 24001
spec 110 24019 3632
spec 24050 24045 24051
+ 18685 5
+ 51 24053
= 1 24023
= 24023 1
+ 18685 8647
+ 1088 219
+ 51 8993
= 24058 24059
+ 18673 8
+ 5 18678
= 24061 24062
all 24063
spec 34 18685 3632
spec 24064 51 24065
spec 24060 5 24066
+ 18685 6
+ 1088 168
= 24069 8993
refl 24068
law 24071
subst 24070 6 8647 18378 24072
+ 1 168
= 24023 24074
* 750 1
* 1 750
= 24076 24077
spec 66 359 3632
spec 24078 1 24079
refl 24045
law 24081
subst 24075 19118 18685 24080 24082
subst 24056 24068 24057 24073 24083
subst 24056 24057 24054 24067 24084
subst 24055 24045 24054 24085 24082
+ 24053 51
+ 1088 17
+ 24088 51
= 24089 1
+ 18685 10832
+ 1088 18363
= 24092 8993
refl 24091
law 24094
subst 24093 10832 8647 18362 24095
+ 24088 1
+ 1088 25
= 24097 24098
+ 18673 5
+ 24100 1
= 24101 24061
all 24102
spec 23 18685 3632
spec 24103 5 24104
spec 24099 51 24105
subst 24090 24091 24057 24096 24106
subst 24090 24057 24054 24067 24107
s 24053
= 1 24089
+ 24053 0
s 24111
+ 24088 0
s 24113
= 24114 193
add0 24053
law 24116
refl 24112
law 24118
subst 24115 24111 24053 24117 24119
addS 24053 0
law 24121
subst 24090 24112 24109 24120 24122
refl 24087
law 24124
subst 24110 24087 24109 24123 24125
= 23900 193
= 23899 42
refl 23906
law 24129
subst 24128 19118 18685 24080 24130
refl 24019
law 24132
subst 24127 23906 24053 24131 24133
subst 24049 24109 24087 24126 24134
subst 24049 24087 24054 24108 24135
subst 24049 24054 24045 24086 24136
mp 24048 24052 24137
mp 24032 24047 24138
+ 23593 750
+ 24140 1
= 24141 23974
imp 24142 89
all 24143
imp 24144 89
= 24024 24140
imp 24146 89
all 24147
imp 24148 89
+ 23984 757
= 24038 24150
imp 24151 89
all 24152
imp 24153 89
+ 24150 1
= 24155 5
imp 24156 89
all 24157
imp 24158 89
imp 24159 24042
imp 24154 24160
+ 19311 357
+ 24162 1
= 24163 17
imp 24164 89
all 24165
imp 24166 89
= 24163 5
imp 24168 89
all 24169
imp 24170 89
imp 108 24171
imp 24167 24172
all 24173
+ 19118 359
spec 125 24045 3632
spec 24174 24175 24176
spec 24161 24018 24177
= 23594 23593
imp 24179 89
all 24180
imp 24181 89
+ 23984 1
= 24183 23984
imp 24184 89
all 24185
imp 24186 89
+ 23984 5
= 24038 24188
imp 24189 89
all 24190
imp 24191 89
imp 14587 24192
imp 24187 24193
+ 19311 1
= 24195 19311
imp 24196 89
all 24197
imp 24198 89
+ 19311 17
+ 24200 1
+ 19311 5
= 24201 24202
imp 24203 89
all 24204
imp 24205 89
imp 108 24206
imp 24199 24207
all 24208
* 935 127
+ 24210 1
= 24211 112
imp 24212 89
all 24213
imp 24214 89
+ 24210 17
+ 24216 1
= 24217 135
imp 24218 89
all 24219
imp 24220 89
imp 108 24221
imp 24215 24222
all 24223
all 24224
spec 144 19118 3632
spec 24225 19118 24226
spec 24209 6 24227
spec 24194 359 24228
spec 92 19118 3632
mp 24182 24229 24230
mp 895 24231 3632
mp 24149 24178 24232
= 24175 24018
= 24140 1
imp 24235 24159
spec 110 24175 3632
spec 24236 24018 24237
+ 18685 359
= 1 23974
= 23974 1
* 359 219
* 750 8647
= 24243 1
+ 359 18685
+ 1 750
= 4829 24246
spec 15 359 3632
spec 24247 18685 24248
+ 17170 19118
+ 8682 23593
= 24251 1
+ 359 19118
+ 750 23593
= 24254 4829
refl 24253
law 24256
subst 24255 19118 18685 24080 24257
+ 1 23593
= 24251 24259
spec 53 359 3632
refl 24250
law 24262
subst 24260 17170 359 24261 24263
subst 24252 24253 24245 24258 24264
* 750 219
+ 8682 24076
= 24266 24267
* 757 8
+ 2629 8701
= 24269 24270
all 24271
spec 74 359 3632
spec 24272 51 24273
spec 24268 1 24274
subst 24244 24250 24245 24265 24275
subst 24244 24245 24239 24249 24276
= 23974 24076
refl 24018
law 24279
subst 24278 193 219 10851 24280
subst 24241 24242 24239 24277 24281
subst 24240 24018 24239 24282 24280
= 24140 24246
refl 24175
law 24285
subst 24284 19118 18685 24080 24286
subst 24235 24239 24018 24283 24287
mp 24234 24238 24288
mp 24145 24233 24289
mp 24028 24139 24290
mp 23983 24022 24291
= 4829 750
imp 24293 89
all 24294
imp 24295 89
= 4897 757
imp 24297 89
all 24298
imp 24299 89
= 23993 2629
imp 24301 89
all 24302
imp 24303 89
imp 186 24304
imp 24300 24305
= 10098 902
imp 24307 89
all 24308
imp 24309 89
= 9796 8705
imp 24311 89
all 24312
imp 24313 89
imp 108 24314
imp 24310 24315
all 24316
= 10103 112
imp 24318 89
all 24319
imp 24320 89
= 6138 148
imp 24322 89
all 24323
imp 24324 89
imp 108 24325
imp 24321 24326
all 24327
all 24328
spec 157 359 3632
spec 24329 359 24330
spec 24317 193 24331
spec 24306 127 24332
spec 92 359 3632
mp 24296 24333 24334
mp 394 24335 3632
mp 23979 24292 24336
mp 23905 3632 24337
+ 23886 23899
= 24339 1
* 359 147
+ 24341 5
+ 1289 5
* 750 24343
+ 24344 17
= 24345 1
+ 24076 17
= 24345 24347
refl 24342
law 24349
subst 24348 147 112 3632 24350
subst 24346 24343 750 3632 24351
* 127 359
* 17 24353
+ 5 24354
+ 18685 24355
= 1 24345
+ 18685 24354
+ 24358 5
* 359 750
* 112 24360
+ 1088 24361
+ 24362 17
= 24363 1
+ 24354 5
+ 18685 24365
+ 24361 17
+ 1088 24367
= 24368 8993
+ 24361 1
+ 1 24361
= 24370 24371
spec 15 24354 3632
spec 24372 5 24373
refl 24366
law 24375
subst 24369 24365 24355 24374 24376
+ 24362 1
+ 1088 24370
= 24378 24379
spec 24103 24354 24104
spec 24380 5 24381
subst 24364 24366 24356 24377 24382
= 24345 42
= 24344 1
* 17 127
+ 1 24386
* 359 24387
+ 5 1009
* 750 24389
= 24390 1
* 359 24386
+ 19118 24392
* 750 1009
+ 23593 24394
= 24395 1
+ 18685 24392
+ 1088 24394
= 24398 8993
= 24394 1
* 17 1358
* 112 1456
= 24402 313
spec 24078 127 24079
refl 24401
law 24405
subst 24403 1358 24353 24404 24406
* 20190 127
* 20219 1
* 112 24076
= 24409 24410
* 395 1
* 127 59
= 24412 24413
all 24414
spec 86 17 3632
spec 24415 359 24416
spec 24411 127 24417
* 16576 127
* 19134 359
= 24420 18685
spec 24078 17 24079
refl 24419
law 24423
subst 24421 16576 20190 24422 24424
= 1 24420
* 19134 1
* 750 313
= 24427 24428
* 2629 1
* 757 59
= 24430 24431
all 24432
spec 86 359 3632
spec 24433 17 24434
spec 24429 127 24435
subst 24426 24419 24392 24436 24424
subst 24400 24419 24408 24425 24437
subst 24400 24408 24401 24418 24438
subst 24400 24401 24354 24407 24439
refl 24397
law 24441
subst 24399 24392 24354 24440 24442
+ 1 24394
= 24395 24444
refl 24393
law 24446
subst 24445 19118 18685 24080 24447
subst 24396 24397 24358 24443 24448
* 750 8
+ 23593 24076
= 24450 24451
spec 24272 1 24273
spec 24452 24386 24453
subst 24391 24393 24358 24449 24454
= 24344 24076
= 24343 1
+ 24386 1
+ 1009 1
+ 1 1009
= 24459 24460
spec 15 24386 3632
spec 24461 1 24462
= 24343 13
= 19118 18685
spec 66 127 3632
spec 24465 17 24466
refl 147
law 24468
subst 24464 146 24386 24467 24469
subst 24457 24458 24387 24463 24470
refl 24341
law 24472
subst 24456 147 24387 24471 24473
subst 24385 24388 24358 24455 24474
subst 24384 24341 24358 24475 24350
subst 24346 24359 24356 24383 24476
subst 24357 24342 24356 24477 24350
+ 24354 24053
+ 24361 24088
= 24480 1
+ 24361 8993
= 24482 24379
* 750 757
* 127 24484
+ 24485 8
+ 24485 1
+ 5 24487
= 24486 24488
all 24489
spec 34 24354 3632
spec 24490 18685 24491
spec 24483 5 24492
subst 24481 24366 24356 24377 24493
+ 24354 23906
+ 24361 23899
= 24496 24370
refl 24495
law 24498
subst 24497 23906 24053 24131 24499
+ 1 23899
= 24339 24501
= 23886 1
* 24353 17
* 24360 112
= 24505 1
* 127 20190
* 359 20219
= 24508 1
* 24386 359
* 1009 1
* 112 19118
= 24511 24512
spec 24415 127 24416
spec 24513 359 24514
* 146 359
* 1289 750
= 24517 24077
refl 24516
law 24519
subst 24518 146 24386 24467 24520
= 1 24517
* 1289 1
* 359 313
= 24523 24524
* 23593 1
* 750 59
= 24526 24527
all 24528
spec 86 127 3632
spec 24529 17 24530
spec 24525 359 24531
subst 24522 24516 24507 24532 24520
subst 24509 24516 24510 24521 24533
subst 24509 24510 24354 24515 24534
* 127 16576
* 359 19134
= 24537 19118
refl 24536
law 24539
subst 24538 16576 20190 24422 24540
* 24360 1
* 359 24076
= 24542 24543
spec 24529 359 24530
spec 24544 17 24545
subst 24506 24536 24507 24541 24546
subst 24506 24507 24354 24535 24547
= 23886 1209
refl 23846
law 24550
subst 24549 1358 24353 24404 24551
subst 24503 24504 24354 24548 24552
refl 23907
law 24554
subst 24502 23846 24354 24553 24555
subst 24340 24495 24479 24500 24556
subst 24340 24479 24356 24494 24557
subst 24340 24356 24342 24478 24558
subst 24340 24342 750 24352 24559
mp 23908 24338 24560
intro 24561
mp 23911 23973 24562
intro 24563
mp 23859 3632 3632
intro 24565
intro 24566
mp 23861 3632 24567
intro 24568
dne 24569
mp 23859 24564 24570
intro 24571
mp 394 3632 3632
intro 24573
intro 24574
mp 23861 3632 24575
intro 24576
dne 24577
mp 394 24572 24578
intro 24579
mp 23862 24580 3632
mp 23898 3632 24581
intro 24582
gen 24583
mp 23864 23875 24584
intro 24585
dne 24586
intro 24587
mp 1330 3632 3632
intro 24589
intro 24590
mp 1332 3632 24591
intro 24592
dne 24593
mp 1330 24588 24594
intro 24595
mp 1332 3632 24575
intro 24597
dne 24598
mp 394 24596 24599
intro 24600
mp 1333 24601 3632
mp 23858 3632 24602
intro 24603
gen 24604
mp 1335 23835 24605
intro 24606
dne 24607
intro 24608
intro 24609
intro 24610
intro 24611
gen 24612
gen 24613
gen 24614
gen 24615
gen 24616
mp 1384 23828 24617
intro 24618
+ 902 1001
= 169 24620
imp 24621 89
all 24622
imp 24623 89
imp 24624 1266
all 24625
all 24626
+ 750 357
s 24628
* 24629 5
s 24630
= 1291 24631
imp 24632 89
all 24633
imp 24634 89
* 1 24631
+ 24636 1289
= 17 24637
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 24635 24642
imp 24643 89
imp 24644 89
imp 24627 24645
imp 24646 89
imp 24647 89
imp 466 24648
imp 24649 89
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
all 24654
imp 24655 89
imp 23779 24656
all 24657
imp 1322 24658
all 24659
+ 757 0
= 169 24661
imp 24662 89
all 24663
imp 24664 89
imp 24665 1178
all 24666
all 24667
s 385
+ 24669 1
s 15556
* 24671 5
s 24672
= 24670 24673
imp 24674 89
all 24675
imp 24676 89
* 1 24673
+ 24678 385
= 17 24679
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
imp 24677 24684
imp 24685 89
imp 24686 89
imp 24668 24687
imp 24688 89
imp 24689 89
imp 466 24690
imp 24691 89
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
all 24696
imp 24697 89
imp 19816 24698
all 24699
ind 1322
+ 902 0
= 169 24702
imp 24703 89
all 24704
imp 24705 89
imp 24706 1266
all 24707
all 24708
+ 750 0
s 24710
* 24711 5
s 24712
= 380 24713
imp 24714 89
all 24715
imp 24716 89
* 1 24713
+ 24718 112
= 17 24719
imp 24720 89
all 24721
imp 24722 89
imp 24723 89
imp 24717 24724
imp 24725 89
imp 24726 89
imp 24709 24727
imp 24728 89
imp 24729 89
imp 466 24730
imp 24731 89
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
= 1 69
= 70 17
imp 17621 1131
spec 1133 112 3632
spec 24741 1 24742
mp 19816 24743 3632
subst 1748 1 51 24744 11612
spec 53 5 3632
subst 24740 51 1 24745 24746
refl 59
law 24748
subst 24739 59 5 24747 24749
imp 749 1266
all 24751
all 24752
= 1589 17643
imp 24754 89
all 24755
imp 24756 89
+ 17648 359
= 17 24758
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
imp 24757 24763
imp 24764 89
imp 24765 89
imp 24753 24766
imp 24767 89
imp 24768 89
imp 466 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
= 1 10466
add0 17
law 24779
refl 18366
law 24781
subst 24778 18366 17 24780 24782
subst 24777 17 18366 24783 3632
subst 24738 5 59 24750 24784
intro 24785
gen 24786
mp 24700 24701 24787
imp 3171 2265
all 24789
all 24790
imp 24791 3191
imp 24792 89
imp 24793 89
imp 466 24794
imp 24795 89
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
= 5 24077
imp 24803 89
imp 18756 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24802 24809
imp 1005 11443
all 24811
all 24812
imp 24813 1147
imp 24814 89
imp 24815 89
imp 466 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
= 5 8656
imp 24825 89
imp 19053 24826
imp 24827 89
imp 24828 89
all 24829
imp 24830 89
imp 24824 24831
all 24832
spec 1219 127 3632
spec 24833 5 24834
spec 24810 1 24835
mp 23779 24836 3632
+ 935 3167
= 169 24838
imp 24839 89
all 24840
imp 24841 89
imp 24842 2265
all 24843
all 24844
s 23554
+ 24846 1
+ 757 360
s 24848
* 24849 5
s 24850
= 24847 24851
imp 24852 89
all 24853
imp 24854 89
* 1 24851
+ 24856 23554
= 17 24857
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
imp 24855 24862
imp 24863 89
imp 24864 89
imp 24845 24865
imp 24866 89
imp 24867 89
imp 466 24868
imp 24869 89
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
+ 1416 1414
= 169 24877
imp 24878 89
all 24879
imp 24880 89
imp 24881 11443
all 24882
all 24883
s 24620
* 24885 5
s 24886
= 380 24887
imp 24888 89
all 24889
imp 24890 89
* 1 24887
+ 24892 112
= 17 24893
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
imp 24891 24898
imp 24899 89
imp 24900 89
imp 24884 24901
imp 24902 89
imp 24903 89
imp 466 24904
imp 24905 89
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
* 313 359
* 395 750
= 24914 1
* 112 18685
* 127 1088
= 24917 9931
subst 331 5 18685 3632 14187
refl 24916
law 24920
subst 24918 18685 5 24919 24921
* 1 1009
= 1 24917
= 24917 1
* 1209 359
* 1969 1
* 5 9931
= 24927 24928
spec 86 1 3632
spec 85 112 24930
spec 24929 359 24931
= 24914 24077
= 9931 23757
spec 66 112 3632
spec 24934 1 24935
refl 24913
law 24937
subst 24933 313 1209 24936 24938
= 1 24914
* 17085 1
* 359 59
= 24941 24942
all 24943
spec 86 112 3632
spec 24944 1 24945
spec 24414 359 24946
subst 24940 24913 24916 24947 24938
subst 24925 24913 24926 24939 24948
subst 24925 24926 24923 24932 24949
subst 24924 24916 24923 24950 24921
subst 24915 24926 24923 24932 24939
subst 24915 24923 24916 24951 24952
subst 24915 24916 148 24922 24953
imp 749 11443
all 24955
all 24956
* 2802 935
s 24958
+ 24959 1
= 24960 17643
imp 24961 89
all 24962
imp 24963 89
+ 17648 24958
= 17 24965
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 24964 24970
imp 24971 89
imp 24972 89
imp 24957 24973
imp 24974 89
imp 24975 89
imp 466 24976
imp 24977 89
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
all 24982
imp 24983 89
+ 127 168
= 18428 1
+ 17 127
+ 51 24987
+ 359 231
= 1 24989
= 24989 1
+ 127 18336
+ 359 10423
= 24993 1
+ 51 133
+ 51 18427
= 24996 219
+ 1 359
= 2244 24998
spec 15 127 3632
spec 24999 17 25000
refl 24995
law 25002
subst 24997 133 24987 25001 25003
+ 359 219
+ 51 2244
= 25005 25006
+ 750 8
+ 5 4829
= 25008 25009
all 25010
spec 34 127 3632
spec 25011 51 25012
spec 25007 17 25013
subst 24994 24995 24988 25004 25014
= 24989 2244
= 231 1
spec 18340 51 18341
= 1 10458
= 10458 1
= 10467 193
refl 18367
law 25022
subst 25021 18366 17 24780 25023
addS 17 0
law 25025
subst 25020 18367 168 25024 25026
refl 18363
law 25028
subst 25019 18363 168 25027 25029
subst 25017 18363 18336 25018 25030
refl 24985
law 25032
subst 25016 168 18336 25031 25033
subst 24991 24992 24988 25015 25034
subst 24990 24985 24988 25035 25033
+ 24987 51
+ 112 359
+ 25038 51
= 25039 1
+ 17 10426
+ 112 219
+ 51 113
= 25042 25043
+ 127 8
= 25045 10537
all 25046
spec 34 17 3632
spec 25047 51 25048
spec 25044 127 25049
+ 17 10463
+ 359 51
+ 112 25052
= 25053 113
spec 24999 51 25000
refl 25051
law 25056
subst 25054 10463 10426 25055 25057
+ 25038 1
+ 112 2244
= 25059 25060
+ 11220 1
= 25062 25045
all 25063
spec 23 17 3632
spec 25064 127 25065
spec 25061 51 25066
subst 25040 25051 25041 25058 25067
subst 25040 25041 24988 25050 25068
s 24987
= 1 25039
+ 24987 0
s 25072
+ 25038 0
s 25074
= 25075 193
add0 24987
law 25077
refl 25073
law 25079
subst 25076 25072 24987 25078 25080
addS 24987 0
law 25082
subst 25040 25073 25070 25081 25083
refl 25037
law 25085
subst 25071 25037 25070 25084 25086
= 18428 193
refl 2351
law 25089
subst 25088 133 24987 25001 25090
subst 24986 25070 25037 25087 25091
subst 24986 25037 24988 25069 25092
subst 24986 24988 24985 25036 25093
+ 935 757
= 169 25095
imp 25096 89
all 25097
imp 25098 89
imp 25099 2265
all 25100
all 25101
+ 757 359
s 25103
* 25104 5
s 25105
= 19136 25106
imp 25107 89
all 25108
imp 25109 89
* 1 25106
+ 25111 19134
= 17 25112
imp 25113 89
all 25114
imp 25115 89
imp 25116 89
imp 25110 25117
imp 25118 89
imp 25119 89
imp 25102 25120
imp 25121 89
imp 25122 89
imp 466 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 25128 89
all 25129
imp 25130 89
+ 1416 902
= 169 25132
imp 25133 89
all 25134
imp 25135 89
imp 25136 11443
all 25137
all 25138
s 1281
* 25140 5
s 25141
= 380 25142
imp 25143 89
all 25144
imp 25145 89
* 1 25142
+ 25147 112
= 17 25148
imp 25149 89
all 25150
imp 25151 89
imp 25152 89
imp 25146 25153
imp 25154 89
imp 25155 89
imp 25139 25156
imp 25157 89
imp 25158 89
imp 466 25159
imp 25160 89
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
s 25132
= 169 25168
imp 25169 89
all 25170
imp 25171 89
imp 25172 11443
all 25173
all 25174
s 25140
* 25176 5
s 25177
= 18852 25178
imp 25179 89
all 25180
imp 25181 89
* 1 25178
+ 25183 18850
= 17 25184
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
imp 25182 25189
imp 25190 89
imp 25191 89
imp 25175 25192
imp 25193 89
imp 25194 89
imp 466 25195
imp 25196 89
imp 25197 89
all 25198
imp 25199 89
imp 25200 89
all 25201
imp 25202 89
imp 25167 25203
spec 18909 133 18910
spec 25204 313 25205
= 19272 25142
imp 25207 89
all 25208
imp 25209 89
+ 25147 3086
= 17 25211
imp 25212 89
all 25213
imp 25214 89
imp 25215 89
imp 25210 25216
imp 25217 89
imp 25218 89
imp 25139 25219
imp 25220 89
imp 25221 89
imp 466 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
imp 25227 89
all 25228
imp 25229 89
imp 18756 25230
spec 25231 1 3632
mp 17349 25232 3632
mp 25131 25206 25233
subst 24984 2351 24985 25094 25234
subst 24912 24913 148 24954 25235
intro 25236
mp 23780 3632 3632
intro 25238
intro 25239
mp 23782 3632 25240
intro 25241
dne 25242
mp 23780 25237 25243
intro 25244
mp 17349 3632 3632
intro 25246
intro 25247
mp 23782 3632 25248
intro 25249
dne 25250
mp 17349 25245 25251
intro 25252
mp 23783 25253 3632
mp 24876 3632 25254
intro 25255
gen 25256
mp 23785 24837 25257
intro 25258
dne 25259
intro 25260
gen 25261
intro 25262
gen 25263
mp 24660 24788 25264
intro 25265
gen 25266
gen 25267
gen 25268
mp 1327 24619 25269
intro 25270
= 358 3177
imp 25272 89
all 25273
imp 25274 89
+ 3182 127
= 17 25276
imp 25277 89
all 25278
imp 25279 89
imp 25280 89
imp 25275 25281
imp 25282 89
imp 25283 89
imp 3174 25284
imp 25285 89
imp 25286 89
imp 466 25287
imp 25288 89
imp 25289 89
all 25290
imp 25291 89
imp 25292 89
all 25293
imp 25294 89
imp 3202 104
imp 25295 25296
all 25297
all 25298
imp 1248 25299
all 25300
= 358 453
imp 25302 89
all 25303
imp 25304 89
+ 458 127
= 17 25306
imp 25307 89
all 25308
imp 25309 89
imp 25310 89
imp 25305 25311
imp 25312 89
imp 25313 89
imp 1909 25314
imp 25315 89
imp 25316 89
imp 466 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
all 25323
imp 25324 89
imp 1920 104
imp 25325 25326
all 25327
all 25328
ind 1248
imp 19816 1131
spec 1133 17 3632
spec 25331 1 25332
mp 1920 25333 3632
subst 1748 1 51 25334 11612
spec 25331 5 25332
mp 25325 25336 3632
subst 402 51 1 25335 25337
intro 25338
intro 25339
gen 25340
gen 25341
mp 25329 25330 25342
= 17 23757
imp 25344 89
imp 11488 25345
imp 25346 89
imp 25347 89
all 25348
imp 18959 15762
imp 25350 89
imp 25351 89
imp 466 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
imp 25357 89
all 25358
imp 25359 89
imp 25360 23781
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 11363 25365
imp 11533 1147
imp 25367 89
imp 25368 89
imp 466 25369
imp 25370 89
imp 25371 89
all 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
imp 11468 24804
imp 25378 89
imp 25379 89
all 25380
imp 25381 89
imp 25377 25382
all 25383
spec 1219 112 3632
spec 25384 17 25385
spec 25366 5 25386
mp 25295 25387 3632
= 17 18685
imp 25389 89
imp 25360 25390
imp 25391 89
imp 25392 89
all 25393
imp 18993 16819
imp 25395 89
imp 25396 89
imp 466 25397
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 24804
imp 25406 89
imp 25407 89
all 25408
imp 25409 89
imp 11424 25410
spec 24833 112 24834
spec 25411 5 25412
mp 11339 25413 3632
* 17 750
= 25415 1
mp 25389 3632 3632
intro 25417
intro 25418
mp 25391 3632 25419
intro 25420
dne 25421
subst 311 17 18685 25422 14159
= 25415 24077
imp 18959 17840
imp 25425 89
imp 25426 89
imp 466 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
= 1589 16549
imp 25436 89
all 25437
imp 25438 89
+ 16554 359
= 17 25440
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
imp 25439 25445
imp 25446 89
imp 25447 89
imp 18993 25448
imp 25449 89
imp 25450 89
imp 466 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
imp 25405 402
imp 25459 25460
imp 19379 104
imp 19039 25462
all 25463
spec 25464 5 3632
spec 25461 1 25465
= 112 486
imp 25467 89
imp 25435 25468
mp 25435 3632 3632
intro 25470
intro 25471
mp 25469 3632 25472
intro 25473
dne 25474
mp 25435 25466 25475
mp 25360 3632 3632
intro 25477
intro 25478
mp 25391 3632 25479
intro 25480
dne 25481
mp 25360 25476 25482
refl 486
law 25484
subst 25424 5 1 25483 25485
subst 25416 18685 17 25423 25486
mp 25467 3632 3632
intro 25488
intro 25489
mp 25469 3632 25490
intro 25491
dne 25492
subst 3629 486 17 25487 25493
mp 14621 3632 25494
intro 25495
gen 25496
mp 25394 25414 25497
intro 25498
dne 25499
mp 37 3632 25500
intro 25501
gen 25502
mp 25349 25388 25503
intro 25504
dne 25505
intro 25506
intro 25507
gen 25508
gen 25509
intro 25510
gen 25511
mp 25301 25343 25512
gen 25513
mp 1250 25271 25514
intro 25515
imp 25349 89
= 112 18685
imp 25518 89
imp 25360 25519
imp 25520 89
imp 25521 89
all 25522
imp 25523 89
* 360 17
s 25525
= 7 25526
imp 25527 89
all 25528
imp 25529 89
* 1 25526
+ 25531 5
= 112 25532
imp 25533 89
all 25534
imp 25535 89
imp 25536 89
imp 25530 25537
imp 25538 89
imp 25539 89
all 25540
= 359 478
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 476 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
all 25551
spec 589 5 3632
spec 25552 1 25553
spec 587 112 25554
= 127 24077
imp 25556 89
imp 25405 25557
imp 25558 89
imp 25559 89
all 25560
imp 25561 89
spec 25560 1 3632
= 127 459
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
imp 457 25568
imp 25569 89
= 750 478
imp 25571 89
all 25572
imp 25573 89
imp 25574 89
imp 476 25575
imp 25576 89
= 750 1258
imp 25578 89
all 25579
imp 25580 89
imp 25581 89
imp 1257 25582
imp 25583 89
imp 25577 25584
imp 1585 25585
all 25586
all 25587
= 169 1591
imp 25589 89
all 25590
imp 25591 89
+ 1596 17
= 127 25593
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 25592 25598
imp 25599 89
imp 25600 89
imp 25588 25601
imp 25602 89
imp 25603 89
imp 25570 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
spec 25358 17 3632
= 451 14846
imp 25611 89
all 25612
imp 25613 89
* 1 14846
+ 25615 51
= 112 25616
imp 25617 89
all 25618
imp 25619 89
imp 25620 89
imp 25614 25621
imp 25622 89
* 489 127
s 25624
= 1165 25625
imp 25626 89
all 25627
imp 25628 89
* 1 25625
+ 25630 1163
= 359 25631
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 25629 25636
imp 25637 89
imp 959 25638
imp 1162 25639
all 25640
all 25641
imp 25642 25540
imp 25643 89
imp 25644 89
imp 25623 25645
imp 25646 89
spec 25607 5 3632
mp 25623 3632 3632
= 380 1414
imp 25650 89
all 25651
imp 25652 89
= 7 630
imp 25654 89
all 25655
imp 25656 89
* 1 630
+ 25658 5
= 750 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 25657 25664
imp 25665 89
* 2096 359
s 25667
= 1253 25668
imp 25669 89
all 25670
imp 25671 89
* 1 25668
+ 25673 1251
= 750 25674
imp 25675 89
all 25676
imp 25677 89
imp 25678 89
imp 25672 25679
imp 25680 89
imp 25666 25681
imp 25653 25682
* 489 750
s 25684
= 2252 25685
imp 25686 89
all 25687
imp 25688 89
* 1 25685
+ 25690 2250
= 757 25691
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
imp 25689 25696
imp 25697 89
imp 766 25698
imp 11369 25699
all 25700
spec 25701 5 3632
spec 25683 1 25702
= 4897 3167
imp 25704 89
all 25705
imp 25706 89
= 380 902
imp 25708 89
all 25709
imp 25710 89
= 10098 5
imp 25712 89
all 25713
imp 25714 89
imp 25715 14587
imp 25711 25716
= 358 17
imp 25718 89
all 25719
imp 25720 89
imp 108 2325
imp 25721 25722
all 25723
spec 125 6 3632
spec 25724 750 25725
spec 25717 1001 25726
mp 1162 25727 3632
spec 102 750 3632
mp 25707 25728 25729
mp 3171 25703 25730
mp 959 25731 3632
intro 25732
intro 25733
gen 25734
gen 25735
mp 25642 3632 25736
mp 25539 25737 3632
intro 25738
mp 25644 25649 25739
intro 25740
mp 25647 25648 25741
intro 25742
mp 25609 25610 25743
intro 25744
mp 25360 3632 25745
* 3175 17
s 25747
= 1090 25748
imp 25749 89
all 25750
imp 25751 89
* 1 25748
+ 25753 1088
= 112 25754
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
imp 25752 25759
imp 25760 89
= 358 25748
imp 25762 89
all 25763
imp 25764 89
+ 25753 127
= 112 25766
imp 25767 89
all 25768
imp 25769 89
imp 25770 89
imp 25765 25771
imp 25772 89
* 11312 112
s 25774
= 1589 25775
imp 25776 89
all 25777
imp 25778 89
* 1 25775
+ 25780 359
= 127 25781
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
imp 25779 25786
imp 25787 89
= 7 25775
imp 25789 89
all 25790
imp 25791 89
+ 25780 5
= 127 25793
imp 25794 89
all 25795
imp 25796 89
imp 25797 89
imp 25792 25798
imp 25799 89
imp 25800 3629
imp 25788 25801
* 11373 127
s 25803
= 169 25804
imp 25805 89
all 25806
imp 25807 89
* 1 25804
+ 25809 17
= 359 25810
imp 25811 89
all 25812
imp 25813 89
imp 25814 89
imp 25808 25815
imp 25816 89
= 7 25804
imp 25818 89
all 25819
imp 25820 89
+ 25809 5
= 359 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25821 25827
imp 25828 89
imp 25829 104
imp 25817 25830
all 25831
= 169 630
imp 25833 89
all 25834
imp 25835 89
+ 25658 17
= 750 25837
imp 25838 89
all 25839
imp 25840 89
imp 25841 89
imp 25836 25842
imp 25843 89
imp 25666 104
imp 25844 25845
all 25846
all 25847
= 757 704
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
imp 702 25853
imp 25854 89
= 757 830
imp 25856 89
all 25857
imp 25858 89
imp 25859 89
imp 829 25860
imp 25861 89
imp 25862 104
imp 25855 25863
all 25864
all 25865
all 25866
spec 843 17 3632
spec 25867 5 25868
spec 25848 357 25869
spec 25832 112 25870
spec 25802 18685 25871
mp 25773 25872 3632
= 1477 1001
imp 25874 89
all 25875
imp 25876 89
* 1001 112
s 25878
= 7 25879
imp 25880 89
all 25881
imp 25882 89
* 1 25879
+ 25884 5
= 127 25885
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
imp 25883 25890
imp 25891 89
= 972 25775
imp 25893 89
all 25894
imp 25895 89
+ 25780 970
= 127 25897
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 25896 25902
imp 25903 89
imp 25892 25904
imp 25877 25905
imp 3171 25639
all 25907
spec 25908 127 3632
spec 25906 1 25909
spec 92 357 3632
mp 16847 25910 25911
mp 25539 25912 3632
mp 25761 25873 25913
mp 25518 25746 25914
intro 25915
mp 25521 25563 25916
intro 25917
mp 25562 3632 25918
intro 25919
gen 25920
mp 25541 25555 25921
intro 25922
dne 25923
intro 25924
mp 1146 3632 3632
intro 25926
intro 25927
mp 1148 3632 25928
intro 25929
dne 25930
mp 1146 25925 25931
intro 25932
mp 1008 3632 3632
intro 25934
intro 25935
mp 1148 3632 25936
intro 25937
dne 25938
mp 1008 25933 25939
intro 25940
mp 1149 3632 3632
intro 25942
intro 25943
mp 1151 3632 25944
intro 25945
dne 25946
mp 1149 25941 25947
intro 25948
mp 466 3632 3632
intro 25950
intro 25951
mp 1151 3632 25952
intro 25953
dne 25954
mp 466 25949 25955
intro 25956
mp 1152 25957 3632
mp 25524 3632 25958
intro 25959
gen 25960
mp 1154 3632 25961
intro 25962
dne 25963
mp 25517 3632 25964
intro 25965
gen 25966
mp 1157 3632 25967
intro 25968
dne 25969
intro 25970
gen 25971
gen 25972
gen 25973
mp 1220 25516 25974
intro 25975
= 358 14846
imp 25977 89
all 25978
imp 25979 89
+ 25615 127
= 112 25981
imp 25982 89
all 25983
imp 25984 89
imp 25985 89
imp 25980 25986
imp 25987 89
= 7 14846
imp 25989 89
all 25990
imp 25991 89
+ 25615 5
= 112 25993
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
imp 25992 25998
imp 25999 89
imp 26000 1766
imp 25988 26001
= 169 14789
imp 26003 89
all 26004
imp 26005 89
* 1 14789
+ 26007 17
= 127 26008
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 26006 26013
imp 26014 89
= 7 14789
imp 26016 89
all 26017
imp 26018 89
+ 26007 5
= 127 26020
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
imp 26019 26025
imp 26026 89
imp 26027 104
imp 26015 26028
all 26029
= 750 704
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
imp 702 26035
imp 26036 89
= 750 830
imp 26038 89
all 26039
imp 26040 89
imp 26041 89
imp 829 26042
imp 26043 89
imp 26044 104
imp 26037 26045
all 26046
all 26047
all 26048
spec 843 5 3632
spec 26049 1 26050
spec 841 0 26051
spec 26030 17 26052
spec 26002 51 26053
mp 1118 26054 3632
mp 466 26055 3632
intro 26056
mp 1118 3632 3632
intro 26058
intro 26059
mp 1120 3632 26060
intro 26061
dne 26062
mp 1118 26057 26063
intro 26064
mp 1106 3632 3632
intro 26066
intro 26067
mp 1120 3632 26068
intro 26069
dne 26070
mp 1106 26065 26071
intro 26072
mp 1121 3632 3632
intro 26074
intro 26075
mp 1123 3632 26076
intro 26077
dne 26078
mp 1121 26073 26079
intro 26080
mp 1123 3632 25952
intro 26082
dne 26083
mp 466 26081 26084
intro 26085
mp 1124 26086 3632
mp 2540 3632 26087
intro 26088
gen 26089
mp 1126 3632 26090
intro 26091
dne 26092
mp 2642 3632 26093
intro 26094
gen 26095
mp 1129 3632 26096
intro 26097
dne 26098
intro 26099
gen 26100
gen 26101
mp 1134 25976 26102
intro 26103
mp 288 3632 3632
intro 26105
intro 26106
mp 290 3632 26107
intro 26108
dne 26109
mp 274 26110 11673
mp 610 23834 11723
imp 14621 187
+ 385 5
= 26114 359
imp 26115 89
imp 749 26116
imp 26117 89
= 380 750
imp 26119 89
all 26120
imp 26121 89
+ 1358 17
= 26123 750
imp 26124 89
imp 26122 26125
imp 26126 89
= 18034 750
imp 26128 89
imp 15909 26129
imp 26130 89
imp 14641 403
imp 26132 89
imp 26131 26133
imp 26127 26134
= 358 757
imp 26136 89
all 26137
imp 26138 89
+ 1456 112
= 26140 757
imp 26141 89
imp 26139 26142
imp 26143 89
= 23594 757
imp 26145 89
imp 1455 26146
imp 26147 89
= 359 5
imp 1766 89
imp 26149 26150
imp 26151 89
imp 26148 26152
imp 26144 26153
all 26154
+ 2773 17
= 26156 902
imp 26157 89
imp 25711 26158
imp 26159 89
= 9780 902
imp 26161 89
imp 2772 26162
imp 26163 89
imp 21009 403
imp 26165 89
imp 26164 26166
imp 26160 26167
all 26168
all 26169
= 380 935
imp 26171 89
all 26172
imp 26173 89
= 24200 935
imp 26175 89
imp 26174 26176
imp 26177 89
= 8852 935
imp 26179 89
imp 5981 26180
imp 26181 89
imp 26182 405
imp 26178 26183
all 26184
all 26185
all 26186
= 386 1416
imp 26188 89
imp 384 26189
imp 26190 89
= 396 1416
imp 26192 89
imp 394 26193
imp 26194 89
imp 26195 405
imp 26191 26196
all 26197
all 26198
all 26199
all 26200
spec 412 359 3632
spec 26201 127 26202
spec 26187 112 26203
spec 26170 5 26204
spec 26155 17 26205
spec 26135 1 26206
mp 26118 26207 3632
mp 1333 26208 3632
mp 14621 3632 3632
intro 26210
intro 26211
mp 26113 26209 26212
intro 26213
dne 26214
intro 26215
mp 1330 26216 24594
intro 26217
mp 394 26218 24599
intro 26219
mp 1333 26220 3632
mp 14621 3632 26221
intro 26222
gen 26223
mp 1335 26112 26224
intro 26225
dne 26226
intro 26227
mp 281 3632 3632
intro 26229
intro 26230
mp 283 3632 26231
intro 26232
dne 26233
mp 281 26228 26234
intro 26235
mp 278 3632 3632
intro 26237
intro 26238
mp 283 3632 26239
intro 26240
dne 26241
mp 278 26236 26242
intro 26243
mp 284 26244 3632
mp 37 3632 26245
intro 26246
gen 26247
mp 286 26111 26248
intro 26249
dne 26250
mp 104 3632 26251
intro 26252
mp 1069 3632 3632
intro 26254
intro 26255
mp 1080 3632 26256
intro 26257
dne 26258
mp 268 26259 3632
subst 1748 1 0 26260 11612
mp 270 3632 3632
intro 26262
intro 26263
mp 290 3632 26264
intro 26265
dne 26266
mp 268 26267 3632
subst 402 0 1 26261 26268
mp 104 3632 26269
intro 26270
mp 11576 26253 26271
intro 26272
dne 26273
intro 26274
intro 26275
gen 26276
gen 26277
gen 26278
gen 26279
mp 1087 26104 26280
intro 26281
= 380 127
imp 26283 89
all 26284
imp 26285 89
imp 26286 1053
imp 26287 89
= 16433 359
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
imp 16432 26293
imp 26294 89
imp 384 26290
imp 26296 89
imp 14621 89
imp 104 26298
= 358 359
imp 26300 89
all 26301
imp 26302 89
+ 395 112
= 26304 359
imp 26305 89
imp 26303 26306
imp 26307 89
= 1589 750
imp 26309 89
all 26310
imp 26311 89
+ 16576 127
= 26313 750
imp 26314 89
imp 26312 26315
imp 26316 89
imp 3629 89
imp 37 26318
imp 26319 89
imp 23546 26320
imp 26317 26321
= 1477 757
imp 26323 89
all 26324
imp 26325 89
+ 19134 359
= 26327 757
imp 26328 89
imp 26326 26329
imp 26330 89
imp 9792 89
imp 401 26332
imp 26333 89
imp 26148 26334
imp 26331 26335
all 26336
+ 2802 17
= 26338 902
imp 26339 89
imp 25711 26340
imp 26341 89
imp 5659 403
imp 26343 89
imp 26164 26344
imp 26342 26345
all 26346
all 26347
spec 26187 5 26203
spec 26348 112 26349
spec 26337 1 26350
spec 26322 17 26351
mp 26308 26352 3632
mp 26297 26353 3632
mp 26299 26354 26212
intro 26355
dne 26356
intro 26357
mp 384 3632 3632
mp 26289 26359 3632
intro 26360
mp 26297 26358 26361
mp 14621 3632 26362
intro 26363
gen 26364
mp 26291 3632 26365
intro 26366
dne 26367
intro 26368
mp 26292 3632 3632
intro 26370
intro 26371
mp 26294 3632 26372
intro 26373
dne 26374
mp 26292 26369 26375
intro 26376
mp 16432 3632 3632
intro 26378
intro 26379
mp 26294 3632 26380
intro 26381
dne 26382
mp 16432 26377 26383
intro 26384
imp 1328 2548
imp 610 26295
imp 26387 89
imp 26386 26388
mp 26387 3632 3632
intro 26390
intro 26391
mp 26389 3632 26392
intro 26393
dne 26394
mp 610 26395 11723
mp 26295 26385 26396
intro 26397
mp 26286 3632 3632
mp 1052 26399 3632
intro 26400
mp 26288 26398 26401
mp 37 3632 26402
intro 26403
gen 26404
mp 1054 3632 26405
intro 26406
dne 26407
intro 26408
mp 1055 3632 3632
intro 26410
intro 26411
mp 1057 3632 26412
intro 26413
dne 26414
mp 1055 26409 26415
intro 26416
mp 952 3632 3632
intro 26418
intro 26419
mp 1057 3632 26420
intro 26421
dne 26422
mp 952 26417 26423
intro 26424
mp 1059 3632 3632
intro 26426
intro 26427
mp 1061 3632 26428
intro 26429
dne 26430
mp 274 26431 11673
mp 1058 26425 26432
mp 104 3632 26433
intro 26434
mp 312 3632 3632
intro 26436
intro 26437
mp 324 3632 26438
intro 26439
dne 26440
mp 268 26441 3632
subst 1748 1 112 26442 11612
mp 1050 3632 3632
intro 26444
intro 26445
mp 1061 3632 26446
intro 26447
dne 26448
mp 268 26449 3632
subst 402 112 1 26443 26450
mp 104 3632 26451
intro 26452
mp 11576 26435 26453
intro 26454
dne 26455
intro 26456
intro 26457
gen 26458
gen 26459
gen 26460
gen 26461
mp 1068 26282 26462
intro 26463
imp 1158 89
all 26465
imp 26466 89
imp 1046 26467
all 26468
imp 1130 89
all 26470
imp 26471 89
ind 1046
spec 26470 51 3632
mp 520 26474 20890
intro 26475
mp 26472 26473 26476
imp 3202 89
all 26478
imp 26479 89
spec 26478 11229 3632
= 20221 3177
imp 26482 89
all 26483
imp 26484 89
+ 3182 20219
= 17 26486
imp 26487 89
all 26488
imp 26489 89
imp 26490 89
imp 26485 26491
imp 26492 89
imp 26493 89
imp 3174 26494
imp 26495 89
imp 26496 89
imp 466 26497
imp 26498 89
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
all 26503
imp 26504 89
imp 1208 26505
= 11491 1014
imp 26507 89
all 26508
imp 26509 89
+ 1019 11489
= 17 26511
imp 26512 89
all 26513
imp 26514 89
imp 26515 89
imp 26510 26516
imp 26517 89
imp 26518 89
imp 23768 26519
imp 26520 89
imp 26521 89
imp 466 26522
imp 26523 89
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 1280 26530
all 26531
spec 1042 17 3632
spec 26532 5 26533
spec 26506 1 26534
mp 1000 26535 3632
mp 1039 26481 26536
intro 26537
mp 26480 3632 26538
intro 26539
gen 26540
mp 1045 3632 26541
intro 26542
dne 26543
intro 26544
gen 26545
mp 26469 26477 26546
gen 26547
mp 1048 26464 26548
intro 26549
* 359 757
s 26551
+ 26552 1
= 26553 11314
imp 26554 89
all 26555
imp 26556 89
+ 11319 26551
= 17 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 26557 26563
imp 26564 89
imp 26565 89
imp 11311 26566
imp 26567 89
imp 26568 89
imp 466 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
= 7 627
imp 26578 89
all 26579
imp 26580 89
* 1 627
+ 26582 5
= 750 26583
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
imp 26581 26588
imp 26589 89
imp 26590 485
imp 11308 26591
all 26592
all 26593
imp 26594 89
imp 26565 26595
imp 26596 89
imp 26597 89
all 26598
imp 26599 89
imp 26600 89
all 26601
imp 766 485
imp 11369 26603
all 26604
all 26605
imp 26606 89
imp 11412 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
= 935 904
imp 26616 89
all 26617
imp 26618 89
imp 26619 89
imp 901 26620
imp 26621 89
imp 26622 485
imp 895 26623
all 26624
all 26625
imp 26626 89
imp 891 26627
imp 26628 89
imp 26629 89
all 26630
imp 26631 89
imp 26632 89
all 26633
imp 26634 89
all 26635
all 26636
spec 927 5 3632
spec 26637 1 26638
spec 925 231 26639
spec 26615 24386 26640
* 750 902
s 26642
+ 26643 1
= 26644 11375
imp 26645 89
all 26646
imp 26647 89
+ 11380 26642
= 17 26649
imp 26650 89
all 26651
imp 26652 89
imp 26653 89
imp 26648 26654
imp 26655 89
imp 26656 89
imp 11372 26657
imp 26658 89
imp 26659 89
imp 466 26660
imp 26661 89
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
all 26666
imp 26667 89
imp 18764 11443
all 26669
all 26670
* 757 935
s 26672
+ 26673 1
= 26674 18770
imp 26675 89
all 26676
imp 26677 89
+ 18775 26672
= 17 26679
imp 26680 89
all 26681
imp 26682 89
imp 26683 89
imp 26678 26684
imp 26685 89
imp 26686 89
imp 26671 26687
imp 26688 89
imp 26689 89
imp 466 26690
imp 26691 89
imp 26692 89
all 26693
imp 26694 89
imp 26695 89
all 26696
imp 26697 89
= 112 459
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
imp 457 26703
imp 26704 89
= 359 2257
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 2256 26710
imp 26711 89
imp 25548 26712
imp 11369 26713
all 26714
all 26715
= 112 26649
imp 26717 89
all 26718
imp 26719 89
imp 26720 89
imp 26648 26721
imp 26722 89
imp 26723 89
imp 26716 26724
imp 26725 89
imp 26726 89
imp 26705 26727
imp 26728 89
imp 26729 89
all 26730
imp 26731 89
spec 26696 5 3632
spec 26730 1 3632
= 451 14789
imp 26735 89
all 26736
imp 26737 89
+ 26007 51
= 127 26739
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
imp 26738 26744
imp 26745 89
= 219 1001
imp 26747 89
all 26748
imp 26749 89
= 219 3167
imp 26751 89
all 26752
imp 26753 89
= 7 14767
imp 26755 89
all 26756
imp 26757 89
* 1 14767
+ 26759 5
= 359 26760
imp 26761 89
all 26762
imp 26763 89
imp 26764 89
imp 26758 26765
imp 26766 89
imp 26767 26000
imp 26754 26768
spec 26593 0 3632
spec 26769 51 26770
spec 229 359 3632
mp 26750 26771 26772
mp 26746 26773 3632
mp 466 3632 26774
imp 2537 89
* 489 359
s 26777
= 1253 26778
imp 26779 89
all 26780
imp 26781 89
* 1 26778
+ 26783 1251
= 750 26784
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 26782 26789
imp 26790 89
+ 489 1
= 26792 1414
imp 26793 89
all 26794
imp 26795 89
= 2097 1478
imp 26797 89
all 26798
imp 26799 89
* 2096 750
s 26801
= 7 26802
imp 26803 89
all 26804
imp 26805 89
* 1 26802
+ 26807 5
= 757 26808
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 26806 26813
imp 26814 89
* 2096 127
s 26816
= 7 26817
imp 26818 89
all 26819
imp 26820 89
* 1 26817
+ 26822 5
= 359 26823
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
imp 26821 26828
imp 26829 89
imp 26815 26830
imp 26800 26831
* 1 902
imp 911 26590
imp 18764 26834
all 26835
spec 26836 6 3632
spec 26832 26833 26837
= 2097 6
imp 26839 89
all 26840
imp 26841 89
imp 14587 26842
spec 175 6 3632
spec 26843 757 26844
mp 1585 26845 3632
mp 26796 26838 26846
* 231 750
s 26848
= 7 26849
imp 26850 89
all 26851
imp 26852 89
* 1 26849
+ 26854 5
= 757 26855
imp 26856 89
all 26857
imp 26858 89
imp 26859 89
imp 26853 26860
imp 26861 89
= 2252 26802
imp 26863 89
all 26864
imp 26865 89
+ 26807 2250
= 757 26867
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
imp 26866 26872
imp 26873 89
imp 26862 26874
imp 26174 26875
* 489 757
s 26877
= 11430 26878
imp 26879 89
all 26880
imp 26881 89
* 1 26878
+ 26883 11428
= 902 26884
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 26882 26889
imp 26890 89
imp 911 26891
imp 16544 26892
all 26893
spec 26894 5 3632
spec 26876 1 26895
mp 1585 26896 3632
all 26836
imp 3490 945
all 26899
all 26900
= 380 1478
imp 26902 89
all 26903
imp 26904 89
imp 837 26862
imp 26905 26906
imp 26901 26907
= 169 5828
imp 26909 89
all 26910
imp 26911 89
* 168 935
s 26913
= 7 26914
imp 26915 89
all 26916
imp 26917 89
* 1 26914
+ 26919 5
= 1416 26920
imp 26921 89
all 26922
imp 26923 89
imp 26924 89
imp 26918 26925
imp 26926 89
imp 26927 911
imp 26912 26928
all 26929
all 26930
imp 26590 911
imp 18764 26932
imp 26931 26933
all 26934
* 168 1416
s 26936
= 7 26937
imp 26938 89
all 26939
imp 26940 89
* 1 26937
+ 26942 5
= 1469 26943
imp 26944 89
all 26945
imp 26946 89
imp 26947 89
imp 26941 26948
imp 26949 89
imp 26950 944
imp 749 26951
all 26952
all 26953
imp 766 944
imp 952 26955
imp 26954 26956
all 26957
all 26958
* 168 1469
s 26960
= 7 26961
imp 26962 89
all 26963
imp 26964 89
* 1 26961
+ 26966 5
= 1390 26967
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
imp 26965 26972
imp 26973 89
= 1416 759
imp 26975 89
all 26976
imp 26977 89
imp 26978 89
imp 756 26979
imp 26980 89
imp 26974 26981
imp 749 26982
all 26983
all 26984
= 902 856
imp 26986 89
all 26987
imp 26988 89
imp 26989 89
imp 854 26990
imp 26991 89
imp 26992 26927
imp 952 26993
imp 26985 26994
all 26995
all 26996
all 26997
* 168 1390
s 26999
= 7 27000
imp 27001 89
all 27002
imp 27003 89
* 1 27000
+ 27005 5
= 1648 27006
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
imp 27004 27011
imp 27012 89
imp 27013 766
imp 749 27014
all 27015
all 27016
imp 959 26950
imp 952 27018
imp 27017 27019
all 27020
all 27021
all 27022
all 27023
= 2789 937
imp 27025 89
all 27026
imp 27027 89
imp 27028 89
imp 934 27029
imp 27030 89
imp 27031 766
imp 749 27032
all 27033
all 27034
= 1390 759
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
imp 756 27040
imp 27041 89
imp 959 27042
imp 952 27043
imp 27035 27044
all 27045
all 27046
all 27047
all 27048
all 27049
spec 968 359 3632
spec 27050 127 27051
spec 27024 112 27052
spec 26998 17 27053
spec 26959 3167 27054
spec 26935 5 27055
spec 26908 1 27056
mp 26898 27057 3632
mp 11308 27058 3632
mp 485 27059 3632
mp 26590 26897 27060
mp 26791 26847 27061
intro 27062
= 25 902
imp 27064 89
all 27065
imp 27066 89
imp 403 14587
imp 121 27068
spec 210 5 3632
spec 27069 757 27070
spec 7560 757 7561
mp 11308 27072 3632
mp 27067 27071 27073
mp 26776 27074 3632
mp 1585 27063 27075
mp 1265 3632 27076
intro 27077
* 17 1416
s 27079
+ 27080 1
* 19909 127
s 27082
= 27081 27083
imp 27084 89
all 27085
imp 27086 89
* 1 27083
+ 27088 27079
= 359 27089
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
imp 27087 27094
imp 27095 89
subst 331 5 757 3632 14187
* 3494 127
s 27098
= 2252 27099
imp 27100 89
all 27101
imp 27102 89
* 1 27099
+ 27104 2250
= 359 27105
imp 27106 89
all 27107
imp 27108 89
imp 27109 89
imp 27103 27110
imp 27111 89
* 1414 112
s 27113
= 7 27114
imp 27115 89
all 27116
imp 27117 89
* 1 27114
+ 27119 5
= 127 27120
imp 27121 89
all 27122
imp 27123 89
imp 27124 89
imp 27118 27125
imp 27126 89
= 15880 27114
imp 27128 89
all 27129
imp 27130 89
+ 27119 757
= 127 27132
imp 27133 89
all 27134
imp 27135 89
imp 27136 89
imp 27131 27137
imp 27138 89
* 1478 127
s 27140
= 1415 27141
imp 27142 89
all 27143
imp 27144 89
* 1 27141
+ 27146 902
= 359 27147
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
imp 27145 27152
imp 27153 89
= 7 27141
imp 27155 89
all 27156
imp 27157 89
+ 27146 5
= 359 27159
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 27158 27164
imp 27165 89
imp 27166 21040
imp 27154 27167
* 1417 359
s 27169
= 169 27170
imp 27171 89
all 27172
imp 27173 89
* 1 27170
+ 27175 17
= 750 27176
imp 27177 89
all 27178
imp 27179 89
imp 27180 89
imp 27174 27181
imp 27182 89
= 7 27170
imp 27184 89
all 27185
imp 27186 89
+ 27175 5
= 750 27188
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
imp 27187 27193
imp 27194 89
imp 27195 104
imp 27183 27196
all 27197
= 169 26849
imp 27199 89
all 27200
imp 27201 89
+ 26854 17
= 757 27203
imp 27204 89
all 27205
imp 27206 89
imp 27207 89
imp 27202 27208
imp 27209 89
imp 26862 104
imp 27210 27211
all 27212
all 27213
= 902 704
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
imp 702 27219
imp 27220 89
= 902 830
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
imp 829 27226
imp 27227 89
imp 27228 104
imp 27221 27229
all 27230
all 27231
all 27232
spec 843 112 3632
spec 27233 17 27234
spec 27214 757 27235
spec 27198 750 27236
spec 27168 1 27237
* 1414 359
s 27239
= 15880 27240
imp 27241 89
all 27242
imp 27243 89
* 1 27240
+ 27245 757
= 750 27246
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
imp 27244 27251
imp 27252 89
= 1415 1414
imp 27254 89
all 27255
imp 27256 89
= 2738 1478
imp 27258 89
all 27259
imp 27260 89
* 1478 750
s 27262
= 7 27263
imp 27264 89
all 27265
imp 27266 89
* 1 27263
+ 27268 5
= 757 27269
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
imp 27267 27274
imp 27275 89
imp 27276 27166
imp 27261 27277
spec 26836 757 3632
spec 27278 750 27279
spec 92 3167 3632
mp 27257 27280 27281
mp 27253 27282 3632
mp 27139 27238 27283
= 169 667
imp 27285 89
all 27286
imp 27287 89
* 1 667
+ 27289 17
= 359 27290
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
imp 27288 27295
imp 27296 89
subst 27297 5 757 3632 3632
mp 27127 27284 27298
subst 27112 750 1 27299 3632
subst 27096 757 5 27097 27300
mp 1265 3632 27301
intro 27302
mp 26776 27078 27303
intro 27304
dne 27305
intro 27306
intro 27307
gen 27308
gen 27309
mp 11311 3632 27310
mp 26565 27311 3632
intro 27312
mp 26568 26775 27313
intro 27314
mp 26571 26734 27315
intro 27316
mp 26732 26733 27317
intro 27318
intro 27319
mp 26594 3632 3632
intro 27321
intro 27322
mp 26596 3632 27323
intro 27324
dne 27325
mp 26594 27320 27326
intro 27327
mp 26565 3632 3632
intro 27329
intro 27330
mp 26596 3632 27331
intro 27332
dne 27333
mp 26565 27328 27334
intro 27335
mp 26597 27336 3632
mp 26698 3632 27337
intro 27338
gen 27339
mp 26599 3632 27340
intro 27341
dne 27342
mp 26668 3632 27343
intro 27344
gen 27345
mp 26602 26641 27346
intro 27347
dne 27348
intro 27349
mp 891 3632 3632
intro 27351
intro 27352
mp 990 3632 27353
intro 27354
dne 27355
mp 891 27350 27356
intro 27357
mp 988 3632 3632
intro 27359
intro 27360
mp 990 3632 27361
intro 27362
dne 27363
mp 988 27358 27364
intro 27365
mp 991 3632 3632
intro 27367
intro 27368
mp 993 3632 27369
intro 27370
dne 27371
mp 991 27366 27372
intro 27373
mp 993 3632 25952
intro 27375
dne 27376
mp 466 27374 27377
intro 27378
mp 994 27379 3632
mp 26577 3632 27380
intro 27381
gen 27382
mp 996 3632 27383
intro 27384
dne 27385
mp 11304 3632 27386
intro 27387
gen 27388
mp 999 3632 27389
intro 27390
dne 27391
intro 27392
gen 27393
gen 27394
gen 27395
mp 1043 26550 27396
intro 27397
* 231 757
s 27399
= 7 27400
imp 27401 89
all 27402
imp 27403 89
* 1 27400
+ 27405 5
= 902 27406
imp 27407 89
all 27408
imp 27409 89
imp 27410 89
imp 27404 27411
imp 27412 89
imp 27413 89
all 27414
imp 944 89
all 27416
imp 27417 89
= 1416 478
imp 27419 89
all 27420
imp 27421 89
imp 27422 89
imp 476 27423
imp 27424 89
imp 27425 89
all 27426
imp 27427 89
all 27428
spec 589 750 3632
spec 27429 359 27430
spec 27418 5 27431
= 169 27400
imp 27433 89
all 27434
imp 27435 89
+ 27405 17
= 902 27437
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
imp 27436 27442
imp 27443 89
* 357 902
s 27445
= 7 27446
imp 27447 89
all 27448
imp 27449 89
* 1 27446
+ 27451 5
= 935 27452
imp 27453 89
all 27454
imp 27455 89
imp 27456 89
imp 27450 27457
imp 27458 89
* 357 750
s 27460
= 169 27461
imp 27462 89
all 27463
imp 27464 89
* 1 27461
+ 27466 17
= 757 27467
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27465 27472
imp 27473 89
= 7 27461
imp 27475 89
all 27476
imp 27477 89
+ 27466 5
= 757 27479
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
imp 27478 27484
imp 27485 89
imp 27486 104
imp 27474 27487
* 360 757
s 27489
= 169 27490
imp 27491 89
all 27492
imp 27493 89
* 1 27490
+ 27495 17
= 902 27496
imp 27497 89
all 27498
imp 27499 89
imp 27500 89
imp 27494 27501
imp 27502 89
= 7 27490
imp 27504 89
all 27505
imp 27506 89
+ 27495 5
= 902 27508
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 27507 27513
imp 27514 89
imp 27515 104
imp 27503 27516
all 27517
* 231 902
s 27519
= 169 27520
imp 27521 89
all 27522
imp 27523 89
* 1 27520
+ 27525 17
= 935 27526
imp 27527 89
all 27528
imp 27529 89
imp 27530 89
imp 27524 27531
imp 27532 89
= 7 27520
imp 27534 89
all 27535
imp 27536 89
+ 27525 5
= 935 27538
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
imp 27537 27543
imp 27544 89
imp 27545 104
imp 27533 27546
all 27547
all 27548
= 1416 704
imp 27550 89
all 27551
imp 27552 89
imp 27553 89
imp 702 27554
imp 27555 89
= 1416 830
imp 27557 89
all 27558
imp 27559 89
imp 27560 89
imp 829 27561
imp 27562 89
imp 27563 104
imp 27556 27564
all 27565
all 27566
all 27567
spec 843 359 3632
spec 27568 127 27569
spec 27549 17 27570
spec 27518 1 27571
spec 27488 5 27572
imp 27459 27486
imp 26303 27574
imp 895 26928
all 27576
spec 27577 17 3632
spec 27575 1 27578
mp 26286 27579 3632
mp 27413 27580 3632
mp 25666 27573 27581
mp 25844 27582 3632
subst 27459 1 5 27583 3632
mp 27444 3632 27584
intro 27585
gen 27586
mp 27415 27432 27587
intro 27588
dne 27589
intro 27590
intro 27591
intro 27592
gen 27593
gen 27594
gen 27595
gen 27596
gen 27597
gen 27598
gen 27599
mp 969 27398 27600
intro 27601
imp 614 556
imp 223 27603
all 27604
+ 359 17
+ 27606 1
= 27607 5
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
imp 27605 27612
imp 27613 89
imp 27614 89
imp 223 27615
imp 27616 89
imp 27617 89
all 27618
+ 750 112
+ 27620 1
= 27621 5
imp 27622 89
all 27623
imp 27624 89
imp 27625 89
imp 559 27626
imp 27627 89
imp 27628 89
imp 223 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
spec 569 113 3632
spec 27634 5 27635
imp 944 485
imp 1162 27637
all 27638
all 27639
imp 27640 89
imp 1232 27641
imp 27642 89
imp 27643 89
all 27644
imp 27645 89
imp 27646 89
all 27647
imp 27648 89
imp 911 863
imp 895 27650
all 27651
all 27652
imp 27653 89
all 27654
imp 2296 556
imp 223 27656
all 27657
imp 944 863
imp 1162 27659
all 27660
all 27661
imp 27662 89
all 27663
imp 27664 89
imp 17204 27665
imp 27658 27666
imp 223 27667
= 4897 5
imp 27669 89
all 27670
imp 27671 89
imp 26927 863
imp 749 27673
all 27674
all 27675
imp 27676 89
all 27677
imp 27678 89
imp 27672 27679
imp 559 27680
imp 223 27681
all 27682
= 1469 759
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
imp 756 27688
imp 27689 89
imp 27690 863
imp 749 27691
all 27692
all 27693
imp 27694 89
all 27695
imp 27696 89
imp 25715 27697
imp 559 27698
imp 223 27699
all 27700
all 27701
spec 876 127 3632
spec 27702 112 27703
spec 27683 17 27704
spec 27668 1 27705
mp 223 27706 3632
mp 27605 27707 3632
= 2244 27606
imp 27709 89
all 27710
imp 27711 89
= 4829 27620
imp 27713 89
all 27714
imp 27715 89
imp 27625 17204
imp 27716 27717
= 4897 17
imp 27719 89
all 27720
imp 27721 89
imp 108 27672
imp 27722 27723
all 27724
spec 125 127 3632
spec 27725 11220 27726
spec 27718 1 27727
= 11220 11220
spec 27710 5 3632
refl 11220
law 27731
mp 27729 27730 27732
intro 27733
mp 27712 27728 27734
mp 27611 27735 3632
mp 10698 27708 27736
imp 26927 485
imp 1585 27738
all 27739
all 27740
imp 27741 89
imp 1604 27742
imp 27743 89
imp 27744 89
all 27745
imp 27746 89
imp 27747 89
all 27748
imp 27749 89
* 360 112
s 27751
= 358 27752
imp 27753 89
all 27754
imp 27755 89
* 1 27752
+ 27757 127
= 5 27758
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
imp 27756 27763
imp 27764 89
= 127 26583
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
imp 26581 27770
imp 27771 89
= 112 26583
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
imp 26581 27777
imp 27778 89
imp 27772 27779
imp 1162 27780
all 27781
all 27782
imp 27783 89
imp 27765 27784
imp 27785 89
imp 27786 89
all 27787
imp 2296 662
imp 223 27789
all 27790
imp 16600 735
imp 223 27792
all 27793
* 1001 127
s 27795
= 169 27796
imp 27797 89
all 27798
imp 27799 89
* 1 27796
+ 27801 17
= 5 27802
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
imp 27800 27807
imp 27808 89
= 359 759
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
imp 756 27814
imp 27815 89
imp 27816 773
imp 1585 27817
all 27818
all 27819
imp 27820 89
imp 27809 27821
imp 27822 89
imp 27823 89
all 27824
imp 27825 89
imp 552 27826
imp 27794 27827
imp 274 27828
imp 552 618
imp 223 27830
all 27831
= 5 25837
imp 27833 89
all 27834
imp 27835 89
imp 27836 89
imp 25836 27837
imp 27838 89
= 750 904
imp 27840 89
all 27841
imp 27842 89
imp 27843 89
imp 901 27844
imp 27845 89
= 112 904
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
imp 901 27851
imp 27852 89
imp 27846 27853
imp 749 27854
all 27855
all 27856
imp 27857 89
imp 27839 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
imp 614 27863
imp 27832 27864
imp 610 27865
all 27866
spec 789 1 3632
spec 788 5 27868
spec 27867 112 27869
spec 27829 17 27870
mp 301 27871 3632
mp 27791 27872 3632
= 27621 17
imp 27874 89
all 27875
imp 27876 89
= 113 27620
imp 27878 89
all 27879
imp 27880 89
+ 757 127
= 128 27882
imp 27883 89
all 27884
imp 27885 89
+ 27882 1
= 27887 5
imp 27888 89
all 27889
imp 27890 89
imp 27891 848
imp 27886 27892
spec 17213 27606 17214
spec 27893 5 27894
+ 17 359
= 27896 27606
spec 27879 359 3632
spec 18340 359 18341
mp 27897 27898 27899
intro 27900
mp 27881 27895 27901
mp 27877 27902 3632
mp 117 27873 27903
imp 26950 485
imp 15743 27905
all 27906
all 27907
imp 27908 89
imp 16514 27909
imp 27910 89
imp 27911 89
all 27912
imp 27913 89
imp 27914 89
all 27915
imp 27916 89
spec 27915 1 3632
imp 944 27779
imp 1162 27919
all 27920
all 27921
imp 27922 89
imp 27765 27923
imp 27924 89
spec 27745 17 3632
mp 27765 3632 3632
= 359 26855
imp 27928 89
all 27929
imp 27930 89
imp 27931 89
imp 26853 27932
imp 27933 89
= 127 26855
imp 27935 89
all 27936
imp 27937 89
imp 27938 89
imp 26853 27939
imp 27940 89
imp 27934 27941
imp 25711 27942
= 359 904
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
imp 901 27948
imp 27949 89
imp 27846 27950
imp 15743 27951
all 27952
spec 27953 5 3632
spec 27943 1 27954
mp 1162 27955 3632
* 231 935
s 27957
= 7 27958
imp 27959 89
all 27960
imp 27961 89
* 1 27958
+ 27963 5
= 1416 27964
imp 27965 89
all 27966
imp 27967 89
imp 27968 89
imp 27962 27969
imp 27970 89
imp 27971 27934
imp 25711 27972
imp 26950 27846
imp 15743 27974
all 27975
spec 27976 5 3632
spec 27973 1 27977
mp 1162 27978 3632
mp 944 27979 3632
mp 27772 27956 27980
intro 27981
intro 27982
gen 27983
gen 27984
mp 27922 27927 27985
intro 27986
mp 27925 27926 27987
intro 27988
mp 27747 27918 27989
intro 27990
intro 27991
mp 27783 3632 3632
intro 27993
intro 27994
mp 27785 3632 27995
intro 27996
dne 27997
mp 27783 27992 27998
intro 27999
intro 27927
intro 28001
mp 27785 3632 28002
intro 28003
dne 28004
mp 27765 28000 28005
intro 28006
mp 27786 28007 3632
mp 27917 3632 28008
intro 28009
gen 28010
mp 27788 27904 28011
intro 28012
dne 28013
mp 27750 3632 28014
intro 28015
gen 28016
mp 27655 27737 28017
intro 28018
dne 28019
intro 28020
mp 27611 3632 3632
intro 28022
intro 28023
mp 27613 3632 28024
intro 28025
dne 28026
mp 27611 28021 28027
intro 28028
mp 27605 3632 3632
intro 28030
intro 28031
mp 27613 3632 28032
intro 28033
dne 28034
mp 27605 28029 28035
intro 28036
mp 27614 3632 3632
intro 28038
intro 28039
mp 27616 3632 28040
intro 28041
dne 28042
mp 27614 28037 28043
intro 28044
intro 20823
intro 28046
mp 27616 3632 28047
intro 28048
dne 28049
mp 223 28045 28050
intro 28051
mp 27617 28052 3632
mp 27649 3632 28053
intro 28054
gen 28055
mp 27619 27636 28056
intro 28057
dne 28058
gen 28059
gen 28060
gen 28061
gen 28062
mp 928 27602 28063
intro 28064
imp 911 27779
imp 16432 28066
all 28067
all 28068
imp 28069 89
all 28070
imp 28071 89
imp 552 28072
all 28073
= 25 17
imp 28075 89
all 28076
imp 28077 89
spec 28073 5 3632
spec 92 5 3632
mp 28078 28079 28080
intro 28081
= 169 357
imp 28083 89
all 28084
imp 28085 89
imp 28086 28066
all 28087
all 28088
imp 28089 89
all 28090
imp 28091 89
imp 253 28092
imp 28073 28093
all 28094
= 2 17
imp 28096 89
all 28097
imp 28098 89
imp 470 864
all 28100
all 28101
imp 28102 89
all 28103
imp 28104 89
imp 28099 28105
ind 28073
= 0 478
imp 28108 89
all 28109
imp 28110 89
imp 28111 89
imp 476 28112
imp 28113 89
imp 26590 28114
imp 470 28115
all 28116
all 28117
spec 28103 0 3632
= 169 17
imp 28120 89
all 28121
imp 28122 89
spec 181 5 3632
= 380 0
imp 28125 89
all 28126
imp 28127 89
imp 97 14587
imp 28128 28129
spec 25724 0 25725
spec 28130 5 28131
mp 470 28132 3632
spec 97 5 3632
mp 28099 28133 28134
mp 28123 28124 28135
intro 28136
dne 28137
intro 28138
intro 28139
gen 28140
gen 28141
mp 28118 28119 28142
intro 28143
intro 28144
mp 28106 28107 28145
= 169 360
imp 28147 89
all 28148
imp 28149 89
imp 944 773
imp 28150 28151
all 28152
all 28153
imp 28154 89
all 28155
imp 28156 89
imp 26862 89
all 28158
imp 911 89
all 28160
imp 28161 89
= 935 478
imp 28163 89
all 28164
imp 28165 89
imp 28166 89
imp 476 28167
imp 28168 89
imp 28169 89
all 28170
imp 28171 89
all 28172
spec 589 359 3632
spec 28173 127 28174
spec 28162 5 28175
imp 26927 27853
imp 1005 28177
all 28178
all 28179
imp 28180 89
all 28181
imp 28182 89
* 357 359
s 28184
= 169 28185
imp 28186 89
all 28187
imp 28188 89
* 1 28185
+ 28190 17
= 5 28191
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
imp 28189 28196
imp 28197 89
imp 27950 27853
imp 895 28199
all 28200
all 28201
imp 28202 89
imp 28198 28203
imp 28204 89
imp 28205 89
all 28206
= 59 750
imp 28208 89
all 28209
imp 28210 89
imp 2296 28211
imp 223 28212
all 28213
* 360 750
s 28215
= 169 28216
imp 28217 89
all 28218
imp 28219 89
* 1 28216
+ 28221 17
= 5 28222
imp 28223 89
all 28224
imp 28225 89
imp 28226 89
imp 28220 28227
imp 28228 89
= 750 937
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
imp 934 28234
imp 28235 89
= 112 937
imp 28237 89
all 28238
imp 28239 89
imp 28240 89
imp 934 28241
imp 28242 89
imp 28236 28243
imp 1162 28244
all 28245
all 28246
imp 28247 89
imp 28229 28248
imp 28249 89
imp 28250 89
all 28251
imp 28252 89
imp 2296 28253
imp 28214 28254
imp 2230 28255
= 59 757
imp 28257 89
all 28258
imp 28259 89
imp 552 28260
imp 223 28261
all 28262
= 5 27437
imp 28264 89
all 28265
imp 28266 89
imp 28267 89
imp 27436 28268
imp 28269 89
= 757 26920
imp 28271 89
all 28272
imp 28273 89
imp 28274 89
imp 26918 28275
imp 28276 89
= 112 26920
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
imp 26918 28282
imp 28283 89
imp 28277 28284
imp 749 28285
all 28286
all 28287
imp 28288 89
imp 28270 28289
imp 28290 89
imp 28291 89
all 28292
imp 28293 89
imp 16600 28294
imp 28263 28295
imp 1451 28296
all 28297
= 902 759
imp 28299 89
all 28300
imp 28301 89
imp 28302 89
imp 756 28303
imp 28304 89
imp 28305 773
imp 749 28306
all 28307
all 28308
imp 28309 89
imp 745 28310
imp 28311 89
imp 28312 89
all 28313
imp 28314 89
imp 552 28315
imp 738 28316
imp 274 28317
all 28318
all 28319
spec 789 5 3632
spec 28320 112 28321
spec 28298 17 28322
spec 28256 1 28323
mp 610 28324 3632
imp 16626 28211
imp 223 28326
spec 28327 1 3632
mp 223 28328 3632
imp 10698 108
imp 17414 28330
spec 124 112 20435
spec 28331 359 28332
mp 614 28333 3632
mp 17200 28334 3632
mp 16600 28329 28335
intro 28336
intro 28337
gen 28338
mp 621 28325 28339
= 4897 127
imp 28341 89
all 28342
imp 28343 89
imp 25715 108
imp 27067 28345
spec 124 750 20435
spec 28346 112 28347
* 357 757
s 28349
= 7 28350
imp 28351 89
all 28352
imp 28353 89
* 1 28350
+ 28355 5
= 902 28356
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
imp 28354 28361
imp 28362 89
imp 28363 16894
imp 944 16937
all 28365
= 8 1416
imp 28367 89
all 28368
imp 28369 89
imp 27425 28370
all 28371
all 28372
spec 794 750 3632
spec 28373 359 28374
spec 28366 17 28375
spec 28364 1 28376
mp 26862 28377 3632
mp 16626 28348 28378
mp 28344 28379 3632
mp 614 28340 28380
imp 26950 28243
imp 3171 28382
all 28383
all 28384
imp 28385 89
all 28386
imp 28387 89
spec 28386 1 3632
imp 2545 89
= 380 757
imp 28391 89
all 28392
imp 28393 89
= 750 27538
imp 28395 89
all 28396
imp 28397 89
imp 28398 89
imp 27537 28399
imp 28400 89
= 127 27538
imp 28402 89
all 28403
imp 28404 89
imp 28405 89
imp 27537 28406
imp 28407 89
imp 28401 28408
imp 28394 28409
= 359 26920
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
imp 26918 28415
imp 28416 89
imp 28277 28417
imp 1585 28418
all 28419
spec 28420 5 3632
spec 28410 1 28421
mp 895 28422 3632
* 231 1416
s 28424
= 7 28425
imp 28426 89
all 28427
imp 28428 89
* 1 28425
+ 28430 5
= 1469 28431
imp 28432 89
all 28433
imp 28434 89
imp 28435 89
imp 28429 28436
imp 28437 89
imp 28438 28401
imp 28394 28439
imp 26974 28277
imp 1585 28441
all 28442
spec 28443 5 3632
spec 28440 1 28444
mp 895 28445 3632
mp 26927 28446 3632
mp 27950 28423 28447
intro 28448
spec 27069 359 27070
spec 7560 359 7561
mp 1005 28451 3632
mp 17224 28450 28452
mp 28390 28453 3632
mp 895 28449 28454
mp 27853 3632 28455
intro 28456
* 6 902
s 28458
= 169 28459
imp 28460 89
all 28461
imp 28462 89
* 1 28459
+ 28464 17
= 127 28465
imp 28466 89
all 28467
imp 28468 89
imp 28469 89
imp 28463 28470
imp 28471 89
subst 331 5 359 3632 14187
* 1001 935
s 28474
= 7 28475
imp 28476 89
all 28477
imp 28478 89
* 1 28475
+ 28480 5
= 1416 28481
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
imp 28479 28486
imp 28487 89
* 3167 902
s 28489
= 7 28490
imp 28491 89
all 28492
imp 28493 89
* 1 28490
+ 28495 5
= 127 28496
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
imp 28494 28501
imp 28502 89
= 358 28475
imp 28504 89
all 28505
imp 28506 89
+ 28480 127
= 1416 28508
imp 28509 89
all 28510
imp 28511 89
imp 28512 89
imp 28507 28513
imp 28514 89
* 3167 1416
s 28516
= 1589 28517
imp 28518 89
all 28519
imp 28520 89
* 1 28517
+ 28522 359
= 1469 28523
imp 28524 89
all 28525
imp 28526 89
imp 28527 89
imp 28521 28528
imp 28529 89
= 7 28517
imp 28531 89
all 28532
imp 28533 89
+ 28522 5
= 1469 28535
imp 28536 89
all 28537
imp 28538 89
imp 28539 89
imp 28534 28540
imp 28541 89
imp 28542 3629
imp 28530 28543
* 1414 1469
s 28545
= 169 28546
imp 28547 89
all 28548
imp 28549 89
* 1 28546
+ 28551 17
= 1390 28552
imp 28553 89
all 28554
imp 28555 89
imp 28556 89
imp 28550 28557
imp 28558 89
= 7 28546
imp 28560 89
all 28561
imp 28562 89
+ 28551 5
= 1390 28564
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
imp 28563 28569
imp 28570 89
imp 28571 104
imp 28559 28572
all 28573
* 231 1390
s 28575
= 169 28576
imp 28577 89
all 28578
imp 28579 89
* 1 28576
+ 28581 17
= 1648 28582
imp 28583 89
all 28584
imp 28585 89
imp 28586 89
imp 28580 28587
imp 28588 89
= 7 28576
imp 28590 89
all 28591
imp 28592 89
+ 28581 5
= 1648 28594
imp 28595 89
all 28596
imp 28597 89
imp 28598 89
imp 28593 28599
imp 28600 89
imp 28601 104
imp 28589 28602
all 28603
all 28604
= 2789 704
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
imp 702 28610
imp 28611 89
= 2789 830
imp 28613 89
all 28614
imp 28615 89
imp 28616 89
imp 829 28617
imp 28618 89
imp 28619 104
imp 28612 28620
all 28621
all 28622
all 28623
spec 843 935 3632
spec 28624 902 28625
spec 28605 359 28626
spec 28574 112 28627
spec 28544 1 28628
mp 28515 28629 3632
mp 28488 28630 3632
subst 28503 112 1 28631 3632
intro 28632
* 6 1416
s 28634
= 169 28635
imp 28636 89
all 28637
imp 28638 89
* 1 28635
+ 28640 17
= 1469 28641
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 28639 28646
imp 28647 89
subst 2563 359 5 28473 10096
subst 28648 5 359 28649 3632
mp 28488 28633 28650
subst 28472 359 5 28473 28651
mp 27853 3632 28652
intro 28653
mp 28390 28457 28654
intro 28655
dne 28656
intro 28657
intro 28658
gen 28659
gen 28660
mp 28180 28389 28661
intro 28662
intro 28663
mp 28202 3632 3632
intro 28665
intro 28666
mp 28204 3632 28667
intro 28668
dne 28669
mp 28202 28664 28670
intro 28671
mp 28198 3632 3632
intro 28673
intro 28674
mp 28204 3632 28675
intro 28676
dne 28677
mp 28198 28672 28678
intro 28679
mp 28205 28680 3632
mp 28388 3632 28681
intro 28682
gen 28683
mp 28207 28381 28684
intro 28685
dne 28686
mp 28183 3632 28687
intro 28688
gen 28689
mp 28159 28176 28690
intro 28691
dne 28692
mp 28157 3632 28693
intro 28694
gen 28695
mp 28071 20745 28696
intro 28697
dne 28698
intro 28699
= 25 168
imp 28701 89
all 28702
imp 28703 89
imp 186 108
imp 28704 28705
spec 124 193 20435
spec 28706 17 28707
spec 102 1 3632
mp 102 28708 28709
mp 253 28710 3632
mp 552 28700 28711
intro 28712
intro 28713
gen 28714
mp 28095 28146 28715
mp 28074 28082 28716
intro 28717
intro 28718
intro 28719
gen 28720
gen 28721
gen 28722
gen 28723
mp 877 28065 28724
intro 28725
+ 712 5
= 28727 359
imp 28728 89
all 28729
imp 28730 89
imp 28731 89
imp 829 28732
imp 28733 89
+ 712 17
= 28735 359
imp 28736 89
all 28737
imp 28738 89
imp 28739 89
imp 702 28740
imp 28741 89
= 380 28185
imp 28743 89
all 28744
imp 28745 89
* 28185 1
+ 28747 112
= 28748 750
imp 28749 89
all 28750
imp 28751 89
imp 28752 89
imp 28746 28753
imp 28754 89
= 7 28185
imp 28756 89
all 28757
imp 28758 89
+ 28747 5
= 28760 750
imp 28761 89
all 28762
imp 28763 89
imp 28764 89
imp 28759 28765
imp 28766 89
imp 28767 402
imp 28755 28768
* 28216 1
+ 28770 17
= 28771 757
imp 28772 89
all 28773
imp 28774 89
imp 28775 89
imp 28220 28776
imp 28777 89
= 7 28216
imp 28779 89
all 28780
imp 28781 89
+ 28770 5
= 28783 757
imp 28784 89
all 28785
imp 28786 89
imp 28787 89
imp 28782 28788
imp 28789 89
imp 28790 104
imp 28778 28791
all 28792
= 800 902
imp 28794 89
all 28795
imp 28796 89
imp 28797 89
imp 799 28798
imp 28799 89
= 237 902
imp 28801 89
all 28802
imp 28803 89
imp 28804 89
imp 235 28805
imp 28806 89
imp 28807 104
imp 28800 28808
all 28809
all 28810
spec 819 127 3632
spec 28811 471 28812
spec 28793 5 28813
spec 28769 1 28814
+ 28190 5
= 750 28816
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
imp 28759 28821
imp 28822 89
imp 28823 28767
* 752 1
+ 28825 5
= 28826 757
imp 28827 89
all 28828
imp 28829 89
imp 28830 89
imp 756 28831
imp 28832 89
imp 766 28833
all 28834
= 902 478
imp 28836 89
all 28837
imp 28838 89
imp 28839 89
imp 476 28840
imp 28841 89
= 572 902
imp 28843 89
all 28844
imp 28845 89
imp 28846 89
imp 476 28847
imp 28848 89
imp 28842 28849
all 28850
all 28851
spec 824 127 3632
spec 28852 112 28853
spec 28835 17 28854
spec 28824 5 28855
mp 711 28856 3632
mp 28742 28815 28857
spec 28824 1 28855
mp 837 28859 3632
mp 28734 28858 28860
intro 28861
intro 28862
gen 28863
gen 28864
gen 28865
gen 28866
gen 28867
mp 844 28726 28868
intro 28869
mp 476 3632 3632
intro 28871
intro 28872
mp 484 3632 28873
intro 28874
dne 28875
mp 476 3632 28876
mp 482 3632 3632
intro 28878
intro 28879
mp 484 3632 28880
intro 28881
dne 28882
spec 28737 1 3632
* 670 5
+ 28885 17
= 28886 1
subst 2566 127 478 3632 17271
= 28886 42
= 712 703
spec 66 472 3632
spec 28890 1 28891
refl 572
law 28893
subst 28889 571 477 28892 28894
subst 28887 478 127 28888 28895
mp 573 28884 28896
intro 28897
mp 28739 3632 28898
intro 28899
gen 28900
mp 481 28883 28901
intro 28902
dne 28903
mp 576 28877 28904
intro 28905
intro 28906
gen 28907
gen 28908
gen 28909
gen 28910
mp 825 28870 28911
intro 28912
imp 370 89
all 28914
+ 365 17
= 366 28916
= 10459 10417
imp 28918 14641
= 24998 13
imp 28920 26149
all 28921
spec 46 112 3632
spec 28922 17 28923
spec 28919 365 28924
+ 25525 127
= 28926 1
* 360 1
+ 28928 112
+ 25525 112
= 28929 28930
spec 16722 1 16723
= 380 360
imp 28933 89
all 28934
imp 28935 89
= 358 1001
imp 28937 89
all 28938
imp 28939 89
+ 1182 112
= 28941 750
+ 28928 127
= 28943 750
imp 28944 204
imp 28942 28945
imp 28940 28946
= 1589 3167
imp 28948 89
all 28949
imp 28950 89
+ 1590 127
= 28952 757
* 1001 1
+ 28954 359
= 28955 757
imp 28956 204
imp 28953 28957
imp 28951 28958
all 28959
= 1477 1414
imp 28961 89
all 28962
imp 28963 89
+ 15747 359
= 28965 902
* 3167 1
+ 28967 17
= 28968 902
imp 28969 204
imp 28966 28970
imp 28964 28971
all 28972
all 28973
= 358 1478
imp 28975 89
all 28976
imp 28977 89
+ 16548 112
= 28979 935
* 1414 1
+ 28981 17
= 28982 935
imp 28983 204
imp 28980 28984
imp 28978 28985
all 28986
all 28987
all 28988
= 366 1416
= 369 1416
imp 28991 204
imp 28990 28992
imp 364 28993
all 28994
all 28995
all 28996
all 28997
spec 378 359 3632
spec 28998 127 28999
spec 28989 17 29000
spec 28974 112 29001
spec 28960 1 29002
spec 28947 5 29003
mp 28936 29004 3632
mp 370 29005 3632
mp 367 29006 3632
mp 108 28932 29007
= 1589 1001
imp 29009 89
all 29010
imp 29011 89
= 28926 750
= 28929 750
imp 29014 552
imp 29013 29015
imp 29012 29016
= 1477 3167
imp 29018 89
all 29019
imp 29020 89
+ 1590 359
= 29022 757
+ 28954 127
= 29024 757
imp 29025 204
imp 29023 29026
imp 29021 29027
all 29028
= 15880 1414
imp 29030 89
all 29031
imp 29032 89
+ 15747 750
= 29034 902
imp 29035 28970
imp 29033 29036
all 29037
all 29038
spec 28989 112 29000
spec 29039 17 29040
spec 29029 5 29041
spec 29017 1 29042
mp 364 29043 3632
mp 367 29044 3632
mp 370 29045 3632
mp 204 29008 29046
subst 331 5 1 29047 14187
subst 1748 1 5 29048 11612
refl 28916
law 29050
subst 28931 5 1 29049 29051
= 1 28941
refl 369
law 29054
subst 29053 369 359 3632 29055
subst 9870 369 28916 29052 29056
subst 28927 359 28916 29057 3632
mp 28917 28925 29058
mp 14621 3632 29059
intro 29060
gen 29061
mp 28915 3632 29062
intro 29063
dne 29064
mp 37 3632 29065
intro 29066
gen 29067
mp 803 3632 29068
intro 29069
dne 29070
intro 29071
mp 811 3632 3632
intro 29073
intro 29074
mp 813 3632 29075
intro 29076
dne 29077
mp 811 29072 29078
intro 29079
mp 235 3632 3632
intro 29081
intro 29082
mp 813 3632 29083
intro 29084
dne 29085
mp 235 29080 29086
intro 29087
mp 814 29088 3632
intro 29089
mp 804 3632 3632
intro 29091
intro 29092
mp 806 3632 29093
intro 29094
dne 29095
mp 804 29090 29096
intro 29097
mp 799 3632 3632
intro 29099
intro 29100
mp 806 3632 29101
intro 29102
dne 29103
mp 799 29098 29104
intro 29105
mp 807 29106 3632
intro 29107
intro 29108
gen 29109
gen 29110
gen 29111
gen 29112
mp 820 28913 29113
intro 29114
+ 5 477
= 29116 127
spec 17412 477 3632
* 5 670
+ 17 29119
= 29120 1
spec 18360 477 18361
subst 29121 478 127 28888 29122
mp 29117 29118 29123
intro 29124
mp 17414 3632 29125
intro 29126
gen 29127
mp 481 28883 29128
intro 29129
dne 29130
intro 29131
gen 29132
gen 29133
gen 29134
gen 29135
mp 795 29115 29136
intro 29137
* 6 359
s 29139
* 29140 1
* 28185 17
s 29142
= 29141 29143
imp 29144 89
all 29145
imp 29146 89
imp 278 29147
all 29148
imp 29149 89
all 29150
imp 204 618
imp 223 29152
all 29153
* 6 750
s 29155
* 29156 1
* 26849 17
s 29158
= 29157 29159
imp 29160 89
all 29161
imp 29162 89
imp 253 29163
all 29164
imp 29165 89
all 29166
imp 29167 89
imp 29154 29168
imp 610 29169
spec 684 17 3632
spec 29170 5 29171
mp 274 29172 3632
mp 738 29173 3632
+ 28190 112
= 5 29175
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
imp 28746 29180
imp 29181 89
imp 911 27853
imp 895 29183
all 29184
all 29185
imp 29186 89
imp 29182 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
s 28885
* 669 359
+ 29194 17
* 29193 29195
+ 359 29196
= 29197 704
imp 29198 89
all 29199
imp 29200 89
imp 29201 89
imp 702 29202
imp 29203 89
* 28216 112
s 29205
* 28215 757
+ 29207 127
* 29206 29208
+ 757 29209
= 29210 759
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
imp 756 29215
imp 29216 89
imp 766 29217
imp 749 29218
all 29219
all 29220
imp 29221 89
imp 29204 29222
imp 29223 89
s 571
* 471 127
+ 29226 5
* 29225 29227
+ 127 29228
spec 29190 29229 3632
= 25 669
imp 29231 89
all 29232
imp 29233 89
imp 121 7559
spec 175 5 3632
spec 29235 471 29236
= 128 669
imp 29238 89
all 29239
imp 29240 89
= 25 127
imp 29242 89
all 29243
imp 29244 89
imp 10698 121
imp 17153 29246
spec 17784 112 17785
spec 29247 471 29248
mp 29245 29249 3632
= 13104 669
imp 29251 89
all 29252
imp 29253 89
= 128 13103
imp 29255 89
all 29256
imp 29257 89
= 2244 13179
imp 29259 89
all 29260
imp 29261 89
= 13180 5
imp 29263 89
all 29264
imp 29265 89
imp 29266 10698
imp 29262 29267
= 4829 17
imp 29269 89
all 29270
imp 29271 89
imp 108 17204
imp 29272 29273
all 29274
spec 125 112 3632
spec 29275 9882 29276
spec 29268 471 29277
= 112 9882
imp 3629 10698
spec 110 112 3632
spec 29280 9882 29281
= 1 13103
refl 9882
law 29284
subst 29283 9882 112 14799 29285
mp 29279 29282 29286
mp 29258 29278 29287
= 219 357
imp 29289 89
all 29290
imp 29291 89
= 13180 365
imp 29293 89
all 29294
imp 29295 89
imp 10698 29296
imp 29292 29297
= 219 360
imp 29299 89
all 29300
imp 29301 89
= 11911 1182
imp 29303 89
all 29304
imp 29305 89
imp 108 29306
imp 29302 29307
all 29308
= 11911 148
imp 29310 89
all 29311
imp 29312 89
imp 108 29313
imp 274 29314
all 29315
all 29316
spec 157 51 3632
spec 29317 168 29318
spec 29309 112 29319
spec 29298 112 29320
spec 229 17 3632
mp 20042 29321 29322
mp 14838 29323 14871
mp 29254 29288 29324
mp 29241 29250 29325
mp 29234 29237 29326
mp 702 3632 29327
* 1 29227
+ 29329 127
* 29330 472
+ 29331 5
= 29229 29332
spec 29199 29330 3632
s 712
* 29335 29195
+ 359 29336
* 1 29195
+ 29338 359
* 29339 670
+ 29340 17
= 29337 29341
s 28747
* 28184 750
+ 29344 5
* 29343 29345
+ 750 29346
* 1 29345
+ 29348 750
* 29349 28185
+ 29350 5
= 29347 29351
all 29352
s 28770
* 28215 17
+ 29355 5
* 29354 29356
+ 17 29357
* 1 29356
+ 29359 17
* 29360 28216
+ 29361 5
= 29358 29362
all 29363
all 29364
spec 697 471 3632
spec 29365 127 29366
spec 29353 5 29367
spec 29342 1 29368
mp 29333 29334 29369
intro 29370
mp 29201 29328 29371
intro 29372
mp 29204 3632 29373
= 28825 29209
imp 29375 89
all 29376
imp 29377 89
* 27400 1
= 29379 5
imp 29380 89
all 29381
imp 29382 89
+ 902 5
= 29384 27437
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
imp 27436 29389
imp 29390 89
imp 29383 29391
imp 27444 29392
+ 29344 112
* 29143 29394
= 169 27446
imp 29396 89
all 29397
imp 29398 89
+ 27451 17
= 935 29400
imp 29401 89
all 29402
imp 29403 89
imp 29404 89
imp 29399 29405
imp 29406 89
* 27446 1
= 29408 5
imp 29409 89
all 29410
imp 29411 89
+ 935 5
= 29413 29400
imp 29414 89
all 29415
imp 29416 89
imp 29417 89
imp 29399 29418
imp 29419 89
imp 29412 29420
imp 29407 29421
all 29422
= 169 27958
imp 29424 89
all 29425
imp 29426 89
+ 27963 17
= 1416 29428
imp 29429 89
all 29430
imp 29431 89
imp 29432 89
imp 29427 29433
imp 29434 89
* 27958 1
= 29436 5
imp 29437 89
all 29438
imp 29439 89
+ 1416 5
= 29441 29428
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
imp 29427 29446
imp 29447 89
imp 29440 29448
imp 29435 29449
all 29450
all 29451
= 1469 704
imp 29453 89
all 29454
imp 29455 89
imp 29456 89
imp 702 29457
imp 29458 89
+ 1469 5
= 29460 704
imp 29461 89
all 29462
imp 29463 89
imp 29464 89
imp 702 29465
imp 29466 89
imp 716 29467
imp 29459 29468
all 29469
all 29470
all 29471
spec 730 750 3632
spec 29472 359 29473
spec 29452 5 29474
spec 29423 1 29475
spec 29393 29395 29476
mp 766 29477 3632
= 28825 29206
imp 29479 89
all 29480
imp 29481 89
* 1001 757
s 29483
* 29484 127
s 29485
= 29379 29486
imp 29487 89
all 29488
imp 29489 89
* 29486 5
= 29379 29491
imp 29492 89
all 29493
imp 29494 89
imp 29490 29495
= 29408 17
imp 29497 89
all 29498
imp 29499 89
= 29408 69
imp 29501 89
all 29502
imp 29503 89
imp 29500 29504
all 29505
spec 540 29140 3632
spec 29506 29143 29507
spec 29496 29394 29508
* 6 757
s 29510
* 29511 1
= 29512 29486
imp 29513 89
all 29514
imp 29515 89
imp 15909 29516
spec 29517 5 3632
mp 749 29518 3632
mp 29482 29509 29519
mp 29378 29478 29520
intro 29521
intro 29522
gen 29523
gen 29524
mp 29221 29374 29525
intro 29526
mp 29224 29230 29527
intro 29528
mp 29192 3632 29529
intro 29530
gen 29531
mp 29151 29174 29532
intro 29533
dne 29534
intro 29535
intro 29536
intro 29537
gen 29538
gen 29539
gen 29540
gen 29541
mp 790 29138 29542
intro 29543
mp 702 3632 3632
intro 29545
intro 29546
mp 710 3632 29547
intro 29548
dne 29549
mp 702 3632 29550
mp 708 3632 3632
intro 29552
intro 29553
mp 710 3632 29554
intro 29555
dne 29556
+ 750 17
= 29558 29175
imp 29559 89
all 29560
imp 29561 89
= 28747 17
imp 29563 89
all 29564
+ 757 112
+ 28221 127
= 29566 29567
imp 29568 89
all 29569
imp 29570 89
* 8 28185
+ 29572 112
= 29558 29573
spec 29569 8 3632
* 18 28216
+ 29576 127
= 10417 29577
* 5 28185
+ 29579 112
subst 2560 750 29580 3632 22081
* 17 28216
+ 29582 127
+ 29583 1
= 29584 29577
* 28216 5
= 1 29586
refl 28747
law 29588
subst 29587 28747 17 3632 29589
subst 311 17 28747 29590 14159
+ 29583 29586
= 29592 1
* 1 24353
* 5 24353
+ 486 112
+ 29595 29596
+ 5 29597
+ 18685 29598
+ 29594 29599
+ 1 29600
= 1 29577
= 29577 1
+ 29595 486
+ 5 29604
+ 18685 29605
+ 29594 29606
+ 1 29607
+ 29608 112
* 5 24360
* 17 24360
+ 29611 25415
+ 17 29612
+ 1088 29613
+ 29610 29614
+ 5 29615
+ 29616 127
= 29617 1
+ 29607 112
+ 1 29619
+ 29615 127
+ 5 29621
= 29622 8
= 29621 1
+ 29606 112
+ 29594 29625
+ 29614 127
+ 29610 29627
+ 29610 1
= 29628 29629
= 29627 1
+ 29605 112
+ 18685 29632
+ 29613 127
+ 1088 29634
= 29635 8993
= 29634 1
+ 29604 112
+ 5 29638
+ 29612 127
+ 17 29640
= 29641 25
+ 29612 1
+ 25415 1
+ 29611 29644
= 29643 29645
* 112 24484
+ 29647 5
+ 29648 1
+ 29647 8
= 29649 29650
all 29651
spec 23 29595 3632
spec 29652 486 29653
spec 29646 112 29654
refl 29639
law 29656
subst 29642 29638 29597 29655 29657
+ 29613 1
+ 17 29643
= 29659 29660
+ 112 8
= 159 29662
all 29663
spec 23 5 3632
spec 29664 29604 29665
spec 29661 112 29666
subst 29637 29639 29598 29658 29667
refl 29633
law 29669
subst 29636 29632 29598 29668 29670
+ 29614 1
+ 1088 29659
= 29672 29673
spec 24103 29605 24104
spec 29674 112 29675
subst 29631 29633 29599 29671 29676
refl 29626
law 29678
subst 29630 29625 29599 29677 29679
+ 29615 1
+ 29610 29672
= 29681 29682
* 17 24484
+ 29684 5
+ 29685 1
+ 29684 8
= 29686 29687
all 29688
spec 23 29594 3632
spec 29689 29606 29690
spec 29683 112 29691
subst 29624 29626 29600 29680 29692
refl 29620
law 29694
subst 29623 29619 29600 29693 29695
+ 29616 1
+ 5 29681
= 29697 29698
spec 22 29607 10449
spec 29699 112 29700
subst 29618 29620 29601 29696 29701
= 29577 10459
= 29576 1
+ 24353 359
+ 51 29705
* 13 29706
+ 5 17
+ 24360 750
+ 51 29709
* 29708 29710
= 29711 1
+ 29594 18685
+ 1 29713
+ 29714 29605
+ 29610 1088
+ 5 29716
+ 29717 29613
= 29718 1
+ 29713 29605
+ 1 29720
+ 29716 29613
+ 5 29722
= 29723 8
+ 29716 1
+ 29610 8993
= 29725 29726
spec 29689 18685 29690
spec 29727 29605 29728
refl 29721
law 29730
subst 29724 29720 29607 29729 29731
+ 29717 1
+ 5 29725
= 29733 29734
spec 22 29713 10449
spec 29735 29605 29736
subst 29719 29721 29608 29732 29737
* 1 29706
* 5 29706
+ 29739 29740
* 5 29710
* 17 29710
+ 29742 29743
= 29744 1
+ 29714 29740
+ 29717 29743
= 29747 29733
= 29743 1
* 5 51
* 5 29705
+ 29750 29751
* 17 29709
+ 9909 29753
= 29754 1
+ 5 29751
+ 17 29753
= 29757 25
+ 24360 1
* 17 29759
+ 29611 70
= 29760 29761
* 112 8
+ 148 313
= 29763 29764
all 29765
spec 74 5 3632
spec 29766 24353 29767
spec 29762 359 29768
refl 29756
law 29770
subst 29758 29751 29604 29769 29771
+ 1 29753
= 29754 29773
refl 29752
law 29775
subst 29774 29750 5 24746 29776
subst 29755 29756 29605 29772 29777
* 17 219
+ 9909 70
= 29779 29780
spec 29766 51 29767
spec 29781 29705 29782
subst 29749 29752 29605 29778 29783
refl 29746
law 29785
subst 29748 29740 29605 29784 29786
+ 1 29743
= 29744 29788
= 29742 1
* 1 29705
+ 52 29791
* 5 29709
+ 29750 29793
= 29794 1
+ 1 29791
+ 5 29793
= 29797 8
* 5 29759
+ 29610 59
= 29799 29800
spec 74 1 3632
spec 73 24353 29802
spec 29801 359 29803
refl 29796
law 29805
subst 29798 29791 29713 29804 29806
+ 1 29793
= 29794 29808
spec 53 1 3632
refl 29792
law 29811
subst 29809 52 1 29810 29812
subst 29795 29796 29714 29807 29813
* 5 219
+ 29750 59
= 29815 29816
spec 73 51 29802
spec 29817 29705 29818
subst 29790 29792 29714 29814 29819
refl 29741
law 29821
subst 29789 29739 29714 29820 29822
subst 29745 29746 29715 29787 29823
* 29708 1
+ 59 70
= 29825 29826
spec 80 1 3632
spec 79 5 29828
spec 29827 29706 29829
subst 29712 29741 29715 29824 29830
subst 29712 29715 29608 29738 29831
* 13 28185
* 29708 28216
= 29834 29825
= 28216 1
+ 29705 51
+ 29709 51
= 29838 1
+ 51 359
+ 24353 29840
+ 24360 219
+ 51 29759
= 29842 29843
+ 24484 8
+ 24484 1
+ 5 29846
= 29845 29847
all 29848
spec 34 24353 3632
spec 29849 51 29850
spec 29844 359 29851
+ 24353 25052
+ 750 51
+ 24360 29854
= 29855 29759
spec 24247 51 24248
refl 29853
law 29858
subst 29856 25052 29840 29857 29859
+ 29709 1
+ 24360 4829
= 29861 29862
+ 24484 5
+ 29864 1
= 29865 29845
all 29866
spec 23 24353 3632
spec 29867 359 29868
spec 29863 51 29869
subst 29839 29853 29841 29860 29870
subst 29839 29841 29706 29852 29871
s 29705
= 1 29838
+ 29705 0
s 29875
+ 29709 0
s 29877
= 29878 193
add0 29705
law 29880
refl 29876
law 29882
subst 29879 29875 29705 29881 29883
addS 29705 0
law 29885
subst 29839 29876 29873 29884 29886
refl 29837
law 29888
subst 29874 29837 29873 29887 29889
= 28216 193
= 28215 1
* 10426 359
* 29840 750
= 29894 1
+ 359 24353
spec 24247 24353 24248
+ 13179 24353
+ 8626 24360
+ 1 24360
= 29899 29900
refl 29898
law 29902
subst 29901 13179 359 15560 29903
* 29840 1
+ 55 19118
= 29905 29906
spec 8651 127 8652
spec 29907 359 29908
subst 29895 29898 29896 29904 29909
subst 29895 29896 29705 29897 29910
= 28215 24077
= 360 1
= 1 25052
= 25052 1
= 24671 193
refl 10469
law 29917
subst 29916 10468 127 15595 29918
addS 127 0
law 29920
subst 29915 10469 357 29919 29921
refl 10463
law 29923
subst 29914 10463 357 29922 29924
subst 29913 10463 10426 25055 29925
refl 28184
law 29927
subst 29912 357 10426 29926 29928
subst 29892 29893 29705 29911 29929
refl 28185
law 29931
subst 29891 28184 29705 29930 29932
subst 29836 29873 29837 29890 29933
subst 29836 29837 29706 29872 29934
refl 29833
law 29936
subst 29835 28185 29706 29935 29937
= 29576 28221
spec 18360 1 18361
refl 29572
law 29941
subst 29939 8 13 29940 29942
subst 29704 29833 29707 29938 29943
subst 29704 29707 29608 29832 29944
refl 29573
law 29946
subst 29703 29572 29608 29945 29947
subst 29603 29609 29601 29702 29948
subst 29602 29573 29601 29949 29947
+ 29598 29714
+ 25415 127
+ 29611 29952
+ 17 29953
+ 29954 29717
= 29955 1
+ 18685 29597
+ 29594 29957
+ 1 29958
+ 5 29959
+ 1088 29953
+ 29610 29961
+ 5 29962
+ 17 29963
= 29964 1
+ 5 29958
+ 1 29966
+ 17 29962
+ 5 29968
= 29969 8
= 29968 1
+ 5 29957
+ 29594 29972
+ 17 29961
+ 29610 29974
= 29975 29629
+ 17 8993
= 29977 24098
+ 5 113
= 29662 29979
all 29980
spec 34 5 3632
spec 29981 18685 29982
spec 29978 29597 29983
refl 29973
law 29985
subst 29976 29972 29599 29984 29986
+ 17 29629
+ 29610 25
= 29988 29989
spec 29981 29594 29982
spec 29990 29957 29991
subst 29971 29973 29600 29987 29992
refl 29967
law 29994
subst 29970 29966 29600 29993 29995
spec 29981 1 29982
spec 32 29958 29997
subst 29965 29967 29601 29996 29998
+ 29597 29714
+ 5 30000
+ 29953 29717
+ 17 30002
= 30003 25
= 30002 1
+ 18685 29596
+ 29594 30006
+ 1 30007
+ 29595 30008
+ 1088 29952
+ 29610 30010
+ 5 30011
+ 29611 30012
= 30013 1
+ 29595 30007
+ 1 30015
+ 29611 30011
+ 5 30017
= 30018 8
= 30017 1
+ 29595 30006
+ 29594 30021
+ 29611 30010
+ 29610 30023
= 30024 29629
+ 29611 8993
+ 29611 1
+ 1088 30027
= 30026 30028
+ 29647 1
+ 5 30030
= 29650 30031
all 30032
spec 34 29595 3632
spec 30033 18685 30034
spec 30029 29596 30035
refl 30022
law 30037
subst 30025 30021 29957 30036 30038
+ 29611 29629
+ 29610 30027
= 30040 30041
spec 30033 29594 30034
spec 30042 30006 30043
subst 30020 30022 29958 30039 30044
refl 30016
law 30046
subst 30019 30015 29958 30045 30047
+ 29611 8
+ 5 30027
= 30049 30050
spec 30033 1 30034
spec 30051 30007 30052
subst 30014 30016 29959 30048 30053
+ 29596 29714
+ 29595 30055
+ 29952 29717
+ 29611 30057
= 30058 30027
= 30057 1
+ 18685 112
+ 29594 30061
+ 1 30062
+ 486 30063
+ 1088 127
+ 29610 30065
+ 5 30066
+ 25415 30067
= 30068 1
+ 486 30062
+ 1 30070
+ 25415 30066
+ 5 30072
= 30073 8
= 30072 1
+ 486 30061
+ 29594 30076
+ 25415 30065
+ 29610 30078
= 30079 29629
+ 25415 8993
+ 1088 29644
= 30081 30082
+ 11489 8
+ 11489 1
+ 5 30085
= 30084 30086
all 30087
spec 34 486 3632
spec 30088 18685 30089
spec 30083 112 30090
refl 30077
law 30092
subst 30080 30076 30006 30091 30093
+ 25415 29629
+ 29610 29644
= 30095 30096
spec 30088 29594 30089
spec 30097 30061 30098
subst 30075 30077 30007 30094 30099
refl 30071
law 30101
subst 30074 30070 30007 30100 30102
+ 25415 8
+ 5 29644
= 30104 30105
spec 30088 1 30089
spec 30106 30062 30107
subst 30069 30071 30008 30103 30108
+ 112 29714
+ 486 30110
+ 127 29717
+ 25415 30112
= 30113 29644
= 30112 1
+ 112 29713
+ 1 30116
+ 127 29716
+ 5 30118
= 30119 8
= 30118 1
+ 112 18685
+ 29594 30122
+ 127 1088
+ 29610 30124
= 30125 29629
spec 10460 18685 10461
refl 30123
law 30128
subst 30126 30122 30061 30127 30129
+ 127 29629
+ 29610 128
= 30131 30132
+ 359 8
+ 5 2244
= 30134 30135
all 30136
spec 34 112 3632
spec 30137 29594 30138
spec 30133 18685 30139
subst 30121 30123 30062 30130 30140
refl 30117
law 30142
subst 30120 30116 30062 30141 30143
spec 30137 1 30138
spec 25046 29713 30145
subst 30115 30117 30063 30144 30146
refl 30111
law 30148
subst 30114 30110 30063 30147 30149
+ 29952 1
+ 25415 128
= 30151 30152
+ 11489 5
+ 30154 1
= 30155 30084
all 30156
spec 23 486 3632
spec 30157 112 30158
spec 30153 29714 30159
subst 30060 30111 30064 30150 30160
subst 30060 30064 30008 30109 30161
refl 30056
law 30163
subst 30059 30055 30008 30162 30164
+ 29953 1
+ 29611 30151
= 30166 30167
spec 29652 29596 29653
spec 30168 29714 30169
subst 30005 30056 30009 30165 30170
subst 30005 30009 29959 30054 30171
refl 30001
law 30173
subst 30004 30000 29959 30172 30174
+ 29954 1
+ 17 30166
= 30176 30177
spec 29664 29597 29665
spec 30178 29714 30179
subst 29956 30001 29960 30175 30180
subst 29956 29960 29601 29999 30181
+ 29598 28747
+ 29954 29586
= 30184 30176
= 29586 1
* 29706 1
* 29710 5
= 30188 1
* 29705 1
+ 55 30190
* 29709 5
+ 452 30192
= 30193 1
+ 1 30190
+ 5 30192
= 30196 8
= 30192 1
* 24353 1
+ 30199 19118
* 24360 5
+ 30201 23593
= 30202 1
+ 29594 19118
+ 29610 23593
= 30205 29629
refl 30204
law 30207
subst 30206 19118 18685 24080 30208
= 30202 24259
= 30201 1
* 127 18685
* 359 1088
= 30213 1
* 23757 359
* 486 1
* 5 19118
= 30216 30217
spec 85 127 24930
spec 30218 359 30219
* 9931 359
* 17085 750
= 30222 24077
spec 24465 1 24466
refl 30221
law 30225
subst 30223 9931 23757 30224 30226
= 1 30222
spec 24529 1 24530
spec 24943 359 30229
subst 30228 30221 30212 30230 30226
subst 30214 30221 30215 30227 30231
subst 30214 30215 29594 30220 30232
* 127 19118
* 359 23593
= 30235 19118
refl 30234
law 30237
subst 30236 19118 18685 24080 30238
spec 24544 1 24545
subst 30211 30234 30212 30239 30240
subst 30211 30212 29594 30233 30241
refl 30200
law 30243
subst 30210 30199 29594 30242 30244
subst 30203 30204 29713 30209 30245
* 29709 1
+ 24542 24076
= 30247 30248
* 29864 1
* 24484 1
+ 30251 59
= 30250 30252
all 30253
spec 80 24353 3632
spec 30254 359 30255
spec 30249 1 30256
subst 30198 30200 29713 30246 30257
refl 30195
law 30259
subst 30197 30190 29713 30258 30260
+ 1 30192
= 30193 30262
refl 30191
law 30264
subst 30263 55 1 10496 30265
subst 30194 30195 29714 30261 30266
* 29710 1
+ 55 30247
= 30268 30269
spec 8651 29705 8652
spec 30270 1 30271
subst 30189 30191 29714 30267 30272
= 29586 64
subst 30274 28185 29706 29935 29589
subst 30186 30187 29714 30273 30275
refl 30183
law 30277
subst 30185 28747 29714 30276 30278
+ 1 29586
= 29592 30280
= 29583 1
= 29583 10459
= 29582 1
= 29582 70
refl 29579
law 30286
subst 30285 28185 29706 29935 30287
subst 30284 29740 29605 29784 30288
refl 29580
law 30290
subst 30283 29579 29605 30289 30291
subst 30282 29632 29598 29668 30292
+ 29580 28747
refl 30294
law 30295
subst 30281 29580 29598 30293 30296
subst 29593 30183 29951 30279 30297
subst 29593 29951 29601 30182 30298
subst 29593 29601 29573 29950 30299
subst 29585 28747 17 29591 30300
subst 29578 29580 750 29581 30301
mp 29574 29575 30302
intro 30303
mp 29571 3632 30304
intro 30305
gen 30306
mp 29565 3632 30307
intro 30308
dne 30309
mp 29562 3632 30310
intro 30311
gen 30312
mp 707 29557 30313
intro 30314
dne 30315
mp 721 29551 30316
intro 30317
intro 30318
intro 30319
gen 30320
gen 30321
gen 30322
gen 30323
gen 30324
mp 731 29544 30325
intro 30326
* 878 386
+ 112 30328
= 30329 1
* 1 1921
* 1 10992
* 112 112
* 17 30333
* 1 30334
+ 17 10992
+ 5 30336
+ 30335 30337
+ 30332 30338
+ 30331 30339
+ 64 30340
* 5 386
+ 30342 112
* 30343 357
+ 30344 17
= 1 30345
= 30345 1
+ 30335 30336
+ 30332 30348
+ 30331 30349
+ 64 30350
+ 30351 5
* 5 24386
* 5 11013
* 127 127
* 112 30355
* 5 30356
+ 112 11013
+ 30357 30358
+ 30354 30359
+ 30353 30360
+ 2139 30361
+ 30362 17
= 30363 1
+ 30350 5
+ 64 30365
+ 30361 17
+ 2139 30367
= 30368 11119
= 30367 1
+ 30349 5
+ 30331 30371
+ 30360 17
+ 30353 30373
+ 30353 1
= 30374 30375
= 30373 1
+ 30348 5
+ 30332 30378
+ 30359 17
+ 30354 30380
+ 30354 1
= 30381 30382
= 30380 1
+ 30336 5
+ 30335 30385
+ 30358 17
+ 30357 30387
+ 30357 1
= 30388 30389
= 30387 1
+ 17 11044
+ 112 25
+ 17 113
= 30393 30394
spec 25047 5 25048
spec 30395 10992 30396
+ 10992 5
+ 17 30398
+ 11013 17
+ 112 30400
= 30401 113
+ 1 11013
= 11058 30403
spec 15 10992 3632
spec 30404 5 30405
refl 30399
law 30407
subst 30402 30398 11044 30406 30408
+ 30358 1
+ 112 11058
= 30410 30411
spec 25064 10992 25065
spec 30412 5 30413
subst 30391 30399 30392 30409 30414
subst 30391 30392 30337 30397 30415
refl 30386
law 30417
subst 30390 30385 30337 30416 30418
+ 30359 1
+ 30357 30410
= 30420 30421
* 359 359
* 127 30423
* 17 30424
+ 30425 5
+ 30426 1
+ 30425 8
= 30427 30428
all 30429
spec 23 30335 3632
spec 30430 30336 30431
spec 30422 5 30432
subst 30384 30386 30338 30419 30433
refl 30379
law 30435
subst 30383 30378 30338 30434 30436
+ 30360 1
+ 30354 30420
= 30438 30439
+ 24365 1
+ 24354 8
= 30441 30442
all 30443
spec 23 30332 3632
spec 30444 30348 30445
spec 30440 5 30446
subst 30377 30379 30339 30437 30447
refl 30372
law 30449
subst 30376 30371 30339 30448 30450
+ 30361 1
+ 30353 30438
= 30452 30453
* 17 1009
+ 30455 5
+ 30456 1
+ 30455 8
= 30457 30458
all 30459
spec 23 30331 3632
spec 30460 30349 30461
spec 30454 5 30462
subst 30370 30372 30340 30451 30463
refl 30366
law 30465
subst 30369 30365 30340 30464 30466
+ 30362 1
+ 2139 30452
= 30468 30469
+ 30398 1
= 30471 11055
all 30472
spec 23 64 3632
spec 30473 30350 30474
spec 30470 5 30475
subst 30364 30366 30341 30467 30476
= 30345 42
= 30344 1
+ 30332 17
+ 64 30480
* 30481 10423
+ 30354 112
+ 2139 30483
* 30484 10426
= 30485 1
+ 64 30331
+ 30487 30349
+ 2139 30353
+ 30489 1
+ 2139 30375
= 30490 30491
spec 30473 30331 30474
spec 30492 30349 30493
* 64 10423
* 30480 10423
+ 30495 30496
* 2139 10426
* 30483 10426
+ 30498 30499
= 30500 1
+ 30487 30496
+ 30489 30499
= 30503 30490
= 30499 1
+ 30332 30335
+ 30506 30336
+ 30354 30357
+ 30508 1
+ 30354 30389
= 30509 30510
spec 30444 30335 30445
spec 30511 30336 30512
* 30332 10423
* 17 10423
+ 30514 30515
* 30354 10426
* 112 10426
+ 30517 30518
= 30519 1
+ 30506 30515
+ 30508 30518
= 30522 30509
= 30518 1
+ 9909 10992
+ 9911 11013
= 30526 30403
refl 30525
law 30528
subst 30527 9909 17 9917 30529
spec 9929 112 9936
subst 30524 30525 30336 30530 30531
refl 30521
law 30533
subst 30523 30515 30336 30532 30534
+ 1 30518
= 30519 30536
= 30517 1
* 30332 51
* 30332 112
+ 30539 30540
* 30354 51
* 30354 127
+ 30542 30543
= 30544 1
+ 30332 30540
+ 30354 30543
= 30547 30382
= 30543 1
* 10992 112
* 1 30550
* 11013 127
* 5 30552
= 30553 59
* 11013 1
* 112 9931
= 30555 30556
spec 24415 112 24416
spec 30557 112 30558
refl 30551
law 30560
subst 30554 30550 30334 30559 30561
* 30354 1
* 5 30555
= 30563 30564
spec 85 10992 24930
spec 30565 112 30566
subst 30549 30551 30335 30562 30567
refl 30546
law 30569
subst 30548 30540 30335 30568 30570
+ 1 30543
= 30544 30572
spec 53 30332 3632
refl 30541
law 30575
subst 30573 30539 30332 30574 30576
subst 30545 30546 30506 30571 30577
* 30354 219
+ 30542 30563
= 30579 30580
* 24354 8
* 24354 5
* 24354 1
+ 30583 30584
= 30582 30585
all 30586
spec 74 30332 3632
spec 30587 51 30588
spec 30581 112 30589
subst 30538 30541 30506 30578 30590
refl 30516
law 30592
subst 30537 30514 30506 30591 30593
subst 30520 30521 30507 30535 30594
* 30483 1
+ 30563 313
= 30596 30597
* 24365 1
+ 30584 59
= 30599 30600
all 30601
spec 80 30332 3632
spec 30602 17 30603
spec 30598 10423 30604
subst 30505 30516 30507 30595 30605
subst 30505 30507 30349 30513 30606
refl 30502
law 30608
subst 30504 30496 30349 30607 30609
+ 1 30499
= 30500 30611
= 30498 1
* 64 51
* 64 112
+ 30614 30615
* 2139 51
* 2139 127
+ 30617 30618
= 30619 1
+ 64 30615
+ 2139 30618
= 30622 11119
* 2139 1
* 5 70
= 30624 30625
spec 85 5 24930
spec 30626 112 30627
refl 30621
law 30629
subst 30623 30615 30331 30628 30630
+ 1 30618
= 30619 30632
spec 53 64 3632
refl 30616
law 30635
subst 30633 30614 64 30634 30636
subst 30620 30621 30487 30631 30637
* 2139 219
+ 30617 30624
= 30639 30640
* 10992 8
* 10992 5
* 10992 1
+ 30643 30644
= 30642 30645
all 30646
spec 74 64 3632
spec 30647 51 30648
spec 30641 112 30649
subst 30613 30616 30487 30638 30650
refl 30497
law 30652
subst 30612 30495 30487 30651 30653
subst 30501 30502 30488 30610 30654
* 30484 1
+ 30624 30596
= 30656 30657
* 30398 1
+ 30644 59
= 30659 30660
all 30661
spec 80 64 3632
spec 30662 30480 30663
spec 30658 10423 30664
subst 30486 30497 30488 30655 30665
subst 30486 30488 30351 30494 30666
* 30481 231
* 30484 357
= 30669 30656
refl 30668
law 30671
subst 30670 231 10423 10482 30672
* 1 357
= 30344 30674
= 30343 1
+ 64 30332
+ 30677 17
+ 2139 30354
+ 30679 1
+ 2139 30382
= 30680 30681
spec 30473 30332 30474
spec 30682 17 30683
= 30343 10417
= 30342 1
* 1 11044
* 5 25
+ 2139 59
= 30688 30689
spec 73 5 29802
spec 30690 10992 30691
= 30342 59
= 386 1
= 386 42
spec 24934 17 24935
refl 687
law 30697
subst 30695 279 10992 30696 30698
subst 30694 30398 11044 30406 30699
refl 690
law 30701
subst 30693 687 11044 30700 30702
subst 30686 30687 30677 30692 30703
refl 691
law 30705
subst 30685 690 30677 30704 30706
subst 30676 30678 30481 30684 30707
refl 692
law 30709
subst 30675 691 30481 30708 30710
subst 30479 30668 30482 30673 30711
subst 30479 30482 30351 30667 30712
refl 693
law 30714
subst 30478 692 30351 30713 30715
subst 30347 30352 30341 30477 30716
subst 30346 693 30341 30717 30715
+ 30335 11044
+ 30332 30719
+ 30331 30720
+ 64 30721
+ 17 30722
+ 17 11013
+ 30357 30724
+ 30354 30725
+ 30353 30726
+ 2139 30727
+ 112 30728
= 30729 1
+ 17 30721
+ 64 30731
+ 112 30727
+ 2139 30733
= 30734 11119
= 30733 1
+ 17 30720
+ 30331 30737
+ 112 30726
+ 30353 30739
= 30740 30375
= 30739 1
+ 17 30719
+ 30332 30743
+ 112 30725
+ 30354 30745
= 30746 30382
= 30745 1
+ 30335 30392
+ 112 30724
+ 30357 30750
= 30751 30389
refl 30749
law 30753
subst 30752 30392 30337 30397 30754
+ 112 30389
+ 30357 113
= 30756 30757
spec 25047 30335 25048
spec 30758 11044 30759
subst 30748 30749 30338 30755 30760
refl 30744
law 30762
subst 30747 30743 30338 30761 30763
+ 112 30382
+ 30354 113
= 30765 30766
spec 25047 30332 25048
spec 30767 30719 30768
subst 30742 30744 30339 30764 30769
refl 30738
law 30771
subst 30741 30737 30339 30770 30772
+ 112 30375
+ 30353 113
= 30774 30775
spec 25047 30331 25048
spec 30776 30720 30777
subst 30736 30738 30340 30773 30778
refl 30732
law 30780
subst 30735 30731 30340 30779 30781
+ 112 11119
+ 2139 113
= 30783 30784
spec 25047 64 25048
spec 30785 30721 30786
subst 30730 30732 30341 30782 30787
= 30329 113
= 30328 1
+ 1 1209
+ 51 30791
* 30792 11044
+ 5 1969
+ 51 30794
* 30795 30724
= 30796 1
+ 30331 30506
+ 64 30798
+ 11044 30799
+ 30353 30508
+ 2139 30801
+ 30724 30802
= 30803 1
+ 30335 10992
+ 30332 30805
+ 30331 30806
+ 64 30807
+ 5 30808
+ 30357 11013
+ 30354 30810
+ 30353 30811
+ 2139 30812
+ 17 30813
= 30814 1
+ 5 30807
+ 64 30816
+ 17 30812
+ 2139 30818
= 30819 11119
= 30818 1
+ 5 30806
+ 30331 30822
+ 17 30811
+ 30353 30824
= 30825 30375
= 30824 1
+ 5 30805
+ 30332 30828
+ 17 30810
+ 30354 30830
= 30831 30382
+ 17 30389
+ 30357 25
= 30833 30834
spec 29981 30335 29982
spec 30835 10992 30836
refl 30829
law 30838
subst 30832 30828 30719 30837 30839
+ 17 30382
+ 30354 25
= 30841 30842
spec 29981 30332 29982
spec 30843 30805 30844
subst 30827 30829 30720 30840 30845
refl 30823
law 30847
subst 30826 30822 30720 30846 30848
+ 17 30375
+ 30353 25
= 30850 30851
spec 29981 30331 29982
spec 30852 30806 30853
subst 30821 30823 30721 30849 30854
refl 30817
law 30856
subst 30820 30816 30721 30855 30857
+ 17 11119
+ 2139 25
= 30859 30860
spec 29981 64 29982
spec 30861 30807 30862
subst 30815 30817 30722 30858 30863
+ 10992 30799
+ 5 30865
+ 11013 30802
+ 17 30867
= 30868 25
= 30867 1
+ 10992 30798
+ 64 30871
+ 11013 30801
+ 2139 30873
= 30874 11119
= 30873 1
+ 10992 30506
+ 30331 30877
+ 11013 30508
+ 30353 30879
= 30880 30375
= 30879 1
+ 10992 30335
+ 30332 30883
+ 11013 30357
+ 30354 30885
= 30886 30382
spec 30404 30335 30405
refl 30884
law 30889
subst 30887 30883 30805 30888 30890
+ 11013 30382
+ 30354 11058
= 30892 30893
+ 24353 8
+ 24353 1
+ 5 30896
= 30895 30897
all 30898
spec 34 10992 3632
spec 30899 30332 30900
spec 30894 30335 30901
subst 30882 30884 30806 30891 30902
refl 30878
law 30904
subst 30881 30877 30806 30903 30905
+ 11013 30375
+ 30353 11058
= 30907 30908
spec 30899 30331 30900
spec 30909 30506 30910
subst 30876 30878 30807 30906 30911
refl 30872
law 30913
subst 30875 30871 30807 30912 30914
+ 11013 11119
+ 2139 11058
= 30916 30917
spec 30899 64 30900
spec 30918 30798 30919
subst 30870 30872 30808 30915 30920
refl 30866
law 30922
subst 30869 30865 30808 30921 30923
+ 30724 1
+ 17 11058
= 30925 30926
spec 29664 10992 29665
spec 30927 30799 30928
subst 30804 30866 30809 30924 30929
subst 30804 30809 30722 30864 30930
* 30791 11044
+ 11075 30932
* 51 30724
* 30794 30724
+ 30934 30935
= 30936 1
+ 11044 30932
+ 30724 30935
= 30939 30925
= 30935 1
+ 30331 30335
+ 30677 30942
+ 30353 30357
+ 30679 30944
= 30945 1
+ 30332 30942
+ 64 30947
+ 30354 30944
+ 2139 30949
= 30950 11119
+ 30354 30375
+ 30353 30382
= 30952 30953
+ 24354 1
+ 5 30955
= 30442 30956
all 30957
spec 34 30332 3632
spec 30958 30331 30959
spec 30954 30335 30960
refl 30948
law 30962
subst 30951 30947 30798 30961 30963
spec 30682 30942 30683
subst 30946 30948 30799 30964 30965
* 1209 11044
+ 30687 30967
* 5 30724
* 1969 30724
+ 30969 30970
= 30971 1
+ 30677 30967
+ 30679 30970
= 30974 30680
= 30970 1
* 1209 5
* 1209 10992
+ 30977 30978
* 1969 17
* 1969 11013
+ 30980 30981
= 30982 1
+ 30331 30978
+ 30353 30981
= 30985 30375
= 30981 1
* 112 10992
* 1 30988
* 127 11013
* 5 30990
= 30991 59
= 30990 1
* 279 112
* 385 127
= 30995 23757
refl 30994
law 30997
subst 30996 279 10992 30696 30998
= 1 30995
* 385 1
* 127 313
= 31001 31002
spec 24944 17 24945
spec 31003 112 31004
subst 31000 30994 30988 31005 30998
subst 30993 30994 30550 30999 31006
subst 30993 30550 30334 30559 31007
refl 30989
law 31009
subst 30992 30988 30334 31008 31010
spec 24929 10992 24931
subst 30987 30989 30335 31011 31012
refl 30984
law 31014
subst 30986 30978 30335 31013 31015
+ 1 30981
= 30982 31017
= 30980 1
* 1 148
* 5 146
= 31021 59
spec 24934 5 24935
refl 31020
law 31024
subst 31022 148 1921 31023 31025
spec 24929 5 24931
subst 31019 31020 30331 31026 31027
refl 30979
law 31029
subst 31018 30977 30331 31028 31030
subst 30983 30984 30942 31016 31031
* 1969 25
+ 30980 24927
= 31033 31034
* 20190 8
* 20190 5
* 20190 1
+ 31037 31038
= 31036 31039
all 31040
spec 74 1209 3632
spec 31041 5 31042
spec 31035 10992 31043
subst 30976 30979 30942 31032 31044
refl 30973
law 31046
subst 30975 30967 30942 31045 31047
+ 1 30970
= 30971 31049
refl 30968
law 31051
subst 31050 30687 30677 30692 31052
subst 30972 30973 30943 31048 31053
* 30794 1
+ 59 24927
= 31055 31056
spec 79 1209 29828
spec 31057 11044 31058
subst 30941 30968 30943 31054 31059
subst 30941 30943 30799 30966 31060
refl 30938
law 31062
subst 30940 30932 30799 31061 31063
+ 1 30935
= 30936 31065
= 30934 1
* 51 11013
+ 9880 31068
= 31069 1
+ 17 31068
= 31071 25
spec 56 10992 3632
refl 11088
law 31074
subst 31072 11084 10992 31073 31075
+ 1 31068
= 31069 31077
refl 11085
law 31079
subst 31078 452 5 14119 31080
subst 31070 11088 11044 31076 31081
* 51 25
+ 9880 55
= 31083 31084
spec 10808 5 10809
spec 31085 10992 31086
subst 31067 11085 11044 31082 31087
refl 30933
law 31089
subst 31066 11075 11044 31088 31090
subst 30937 30938 30800 31064 31091
* 30795 1
+ 55 31055
= 31093 31094
spec 8651 30791 8652
spec 31095 11044 31096
subst 30797 30933 30800 31092 31097
subst 30797 30800 30722 30931 31098
* 30792 687
* 30795 386
= 31101 31093
refl 31100
law 31103
subst 31102 687 11044 30700 31104
* 1 386
= 30328 31106
= 878 1
+ 30791 51
+ 30794 51
= 31110 1
+ 51 1209
+ 1 31112
spec 10433 1209 10435
+ 1209 51
+ 1 31115
+ 1969 51
+ 5 31117
= 31118 8
+ 1 1969
= 20185 31120
spec 15 1209 3632
spec 31121 51 31122
refl 31116
law 31124
subst 31119 31115 31112 31123 31125
+ 30794 1
+ 5 20185
= 31127 31128
spec 22 1209 10449
spec 31129 51 31130
subst 31111 31116 31113 31126 31131
subst 31111 31113 30792 31114 31132
s 30791
= 1 31110
+ 30791 0
s 31136
+ 30794 0
s 31138
= 31139 193
add0 30791
law 31141
refl 31137
law 31143
subst 31140 31136 30791 31142 31144
addS 30791 0
law 31146
subst 31111 31137 31134 31145 31147
refl 31109
law 31149
subst 31135 31109 31134 31148 31150
= 878 193
= 365 1
* 10423 1
* 10426 5
= 31155 1
+ 55 313
+ 452 395
= 31158 1
+ 1 313
+ 5 395
= 31161 8
refl 31160
law 31163
subst 31162 313 1209 24936 31164
+ 1 395
= 31158 31166
refl 31157
law 31168
subst 31167 55 1 10496 31169
subst 31159 31160 30791 31165 31170
* 10426 1
+ 55 9931
= 31172 31173
spec 8651 112 8652
spec 31174 1 31175
subst 31156 31157 30791 31171 31176
= 365 64
refl 236
law 31179
subst 31178 231 10423 10482 31180
subst 31153 31154 30791 31177 31181
refl 686
law 31183
subst 31152 236 30791 31182 31184
subst 31108 31134 31109 31151 31185
subst 31108 31109 30792 31133 31186
refl 688
law 31188
subst 31107 686 30792 31187 31189
subst 30790 31100 30793 31105 31190
subst 30790 30793 30722 31099 31191
refl 689
law 31193
subst 30789 688 30722 31192 31194
subst 30330 30723 30341 30788 31195
subst 30330 30341 693 30718 31196
gen 31197
gen 31198
gen 31199
gen 31200
mp 698 30327 31201
intro 31202
imp 253 29147
all 31204
imp 31205 89
all 31206
imp 31207 89
imp 204 31208
all 31209
spec 31209 1 3632
mp 92 31211 20609
intro 31212
imp 235 29147
all 31214
imp 31215 89
all 31216
imp 31217 89
imp 336 31218
imp 31209 31219
all 31220
imp 14577 676
all 31222
imp 31223 89
all 31224
imp 31225 89
imp 97 31226
ind 31209
* 6 112
s 31229
* 31230 1
* 472 0
s 31232
= 31231 31233
imp 31234 89
all 31235
imp 31236 89
imp 14577 31237
all 31238
spec 31224 0 3632
mp 31239 31240 14601
intro 31241
intro 31242
mp 31227 31228 31243
spec 28706 5 28707
mp 102 31245 28709
mp 336 31246 3632
mp 204 3632 31247
= 7 357
imp 31249 89
all 31250
imp 31251 89
* 28216 17
s 31253
= 29157 31254
imp 31255 89
all 31256
imp 31257 89
imp 31252 31258
all 31259
imp 31260 89
all 31261
imp 31262 89
* 630 5
= 31264 29343
imp 31265 89
all 31266
imp 31267 89
imp 31268 89
all 31269
* 752 5
= 31271 29354
imp 31272 89
all 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
imp 278 31278
imp 14838 31279
imp 28214 31280
imp 2230 31281
imp 16600 28260
imp 223 31283
all 31284
* 897 5
s 29379
= 31286 31287
imp 31288 89
all 31289
imp 31290 89
imp 31291 89
all 31292
imp 31293 89
imp 336 31294
imp 17414 31295
imp 31285 31296
imp 1451 31297
all 31298
= 59 902
imp 31300 89
all 31301
imp 31302 89
imp 614 31303
imp 223 31304
all 31305
* 930 5
* 27520 1
s 31308
= 31307 31309
imp 31310 89
all 31311
imp 31312 89
imp 31313 89
all 31314
imp 31315 89
imp 336 31316
imp 625 31317
imp 31306 31318
imp 2768 31319
all 31320
all 31321
spec 646 112 3632
spec 31322 17 31323
spec 31299 17 31324
spec 31282 5 31325
mp 610 31326 3632
mp 621 31327 3632
mp 18052 31328 18078
mp 952 31329 3632
= 7 360
imp 31331 89
all 31332
imp 31333 89
* 29484 17
s 31335
= 29512 31336
imp 31337 89
all 31338
imp 31339 89
imp 31334 31340
all 31341
imp 31342 89
all 31343
imp 31344 89
= 7 1001
imp 31346 89
all 31347
imp 31348 89
* 28459 1
* 28490 17
s 31351
= 31350 31352
imp 31353 89
all 31354
imp 31355 89
imp 31349 31356
all 31357
imp 31358 89
all 31359
imp 31360 89
* 127 31336
+ 31362 17
* 29484 31363
s 31364
= 29512 31365
imp 31366 89
all 31367
imp 31368 89
imp 31334 31369
all 31370
* 17 29343
+ 31372 1
spec 31359 31373 3632
* 930 1
= 31375 5
imp 31376 89
all 31377
imp 31378 89
s 29586
* 29206 31380
* 112 31380
+ 31382 5
* 28216 31383
s 31384
= 1 31365
* 29484 1
s 31387
* 127 31388
+ 31389 1
* 29484 31390
s 31391
* 29486 31388
= 31392 31393
* 28490 1
s 31395
* 5 31396
+ 31397 1
* 28490 31398
s 31399
* 28490 5
s 31401
* 31402 31396
= 31400 31403
all 31404
spec 657 28216 3632
spec 31405 112 31406
spec 31394 5 31407
refl 31385
law 31409
subst 31386 31385 31381 31408 31410
imp 2569 89
* 29486 31336
= 29512 31413
imp 31414 89
all 31415
imp 31416 89
* 28490 359
s 31418
= 31375 31419
imp 31420 89
all 31421
imp 31422 89
* 31419 5
= 31375 31424
imp 31425 89
all 31426
imp 31427 89
imp 31423 31428
= 29436 17
imp 31430 89
all 31431
imp 31432 89
= 29436 69
imp 31434 89
all 31435
imp 31436 89
imp 31433 31437
all 31438
* 193 750
s 31440
spec 540 31441 3632
spec 31439 29206 31442
spec 31429 31380 31443
= 31350 31419
imp 31445 89
all 31446
imp 31447 89
imp 15909 31448
spec 31449 1 3632
spec 210 1 3632
spec 209 127 31451
spec 217 1 3632
spec 216 127 31453
mp 31334 31454 3632
mp 2296 31452 31455
mp 31412 31456 3632
mp 394 31450 31457
mp 29516 31444 31458
mp 31417 3632 31459
intro 31460
* 28490 112
s 31462
* 31419 31463
= 31350 31464
imp 31465 89
all 31466
imp 31467 89
subst 1748 1 127 3632 11612
* 1001 902
s 31470
* 31471 1
= 31472 5
imp 31473 89
all 31474
imp 31475 89
* 31380 29206
= 1 31413
* 29486 1
* 1 29486
= 31479 31480
spec 66 29206 3632
spec 31481 31380 31482
refl 31381
law 31484
subst 31478 31381 31477 31483 31485
* 27490 1
= 31487 31336
imp 31488 89
all 31489
imp 31490 89
= 31472 31463
imp 31492 89
all 31493
imp 31494 89
* 31463 5
= 31472 31496
imp 31497 89
all 31498
imp 31499 89
imp 31495 31500
* 3167 935
s 31502
* 31503 1
= 31504 17
imp 31505 89
all 31506
imp 31507 89
= 31504 69
imp 31509 89
all 31510
imp 31511 89
imp 31508 31512
all 31513
spec 540 27461 3632
spec 31514 31380 31515
spec 31501 29206 31516
* 27461 17
= 31518 31380
spec 31489 17 3632
mp 31519 31520 3632
intro 31521
mp 31491 31517 31522
subst 31476 31477 31381 31486 31523
subst 31468 127 1 31469 31524
mp 31417 3632 31525
intro 31526
mp 31412 31461 31527
intro 31528
dne 31529
subst 31379 31381 31385 31411 31530
intro 31531
gen 31532
mp 31371 31374 31533
intro 31534
mp 31361 3632 31535
intro 31536
gen 31537
mp 31267 3632 31538
intro 31539
dne 31540
mp 31345 3632 31541
intro 31542
gen 31543
mp 31270 31330 31544
intro 31545
dne 31546
mp 31263 3632 31547
intro 31548
gen 31549
mp 31207 31248 31550
intro 31551
dne 31552
intro 31553
intro 31554
gen 31555
mp 31221 31244 31556
mp 31210 31213 31557
intro 31558
intro 31559
gen 31560
gen 31561
mp 685 31203 31562
intro 31563
s 148
* 17 31565
+ 31566 5
* 112 31567
s 31568
= 31569 1
* 17 17
* 5 31571
* 1 31572
+ 11229 2139
+ 31573 31574
+ 51 31575
s 279
* 31577 31565
= 1 31578
= 31578 1
+ 51 2139
+ 51 11229
* 31581 31582
+ 51 10992
+ 51 1921
* 31584 31585
= 31586 1
+ 31573 2139
+ 31582 31588
* 5 30334
+ 31590 10992
+ 31585 31591
= 31592 1
+ 11229 31588
+ 51 31594
+ 1921 31591
+ 51 31596
= 31597 219
+ 31590 1
+ 1921 31599
+ 31590 9858
= 31600 31601
+ 24386 8
+ 5 24458
= 31603 31604
all 31605
spec 34 11229 3632
spec 31606 31573 31607
spec 31602 2139 31608
refl 31595
law 31610
subst 31598 31594 31575 31609 31611
+ 31585 1
+ 51 9858
= 31613 31614
spec 10774 11229 10775
spec 31615 31588 31616
subst 31593 31595 31576 31612 31617
* 51 31582
* 2139 31582
+ 31619 31620
* 51 31585
* 10992 31585
+ 31622 31623
= 31624 1
+ 31582 31620
+ 31585 31623
= 31627 31613
= 31623 1
+ 2139 31573
spec 11121 31573 11122
* 2139 11229
+ 30617 31632
* 10992 51
* 10992 1921
+ 31634 31635
= 31636 1
+ 2139 31632
+ 10992 31635
= 31639 11010
= 31635 1
* 1 31571
* 5 31642
* 5 30333
* 17 31644
= 31645 1
* 64 31571
spec 30626 31571 30627
* 59 31571
* 69 30333
* 1 30333
= 31650 31651
spec 66 5 3632
spec 20700 1 31653
refl 31649
law 31655
subst 31652 59 64 31654 31656
= 1 31650
* 148 1
* 112 59
= 31659 31660
all 31661
spec 86 5 3632
spec 31662 1 31663
spec 84 31571 31664
subst 31658 31649 31643 31665 31656
subst 31646 31649 31647 31657 31666
subst 31646 31647 31573 31648 31667
* 17 11229
* 5 31669
* 112 1921
* 17 31671
= 31672 70
= 31671 1
* 11229 17
* 1921 1
* 5 313
= 31676 31677
spec 85 17 24930
spec 31678 17 31679
* 70 17
* 148 112
= 31682 1209
refl 31681
law 31684
subst 31683 70 11229 20702 31685
= 1 31682
spec 24415 1 24416
spec 31661 17 31688
subst 31687 31681 31669 31689 31685
subst 31674 31681 31675 31686 31690
subst 31674 31675 31642 31680 31691
refl 31670
law 31693
subst 31673 31669 31642 31692 31694
* 17 313
= 30644 31696
spec 31662 17 31663
spec 31697 11229 31698
subst 31641 31670 31643 31695 31699
subst 31641 31643 31573 31668 31700
refl 31638
law 31702
subst 31640 31632 31573 31701 31703
+ 1 31635
= 31636 31705
spec 53 2139 3632
refl 31633
law 31708
subst 31706 30617 2139 31707 31709
subst 31637 31638 31630 31704 31710
* 10992 219
+ 31634 30644
= 31712 31713
* 11013 8
* 11013 5
+ 31716 30555
= 31715 31717
all 31718
spec 74 2139 3632
spec 31719 51 31720
spec 31714 11229 31721
subst 31629 31633 31630 31711 31722
subst 31629 31630 31588 31631 31723
refl 31626
law 31725
subst 31628 31620 31588 31724 31726
+ 1 31623
= 31624 31728
= 31622 1
* 51 11229
+ 10788 31731
* 51 1921
+ 10788 31733
= 31734 1
+ 51 31731
+ 51 31733
= 31737 219
spec 56 11229 3632
refl 31736
law 31740
subst 31738 31731 11229 31739 31741
+ 1 31733
= 31734 31743
refl 31732
law 31745
subst 31744 10788 51 10799 31746
subst 31735 31736 31582 31742 31747
spec 10804 11229 10810
subst 31730 31732 31582 31748 31749
refl 31621
law 31751
subst 31729 31619 31582 31750 31752
subst 31625 31626 31589 31727 31753
* 31584 1
+ 55 30644
= 31755 31756
spec 8651 2139 8652
spec 31757 31582 31758
subst 31587 31621 31589 31754 31759
subst 31587 31589 31576 31618 31760
* 31581 648
* 31584 31565
= 31763 31755
= 31565 1
+ 11229 51
+ 1 1921
= 9858 31767
spec 15 11229 3632
spec 31768 51 31769
s 11229
+ 1921 51
= 1 31772
= 31772 1
+ 11229 0
s 31775
+ 1921 0
s 31777
= 31778 193
add0 11229
law 31780
refl 31776
law 31782
subst 31779 31775 11229 31781 31783
addS 11229 0
law 31785
subst 31774 31776 31771 31784 31786
refl 31766
law 31788
subst 31773 31766 31771 31787 31789
= 31565 193
refl 648
law 31792
subst 31791 70 11229 20702 31793
subst 31765 31771 31766 31790 31794
subst 31765 31766 31582 31770 31795
refl 31762
law 31797
subst 31764 648 31582 31796 31798
* 1 31565
= 31578 31800
= 31577 1
+ 2139 51
spec 11121 51 11122
s 2139
+ 10992 51
= 1 31806
= 31806 1
+ 2139 0
s 31809
+ 10992 0
s 31811
= 31812 193
add0 2139
law 31814
refl 31810
law 31816
subst 31813 31809 2139 31815 31817
addS 2139 0
law 31819
subst 31808 31810 31805 31818 31820
refl 31803
law 31822
subst 31807 31803 31805 31821 31823
= 31577 193
refl 653
law 31826
subst 31825 69 2139 11127 31827
subst 31802 31805 31803 31824 31828
subst 31802 31803 31581 31804 31829
refl 654
law 31831
subst 31801 653 31581 31830 31832
subst 31580 31762 31583 31799 31833
subst 31580 31583 31576 31761 31834
subst 31579 654 31576 31835 31832
+ 31575 51
+ 1921 10992
+ 31590 31838
+ 31839 51
= 31840 1
+ 51 31574
+ 31573 31842
+ 31590 219
+ 51 31599
= 31844 31845
* 17 30356
+ 31847 8
+ 31847 1
+ 5 31849
= 31848 31850
all 31851
spec 34 31573 3632
spec 31852 51 31853
spec 31846 31574 31854
+ 31574 51
+ 31573 31856
+ 31838 51
+ 31590 31858
= 31859 31599
= 31858 1
+ 11229 31581
+ 1921 219
= 31863 31614
spec 31606 51 31607
spec 31864 2139 31865
+ 11229 31803
+ 1921 31806
= 31868 9858
refl 31867
law 31870
subst 31869 31803 31581 31804 31871
+ 31838 1
+ 1921 11010
= 31873 31874
+ 24386 5
+ 31876 1
= 31877 31603
all 31878
spec 23 11229 3632
spec 31879 2139 31880
spec 31875 51 31881
subst 31861 31867 31862 31872 31882
subst 31861 31862 31842 31866 31883
refl 31857
law 31885
subst 31860 31856 31842 31884 31886
+ 31839 1
+ 31590 31873
= 31888 31889
+ 31847 5
+ 31891 1
= 31892 31848
all 31893
spec 23 31573 3632
spec 31894 31574 31895
spec 31890 51 31896
subst 31841 31857 31843 31887 31897
subst 31841 31843 31576 31855 31898
s 31575
= 1 31840
+ 31575 0
s 31902
+ 31839 0
s 31904
= 31905 193
add0 31575
law 31907
refl 31903
law 31909
subst 31906 31902 31575 31908 31910
addS 31575 0
law 31912
subst 31841 31903 31900 31911 31913
refl 31837
law 31915
subst 31901 31837 31900 31914 31916
= 31569 193
= 31568 1
* 1 2139
+ 31920 5
+ 1 31921
* 17 31922
* 5 10992
+ 31924 17
+ 5 31925
* 112 31926
= 31927 1
* 17 31921
+ 70 31929
* 112 31925
+ 148 31931
= 31932 1
+ 11229 31929
+ 1921 31931
= 31935 9858
= 31931 1
* 17 31920
+ 31938 69
* 112 31924
+ 31940 279
= 31941 1
+ 31573 69
+ 31590 279
= 31944 31599
refl 31943
law 31946
subst 31945 69 2139 11127 31947
= 31941 11211
= 31940 1
* 17 2139
* 1 31951
* 5 30988
= 31953 59
= 30988 1
* 2139 17
spec 31697 17 31698
* 69 17
= 30994 1209
refl 31958
law 31960
subst 31959 69 2139 11127 31961
= 1 30994
* 279 1
* 112 70
= 31964 31965
spec 24415 5 24416
spec 31966 17 31967
subst 31963 31958 31951 31968 31961
subst 31955 31958 31956 31962 31969
subst 31955 31956 31572 31957 31970
refl 31952
law 31972
subst 31954 31951 31572 31971 31973
* 11229 2139
spec 31678 2139 31679
* 70 2139
* 148 10992
= 31978 30332
refl 31977
law 31980
subst 31979 70 11229 20702 31981
= 1 31978
spec 31661 2139 31688
subst 31983 31977 31938 31984 31981
subst 31950 31977 31975 31982 31985
subst 31950 31975 31952 31976 31986
subst 31950 31952 31573 31974 31987
refl 31939
law 31989
subst 31949 31938 31573 31988 31990
subst 31942 31943 31588 31948 31991
+ 31924 1
* 112 31993
+ 31940 313
= 31994 31995
spec 9934 31920 9935
spec 31996 5 31997
subst 31937 31939 31588 31992 31998
refl 31934
law 32000
subst 31936 31929 31588 31999 32001
+ 1 31931
= 31932 32003
refl 31930
law 32005
subst 32004 70 11229 20702 32006
subst 31933 31934 31594 32002 32007
spec 9934 1 9935
spec 29765 31921 32009
subst 31928 31930 31594 32008 32010
subst 31928 31594 31575 31609 32011
= 31568 313
= 31567 1
+ 31921 1
+ 31925 5
= 32016 1
+ 31920 13
+ 31924 8
+ 5 31993
= 32019 32020
* 17 11013
+ 32022 8
+ 32022 1
+ 5 32024
= 32023 32025
all 32026
spec 34 31920 3632
spec 32027 1 32028
spec 32021 5 32029
+ 31920 8
+ 31924 18
= 32032 31993
refl 32031
law 32034
subst 32033 8 13 29940 32035
+ 31925 1
+ 31924 25
= 32037 32038
+ 32022 5
+ 32040 1
= 32041 32023
all 32042
spec 23 31920 3632
spec 32043 5 32044
spec 32039 1 32045
subst 32017 32031 32018 32036 32046
subst 32017 32018 31922 32030 32047
= 31567 13
= 31566 1
* 5 31582
* 17 31585
= 32052 1
+ 5 31920
spec 18360 31920 18361
* 5 11229
+ 29750 32056
* 17 1921
+ 9909 32058
= 32059 1
+ 5 32056
+ 17 32058
= 32062 25
= 32058 1
* 64 17
spec 30626 17 30627
* 59 17
* 69 112
= 32068 1209
refl 32067
law 32070
subst 32069 59 64 31654 32071
= 1 32068
spec 84 17 31664
subst 32073 32067 32056 32074 32071
subst 32064 32067 32065 32072 32075
subst 32064 32065 31920 32066 32076
refl 32061
law 32078
subst 32063 32056 31920 32077 32079
+ 1 32058
= 32059 32081
refl 32057
law 32083
subst 32082 29750 5 24746 32084
subst 32060 32061 32054 32080 32085
spec 29781 11229 29782
subst 32053 32057 32054 32086 32087
subst 32053 32054 31921 32055 32088
= 31566 70
refl 649
law 32091
subst 32090 648 31582 31796 32092
subst 32050 32051 31921 32089 32093
refl 650
law 32095
subst 32049 649 31921 32094 32096
subst 32014 32015 31922 32048 32097
refl 651
law 32099
subst 32013 650 31922 32098 32100
subst 31919 31923 31575 32012 32101
refl 652
law 32103
subst 31918 651 31575 32102 32104
subst 31570 31900 31837 31917 32105
subst 31570 31837 31576 31899 32106
subst 31570 31576 654 31836 32107
gen 32108
gen 32109
gen 32110
mp 658 31564 32111
intro 32112
* 26849 5
* 27461 1
s 32115
= 32114 32116
imp 32117 89
all 32118
imp 32119 89
imp 32120 89
all 32121
imp 32122 89
= 58 359
imp 32124 89
all 32125
spec 28213 193 3632
spec 229 1 3632
mp 229 32127 32128
imp 848 186
imp 16432 32130
spec 14590 17 14591
spec 32131 112 32132
+ 193 5
= 32134 17
spec 251 5 3632
+ 6 17
= 32137 1
+ 51 13
+ 168 5
= 1 32140
= 32140 1
+ 18336 5
= 32143 1
+ 51 18
= 32145 219
refl 10432
law 32147
subst 32146 8 13 29940 32148
+ 18336 1
+ 51 25
= 32150 32151
spec 10774 5 10775
spec 32152 1 32153
subst 32144 10432 32139 32149 32154
= 32140 13
refl 7
law 32157
subst 32156 6 8647 18378 32158
subst 32142 10772 32139 32155 32159
subst 32141 7 32139 32160 32158
+ 219 5
spec 10773 5 10776
= 32137 42
refl 32134
law 32165
subst 32164 193 219 10851 32166
subst 32138 32162 32139 32163 32167
subst 32138 32139 7 32161 32168
subst 32138 7 17 3632 32169
mp 32135 32136 32170
intro 32171
mp 253 32133 32172
mp 17335 32173 3632
mp 278 32129 32174
* 28350 5
s 31487
= 32176 32177
imp 32178 89
all 32179
imp 32180 89
imp 32181 89
all 32182
imp 32183 89
* 26849 1
* 26848 26848
* 26848 32186
s 32187
= 32185 32188
imp 32189 89
all 32190
= 219 26848
imp 32192 89
all 32193
imp 32194 89
spec 598 626 3632
= 219 365
imp 32197 89
all 32198
imp 32199 89
imp 223 32200
imp 29292 32201
spec 528 168 3632
spec 32202 359 32203
mp 20042 32204 29322
mp 1451 32205 3632
mp 32195 32196 32206
* 360 902
s 32208
* 32209 5
s 31472
= 32210 32211
imp 32212 89
all 32213
imp 32214 89
imp 32215 89
all 32216
imp 32217 89
* 357 17
* 357 28349
* 32219 32220
+ 32221 5
* 28350 32222
= 32223 32177
imp 32224 89
all 32225
imp 32226 89
* 231 26848
* 17642 32228
+ 32229 1
spec 32216 32230 3632
* 26849 32230
* 27461 32229
s 32233
= 32232 32234
spec 32225 32229 3632
= 32223 1
* 26849 32229
+ 32238 32185
* 28350 32221
+ 32240 32176
= 32241 1
+ 32238 32188
* 28349 28349
* 28349 32244
s 32245
+ 32240 32246
= 32247 1
* 751 32229
s 32249
+ 32238 32250
* 27399 32221
s 32252
+ 32240 32253
= 32254 1
+ 26849 751
* 32256 32229
s 32257
+ 28350 27399
* 32259 32221
s 32260
* 1 32221
s 32262
= 32261 32263
= 1 27490
= 27490 1
+ 231 168
* 32267 750
s 32268
+ 357 231
* 32270 757
s 32271
= 32272 1
+ 26848 751
s 32274
= 1 32259
+ 28350 1
+ 28349 1
s 32278
= 32277 32279
spec 11 26848 3632
spec 32280 751 32281
refl 32256
law 32283
subst 32276 32256 32275 32282 32284
= 32272 193
* 32270 1
+ 368 236
= 32287 32288
+ 360 5
* 32290 1
+ 28928 59
= 32291 32292
all 32293
spec 80 231 3632
spec 32294 168 32295
spec 32289 750 32296
refl 32269
law 32298
subst 32286 32268 32274 32297 32299
subst 32273 32275 32256 32285 32300
s 8656
= 27490 32302
+ 231 17
s 32304
= 1 32270
addS 231 17
law 32307
refl 32267
law 32309
subst 32306 32267 32305 32308 32310
= 360 193
+ 357 112
= 1 32313
refl 32304
law 32315
subst 32314 32304 127 3632 32316
refl 357
law 32318
subst 32312 127 32304 32317 32319
subst 29913 32305 32267 32311 32320
refl 27461
law 32322
subst 32303 357 32267 32321 32323
subst 32266 32269 32256 32301 32324
subst 32265 27461 32256 32325 32323
refl 32258
law 32327
subst 32264 32256 27461 32326 32328
+ 32238 32249
s 32330
+ 32240 32252
s 32332
= 32333 193
= 1 32260
* 32259 1
* 28350 1
* 27399 1
+ 32337 32338
= 32336 32339
+ 32209 5
* 32341 1
* 32209 1
+ 32343 59
= 32342 32344
all 32345
spec 80 26849 3632
spec 32346 751 32347
spec 32340 32229 32348
refl 32257
law 32350
subst 32335 32257 32330 32349 32351
refl 32331
law 32353
subst 32334 32330 32257 32352 32354
addS 32238 32249
law 32356
subst 32255 32331 32258 32355 32357
subst 32255 32258 32234 32329 32358
+ 32240 193
= 32247 32360
= 1 32252
= 32252 1
* 168 17642
* 750 32228
* 32364 32365
* 757 32220
* 1 32367
= 32368 32245
* 231 32219
= 1 32370
= 32370 1
* 168 5
* 231 32373
* 231 17
* 357 32375
= 32376 368
refl 32374
law 32378
subst 32377 32373 750 3632 32379
+ 31924 1921
+ 2139 32381
+ 5 32382
= 1 32376
= 32376 1
+ 5 2139
* 10423 32386
* 10426 30336
= 32388 1
+ 32386 32381
+ 30336 1
+ 17 11010
= 32391 32392
spec 29664 2139 29665
spec 32393 32381 32394
* 51 32386
* 112 32386
+ 32396 32397
* 51 30336
* 127 30336
+ 32399 32400
= 32401 1
+ 32386 32397
+ 30336 32400
= 32404 32391
= 32400 1
+ 1921 31924
= 24458 24387
spec 15 1921 3632
spec 32408 31924 32409
* 112 2139
+ 148 32411
* 127 10992
+ 146 32413
= 32414 1
+ 1921 32411
+ 24386 32413
= 32417 24458
= 32413 1
* 5 279
* 17 385
= 32421 70
refl 32420
law 32423
subst 32422 279 10992 30696 32424
* 1921 17
* 24386 1
* 17 9931
= 32427 32428
spec 31662 112 31663
spec 32429 17 32430
* 148 17
* 146 112
= 32433 1209
refl 32432
law 32435
subst 32434 148 1921 31023 32436
= 1 32433
* 146 1
* 127 70
= 32439 32440
spec 24944 5 24945
spec 32441 17 32442
subst 32438 32432 32411 32443 32436
subst 32419 32432 32426 32437 32444
subst 32419 32426 32420 32431 32445
subst 32419 32420 31924 32425 32446
refl 32416
law 32448
subst 32418 32411 31924 32447 32449
+ 1 32413
= 32414 32451
refl 32412
law 32453
subst 32452 148 1921 31023 32454
subst 32415 32416 32407 32450 32455
* 127 25
+ 146 9931
= 32457 32458
* 359 8
+ 17085 19118
= 32460 32461
all 32462
spec 74 112 3632
spec 32463 5 32464
spec 32459 2139 32465
subst 32406 32412 32407 32456 32466
subst 32406 32407 32381 32410 32467
refl 32403
law 32469
subst 32405 32397 32381 32468 32470
+ 1 32400
= 32401 32472
= 32399 1
+ 452 11082
+ 9880 11084
= 32476 1
+ 5 11082
+ 17 11084
= 32479 25
refl 32478
law 32481
subst 32480 11082 2139 11090 32482
= 32476 11094
refl 32475
law 32485
subst 32484 452 5 14119 32486
subst 32477 32478 32386 32483 32487
spec 31085 2139 31086
subst 32474 32475 32386 32488 32489
refl 32398
law 32491
subst 32473 32396 32386 32490 32492
subst 32402 32403 32390 32471 32493
spec 31174 32386 31175
subst 32389 32398 32390 32494 32495
subst 32389 32390 32383 32395 32496
* 10423 32373
* 10426 32375
= 32499 31172
= 32375 1
* 18336 5
* 10423 17
= 32503 1
+ 452 69
+ 9880 279
= 32506 1
+ 5 69
+ 17 279
= 32509 25
refl 32508
law 32511
subst 32510 69 2139 11127 32512
= 32506 11211
refl 32505
law 32515
subst 32514 452 5 14119 32516
subst 32507 32508 32386 32513 32517
= 31154 31157
spec 8651 17 8652
spec 32519 5 32520
subst 32504 32505 32386 32518 32521
= 32375 11229
refl 32373
law 32524
subst 32523 168 18336 25031 32525
subst 32501 32502 32386 32522 32526
refl 32498
law 32528
subst 32500 32373 32386 32527 32529
* 1 32375
= 32376 32531
subst 32532 231 10423 10482 32379
subst 32385 32498 32387 32530 32533
subst 32385 32387 32383 32497 32534
subst 32384 32374 32383 32535 32379
+ 5 1921
* 18336 32537
+ 17 24386
* 10423 32539
= 32540 1
+ 2139 31924
+ 32537 32542
+ 10992 32022
+ 32539 32544
= 32545 1
+ 1921 32542
+ 5 32547
+ 24386 32544
+ 17 32549
= 32550 25
= 32549 1
+ 2139 32407
+ 24386 32022
+ 10992 32554
= 32555 11010
refl 32553
law 32557
subst 32556 32407 32381 32410 32558
+ 24386 11010
+ 10992 24458
= 32560 32561
+ 1009 8
+ 5 24459
= 32563 32564
all 32565
spec 34 1921 3632
spec 32566 2139 32567
spec 32562 31924 32568
subst 32552 32553 32382 32559 32569
refl 32548
law 32571
subst 32551 32547 32382 32570 32572
+ 32539 1
+ 17 24458
= 32574 32575
spec 29664 1921 29665
spec 32576 32542 32577
subst 32546 32548 32383 32573 32578
* 51 32537
* 17 32537
+ 32580 32581
* 51 32539
* 112 32539
+ 32583 32584
= 32585 1
+ 32537 32581
+ 32539 32584
= 32588 32574
= 32584 1
+ 69 32058
* 112 24386
+ 279 32592
= 32593 1
+ 2139 32058
+ 10992 32592
= 32596 11010
= 32592 1
* 2139 112
spec 31697 112 31698
* 279 127
= 32601 23757
refl 32068
law 32603
subst 32602 69 2139 11127 32604
= 1 32601
spec 31966 112 31967
subst 32606 32068 32058 32607 32604
subst 32598 32068 32599 32605 32608
subst 32598 32599 31924 32600 32609
refl 32595
law 32611
subst 32597 32058 31924 32610 32612
+ 1 32592
= 32593 32614
refl 32591
law 32616
subst 32615 69 2139 11127 32617
subst 32594 32595 32542 32613 32618
* 112 25
+ 279 313
= 32620 32621
spec 9934 5 9935
spec 32622 1921 32623
subst 32590 32591 32542 32619 32624
refl 32587
law 32626
subst 32589 32581 32542 32625 32627
+ 1 32584
= 32585 32629
= 32583 1
+ 452 31733
* 51 24386
+ 9880 32633
= 32634 1
+ 5 31733
+ 17 32633
= 32637 25
spec 56 1921 3632
refl 32636
law 32640
subst 32638 31733 1921 32639 32641
+ 1 32633
= 32634 32643
refl 32632
law 32645
subst 32644 452 5 14119 32646
subst 32635 32636 32537 32642 32647
spec 31085 1921 31086
subst 32631 32632 32537 32648 32649
refl 32582
law 32651
subst 32630 32580 32537 32650 32652
subst 32586 32587 32543 32628 32653
spec 32519 32537 32520
subst 32541 32582 32543 32654 32655
subst 32541 32543 32383 32579 32656
* 18336 17642
* 10423 32219
= 32659 31154
= 32219 1
* 10423 5
* 10426 17
= 32663 1
+ 452 148
+ 9880 146
= 32666 1
+ 5 148
+ 17 146
= 32669 25
refl 32668
law 32671
subst 32670 148 1921 31023 32672
+ 1 146
= 32666 32674
refl 32665
law 32676
subst 32675 452 5 14119 32677
subst 32667 32668 32537 32673 32678
spec 31174 5 31175
subst 32664 32665 32537 32679 32680
= 32219 11229
refl 17642
law 32683
subst 32682 231 10423 10482 32684
subst 32661 32662 32537 32681 32685
refl 32658
law 32687
subst 32660 17642 32537 32686 32688
* 1 32219
= 32370 32690
refl 32364
law 32692
subst 32691 168 18336 25031 32693
subst 32372 32658 32538 32689 32694
subst 32372 32538 32383 32657 32695
subst 32372 32383 32374 32536 32696
subst 32372 32374 26848 32380 32697
subst 32371 32364 26848 32698 32693
* 28349 1
= 32700 32245
= 1 32367
= 32367 1
* 750 231
* 32704 26848
* 757 357
* 32706 28349
* 1 28349
= 32707 32708
= 8701 8656
spec 66 750 3632
spec 32710 231 32711
refl 32705
law 32713
subst 32709 32704 26848 32712 32714
= 1 32707
* 32706 1
* 757 368
= 32717 32718
* 8705 1
* 902 59
= 32720 32721
all 32722
spec 86 750 3632
spec 32723 231 32724
spec 32719 26848 32725
subst 32716 32705 32365 32726 32714
subst 32703 32705 32186 32715 32727
refl 32365
law 32729
subst 32702 32365 32186 32728 32730
refl 32187
law 32732
subst 32701 32186 32365 32731 32733
subst 32369 26848 32364 32699 32734
* 32219 1
* 27399 32736
* 32370 8701
= 32737 32738
* 27445 59
* 365 8706
= 32740 32741
all 32742
* 25525 59
* 1182 70
= 32744 32745
all 32746
all 32747
spec 605 168 3632
spec 32748 750 32749
spec 32743 17642 32750
spec 32739 32228 32751
subst 32363 32366 32187 32735 32752
refl 32249
law 32754
subst 32362 32249 32187 32753 32755
refl 32243
law 32757
subst 32361 32187 32249 32756 32758
subst 32248 32251 32234 32359 32759
+ 32240 1
= 32241 32761
refl 32239
law 32763
subst 32762 32185 32188 3632 32764
subst 32242 32243 32234 32760 32765
+ 32221 1
* 28350 32767
+ 32240 32337
= 32768 32769
* 32209 8
+ 32210 32343
= 32771 32772
all 32773
spec 74 26849 3632
spec 32774 32229 32775
spec 32770 1 32776
subst 32237 32239 32234 32766 32777
mp 32235 32236 32778
intro 32779
mp 32227 32231 32780
intro 32781
mp 32218 3632 32782
intro 32783
gen 32784
mp 32191 32207 32785
intro 32786
dne 32787
mp 32184 3632 32788
intro 32789
gen 32790
mp 32126 32175 32791
intro 32792
dne 32793
mp 32123 3632 32794
intro 32795
gen 32796
mp 335 3632 32797
intro 32798
dne 32799
intro 32800
intro 32801
intro 32802
intro 32803
gen 32804
gen 32805
gen 32806
gen 32807
mp 647 32113 32808
intro 32809
* 385 69
= 32811 1
* 112 83
* 112 69
* 127 32814
= 32815 1
* 112 30625
* 146 148
= 1 32818
spec 32441 70 32442
refl 601
law 32821
subst 32819 601 32817 32820 32822
= 32815 9931
= 32814 1
* 17 148
= 1 32826
= 32826 1
= 32826 70
refl 30625
law 32830
subst 32829 70 11229 20702 32831
subst 32828 32056 31920 32077 32832
subst 32827 30625 31920 32833 32831
* 17 64
= 32411 1
* 1 69
= 32420 59
refl 32837
law 32839
subst 32838 69 2139 11127 32840
* 11229 5
spec 31678 5 31679
* 70 5
= 32432 11229
refl 32844
law 32846
subst 32845 70 11229 20702 32847
= 1 32432
spec 31661 5 31688
subst 32849 32844 32835 32850 32847
subst 32836 32844 32842 32848 32851
subst 32836 32842 32837 32843 32852
subst 32836 32837 31920 32841 32853
= 32814 313
refl 83
law 32856
subst 32855 59 64 31654 32857
subst 32825 32835 31920 32854 32858
subst 32825 31920 30625 32834 32859
refl 32813
law 32861
subst 32824 83 30625 32860 32862
subst 32816 32817 601 32823 32863
spec 31003 59 31004
subst 32812 32813 601 32864 32865
gen 32866
gen 32867
gen 32868
gen 32869
mp 606 32810 32870
intro 32871
spec 224 1 3632
mp 223 32873 3632
* 168 1
* 17 31571
s 32876
= 32875 32877
imp 32878 89
all 32879
imp 32880 89
s 59
* 6 32882
= 32883 593
spec 32879 32882 3632
s 64
* 193 32886
* 1 1
* 1 32888
s 32889
= 32887 32890
* 6 5
s 32892
* 19909 32893
= 32894 1
+ 32888 32889
+ 32888 32896
+ 32888 32897
+ 1 32898
+ 1 32899
+ 1 32900
+ 51 32901
+ 51 32902
* 193 193
* 193 32904
s 32905
* 6 6
* 6 32907
s 32908
= 1 32909
= 32909 1
+ 32902 51
+ 591 592
+ 591 32913
+ 591 32914
+ 5 32915
+ 5 32916
+ 5 32917
+ 51 32918
+ 32919 51
= 32920 1
+ 32901 51
+ 51 32922
+ 32918 51
+ 51 32924
= 32925 219
= 32924 1
+ 51 32900
+ 1 32928
spec 10433 32900 10435
+ 32900 51
+ 1 32931
+ 32917 51
+ 5 32933
= 32934 8
= 32933 1
+ 51 32899
+ 1 32937
spec 10433 32899 10435
+ 32899 51
+ 1 32940
+ 32916 51
+ 5 32942
= 32943 8
= 32942 1
+ 51 32898
+ 1 32946
spec 10433 32898 10435
+ 32898 51
+ 1 32949
+ 32915 51
+ 5 32951
= 32952 8
= 32951 1
+ 51 32897
+ 32888 32955
+ 591 219
+ 591 1
+ 51 32958
= 32957 32959
+ 31571 8
+ 31571 1
+ 5 32962
= 32961 32963
all 32964
spec 34 32888 3632
spec 32965 51 32966
spec 32960 32897 32967
+ 32897 51
+ 32888 32969
+ 32914 51
+ 591 32971
= 32972 32958
= 32971 1
+ 51 32896
+ 32888 32975
spec 32960 32896 32967
+ 32896 51
+ 32888 32978
+ 32913 51
+ 591 32980
= 32981 32958
= 32980 1
+ 51 32889
+ 32888 32984
spec 32960 32889 32967
+ 32889 51
+ 32888 32987
+ 592 51
+ 591 32989
= 32990 32958
+ 592 1
+ 1 592
= 32992 32993
spec 15 32889 3632
spec 32994 51 32995
refl 32988
law 32997
subst 32991 32987 32984 32996 32998
+ 32913 1
+ 591 32992
= 33000 33001
+ 31571 5
+ 33003 1
= 33004 32961
all 33005
spec 23 32888 3632
spec 33006 32889 33007
spec 33002 51 33008
subst 32983 32988 32985 32999 33009
subst 32983 32985 32975 32986 33010
refl 32979
law 33012
subst 32982 32978 32975 33011 33013
+ 32914 1
+ 591 33000
= 33015 33016
spec 33006 32896 33007
spec 33017 51 33018
subst 32974 32979 32976 33014 33019
subst 32974 32976 32955 32977 33020
refl 32970
law 33022
subst 32973 32969 32955 33021 33023
+ 32915 1
+ 591 33015
= 33025 33026
spec 33006 32897 33007
spec 33027 51 33028
subst 32954 32970 32956 33024 33029
subst 32954 32956 32946 32968 33030
refl 32950
law 33032
subst 32953 32949 32946 33031 33033
+ 32916 1
+ 5 33025
= 33035 33036
spec 22 32898 10449
spec 33037 51 33038
subst 32945 32950 32947 33034 33039
subst 32945 32947 32937 32948 33040
refl 32941
law 33042
subst 32944 32940 32937 33041 33043
+ 32917 1
+ 5 33035
= 33045 33046
spec 22 32899 10449
spec 33047 51 33048
subst 32936 32941 32938 33044 33049
subst 32936 32938 32928 32939 33050
refl 32932
law 33052
subst 32935 32931 32928 33051 33053
+ 32918 1
+ 5 33045
= 33055 33056
spec 22 32900 10449
spec 33057 51 33058
subst 32927 32932 32929 33054 33059
subst 32927 32929 32902 32930 33060
refl 32923
law 33062
subst 32926 32922 32902 33061 33063
+ 32919 1
+ 51 33055
= 33065 33066
spec 10774 32901 10775
spec 33067 51 33068
subst 32921 32923 32903 33064 33069
s 32902
= 1 32920
+ 32902 0
s 33073
+ 32919 0
s 33075
= 33076 193
add0 32902
law 33078
refl 33074
law 33080
subst 33077 33073 32902 33079 33081
addS 32902 0
law 33083
subst 32921 33074 33071 33082 33084
refl 32912
law 33086
subst 33072 32912 33071 33085 33087
= 32909 193
= 32908 1
+ 1 32888
+ 1 33091
+ 51 33092
* 219 33093
+ 5 591
+ 5 33095
+ 51 33096
* 8647 33097
= 33098 1
+ 1 32897
+ 33093 33100
+ 5 32914
+ 33097 33102
= 33103 1
+ 33092 33100
+ 51 33105
+ 33096 33102
+ 51 33107
= 33108 219
= 33107 1
+ 33091 33100
+ 1 33111
+ 33095 33102
+ 5 33113
= 33114 8
= 33113 1
+ 32888 33100
+ 1 33117
+ 591 33102
+ 5 33119
= 33120 8
+ 591 8
+ 5 32958
= 33122 33123
spec 32965 1 32966
spec 33124 32897 33125
refl 33118
law 33127
subst 33121 33117 32899 33126 33128
+ 33095 1
= 33130 33123
spec 22 32888 10449
spec 33131 33100 33132
subst 33116 33118 32900 33129 33133
refl 33112
law 33135
subst 33115 33111 32900 33134 33136
+ 33096 1
+ 5 33130
= 33138 33139
spec 22 33091 10449
spec 33140 33100 33141
subst 33110 33112 32901 33137 33142
refl 33106
law 33144
subst 33109 33105 32901 33143 33145
+ 33097 1
+ 51 33138
= 33147 33148
spec 10774 33092 10775
spec 33149 33100 33150
subst 33104 33106 32902 33146 33151
* 51 33093
* 1 33093
+ 33153 33154
* 51 33097
* 5 33097
+ 33156 33157
= 33158 1
+ 33093 33154
+ 33097 33157
= 33161 33147
= 33157 1
* 1 33092
+ 52 33164
* 5 33096
+ 29750 33166
= 33167 1
+ 1 33164
+ 5 33166
= 33170 8
= 33166 1
* 1 33091
+ 32888 33173
* 5 33095
+ 591 33175
= 33176 32958
* 5 8
+ 591 59
= 33178 33179
spec 73 1 29802
spec 33180 32888 33181
refl 33174
law 33183
subst 33177 33173 32896 33182 33184
spec 33180 33091 33181
subst 33172 33174 32897 33185 33186
refl 33169
law 33188
subst 33171 33164 32897 33187 33189
+ 1 33166
= 33167 33191
refl 33165
law 33193
subst 33192 52 1 29810 33194
subst 33168 33169 33100 33190 33195
spec 29817 33092 29818
subst 33163 33165 33100 33196 33197
refl 33160
law 33199
subst 33162 33154 33100 33198 33200
+ 1 33157
= 33158 33202
= 33156 1
* 51 33092
+ 10788 33205
* 51 33096
+ 10788 33207
= 33208 1
+ 51 33205
+ 51 33207
= 33211 219
= 33207 1
* 51 33091
+ 55 33214
* 51 33095
+ 452 33216
= 33217 1
+ 1 33214
+ 5 33216
= 33220 8
= 33216 1
* 51 32888
+ 55 33223
* 51 591
+ 452 33225
= 33226 1
+ 1 33223
+ 5 33225
= 33229 8
spec 56 32888 3632
refl 33228
law 33232
subst 33230 33223 32888 33231 33233
+ 1 33225
= 33226 33235
refl 33224
law 33237
subst 33236 55 1 10496 33238
subst 33227 33228 33091 33234 33239
spec 10807 32888 11100
subst 33222 33224 33091 33240 33241
refl 33219
law 33243
subst 33221 33214 33091 33242 33244
+ 1 33216
= 33217 33246
refl 33215
law 33248
subst 33247 55 1 10496 33249
subst 33218 33219 33092 33245 33250
spec 10807 33091 11100
subst 33213 33215 33092 33251 33252
refl 33210
law 33254
subst 33212 33205 33092 33253 33255
+ 1 33207
= 33208 33257
refl 33206
law 33259
subst 33258 10788 51 10799 33260
subst 33209 33210 33093 33256 33261
spec 10804 33092 10810
subst 33204 33206 33093 33262 33263
refl 33155
law 33265
subst 33203 33153 33093 33264 33266
subst 33159 33160 33101 33201 33267
spec 8651 1 8652
spec 8650 33093 33269
subst 33099 33155 33101 33268 33270
subst 33099 33101 32902 33152 33271
* 219 32904
* 8647 32907
= 33274 8648
= 32907 1
* 219 219
* 8647 8647
= 33278 1
+ 219 33091
spec 10773 33091 10776
* 1 219
+ 10779 33282
* 5 8647
+ 10781 33284
= 33285 1
+ 219 33282
+ 8647 33284
= 33288 10772
= 33284 1
+ 52 32888
+ 29750 591
+ 1 591
= 33292 33293
refl 33291
law 33295
subst 33294 52 1 29810 33296
spec 29817 1 29818
subst 33290 33291 33091 33297 33298
refl 33287
law 33300
subst 33289 33282 33091 33299 33301
+ 1 33284
= 33285 33303
refl 33283
law 33305
subst 33304 10779 219 10812 33306
subst 33286 33287 33280 33302 33307
spec 8650 219 33269
subst 33279 33283 33280 33308 33309
subst 33279 33280 33093 33281 33310
* 219 193
* 8647 6
= 33313 8648
refl 33312
law 33315
subst 33314 193 219 10851 33316
= 32907 10855
refl 32904
law 33319
subst 33318 193 219 10851 33320
subst 33276 33312 33277 33317 33321
subst 33276 33277 33093 33311 33322
refl 33273
law 33324
subst 33275 32904 33093 33323 33325
* 1 32907
= 32908 33327
refl 32905
law 33329
subst 33328 193 219 10851 33330
subst 33090 33273 33094 33326 33331
subst 33090 33094 32902 33272 33332
refl 32906
law 33334
subst 33089 32905 32902 33333 33335
subst 32911 33071 32912 33088 33336
subst 32911 32912 32903 33070 33337
subst 32910 32906 32903 33338 33335
+ 51 33091
* 10866 33340
+ 51 33095
* 10868 33342
= 33343 1
+ 1 33100
+ 51 33345
+ 33340 33346
+ 5 33102
+ 51 33348
+ 33342 33349
= 33350 1
+ 33091 33346
+ 51 33352
+ 33095 33349
+ 51 33354
= 33355 219
= 33354 1
+ 32888 33346
+ 1 33358
+ 591 33349
+ 5 33360
= 33361 8
= 33360 1
+ 32888 33345
+ 51 33364
+ 591 33348
+ 51 33366
= 33367 219
= 33366 1
spec 33124 33100 33125
subst 33369 33118 32900 33129 33370
refl 33365
law 33372
subst 33368 33364 32900 33371 33373
spec 32960 33345 32967
subst 33363 33365 32928 33374 33375
refl 33359
law 33377
subst 33362 33358 32928 33376 33378
spec 33131 33346 33132
subst 33357 33359 32929 33379 33380
subst 33357 32929 32902 32930 33381
refl 33353
law 33383
subst 33356 33352 32902 33382 33384
+ 33342 1
+ 51 33130
= 33386 33387
spec 10774 33091 10775
spec 33388 33346 33389
subst 33351 33353 32903 33385 33390
* 51 33340
* 219 33340
+ 33392 33393
* 51 33342
* 8647 33342
+ 33395 33396
= 33397 1
+ 33340 33393
+ 33342 33396
= 33400 33386
= 33396 1
+ 1 32896
+ 33340 33403
+ 5 32913
+ 33342 33405
= 33406 1
+ 33091 33403
+ 51 33408
+ 33095 33405
+ 51 33410
= 33411 219
= 33410 1
+ 32888 33403
+ 1 33414
+ 591 33405
+ 5 33416
= 33417 8
spec 33124 32896 33125
refl 33415
law 33420
subst 33418 33414 33100 33419 33421
spec 33131 33403 33132
subst 33413 33415 33345 33422 33423
refl 33409
law 33425
subst 33412 33408 33345 33424 33426
spec 33388 33403 33389
subst 33407 33409 33346 33427 33428
* 1 33340
+ 33392 33430
* 5 33342
+ 33395 33432
= 33433 1
+ 33340 33430
+ 33342 33432
= 33436 33386
= 33432 1
+ 52 33173
+ 29750 33175
= 33440 1
+ 1 33173
+ 5 33175
= 33443 8
refl 33442
law 33445
subst 33444 33173 32896 33182 33446
+ 1 33175
= 33440 33448
refl 33439
law 33450
subst 33449 52 1 29810 33451
subst 33441 33442 33403 33447 33452
spec 29817 33091 29818
subst 33438 33439 33403 33453 33454
refl 33435
law 33456
subst 33437 33430 33403 33455 33457
+ 1 33432
= 33433 33459
= 33395 1
+ 10788 33214
+ 10788 33216
= 33463 1
+ 51 33214
+ 51 33216
= 33466 219
refl 33465
law 33468
subst 33467 33214 33091 33242 33469
= 33463 33246
refl 33462
law 33472
subst 33471 10788 51 10799 33473
subst 33464 33465 33340 33470 33474
spec 10804 33091 10810
subst 33461 33462 33340 33475 33476
refl 33431
law 33478
subst 33460 33392 33340 33477 33479
subst 33434 33435 33404 33458 33480
spec 8650 33340 33269
subst 33402 33431 33404 33481 33482
subst 33402 33404 33346 33429 33483
refl 33399
law 33485
subst 33401 33393 33346 33484 33486
+ 1 33396
= 33397 33488
refl 33394
law 33490
subst 33489 33392 33340 33477 33491
subst 33398 33399 33347 33487 33492
* 10868 1
+ 55 8648
= 33494 33495
spec 8651 219 8652
spec 33496 33340 33497
subst 33344 33394 33347 33493 33498
subst 33344 33347 32903 33391 33499
* 193 1
s 33501
* 10866 33502
* 10868 32893
= 33504 33494
= 32893 1
+ 33091 51
+ 33095 51
= 33508 1
+ 51 32888
+ 1 33510
spec 10433 32888 10435
+ 32888 51
+ 1 33513
+ 591 51
+ 5 33515
= 33516 8
= 32958 33293
spec 15 32888 3632
spec 33518 51 33519
refl 33514
law 33521
subst 33517 33513 33510 33520 33522
spec 33131 51 33132
subst 33509 33514 33511 33523 33524
subst 33509 33511 33340 33512 33525
s 33091
= 1 33508
+ 33091 0
s 33529
+ 33095 0
s 33531
= 33532 193
add0 33091
law 33534
refl 33530
law 33536
subst 33533 33529 33091 33535 33537
addS 33091 0
law 33539
subst 33509 33530 33527 33538 33540
refl 33507
law 33542
subst 33528 33507 33527 33541 33543
= 32893 193
= 32892 1
* 219 1
* 8647 5
= 33548 1
+ 55 32888
+ 452 591
= 33551 33293
refl 33550
law 33553
subst 33552 55 1 10496 33554
spec 8650 1 33269
subst 33549 33550 33091 33555 33556
= 32892 64
refl 33501
law 33559
subst 33558 193 219 10851 33560
subst 33546 33547 33091 33557 33561
refl 33502
law 33563
subst 33545 33501 33091 33562 33564
subst 33506 33527 33507 33544 33565
subst 33506 33507 33340 33526 33566
refl 33503
law 33568
subst 33505 33502 33340 33567 33569
* 1 32893
= 32894 33571
s 193
= 19909 1
+ 219 51
+ 8647 51
= 33576 1
spec 10773 51 10776
subst 33577 10879 10866 10884 33578
s 219
= 1 33576
+ 219 0
s 33582
+ 8647 0
s 33584
= 33585 193
add0 219
law 33587
refl 33583
law 33589
subst 33586 33582 219 33588 33590
addS 219 0
law 33592
subst 33577 33583 33580 33591 33593
refl 33575
law 33595
subst 33581 33575 33580 33594 33596
= 19909 193
refl 33573
law 33599
subst 33598 193 219 10851 33600
subst 33574 33580 33575 33597 33601
subst 33574 33575 10866 33579 33602
* 33573 33502
refl 33604
law 33605
subst 33572 33573 10866 33603 33606
subst 32895 33503 33341 33570 33607
subst 32895 33341 32903 33500 33608
subst 32895 32903 32906 33339 33609
subst 32891 193 5 19758 33610
mp 32884 32885 33611
intro 33612
mp 32881 3632 33613
intro 33614
gen 33615
mp 196 32874 33616
intro 33617
dne 33618
intro 33619
gen 33620
mp 599 32872 33621
intro 33622
imp 579 89
all 33624
= 28727 17
imp 33626 89
all 33627
imp 33628 89
imp 33629 89
imp 829 33630
imp 33631 89
imp 33632 89
all 33633
imp 33634 89
* 193 5
spec 248 33636 3632
spec 33635 17 33637
imp 837 89
all 33639
imp 33640 89
spec 33639 1 3632
imp 28734 837
* 627 1
+ 33644 5
= 33645 750
imp 33646 89
all 33647
imp 33648 89
imp 33649 89
imp 26581 33650
imp 33651 89
imp 33652 26590
all 33653
= 572 757
imp 33655 89
all 33656
imp 33657 89
imp 33658 89
imp 476 33659
imp 33660 89
= 757 478
imp 33662 89
all 33663
imp 33664 89
imp 33665 89
imp 476 33666
imp 33667 89
imp 33661 33668
all 33669
all 33670
spec 583 112 3632
spec 33671 17 33672
spec 33654 5 33673
spec 33643 1 33674
mp 579 33675 3632
mp 485 33642 33676
intro 33677
mp 33641 3632 33678
intro 33679
gen 33680
mp 33625 33638 33681
intro 33682
dne 33683
gen 33684
gen 33685
gen 33686
mp 590 33623 33687
intro 33688
mp 578 3632 28873
intro 33690
dne 33691
mp 476 3632 33692
mp 576 3632 3632
intro 33694
intro 33695
mp 578 3632 33696
intro 33697
dne 33698
spec 706 1 3632
= 1 28886
subst 33701 572 127 3632 28894
subst 9792 572 478 28895 33702
mp 479 33700 33703
intro 33704
mp 708 3632 33705
intro 33706
gen 33707
mp 575 33699 33708
intro 33709
dne 33710
mp 482 33693 33711
intro 33712
intro 33713
gen 33714
gen 33715
gen 33716
gen 33717
mp 584 33689 33718
intro 33719
imp 2095 556
imp 223 33721
all 33722
imp 33723 560
imp 33724 89
imp 33725 89
imp 223 33726
imp 33727 89
imp 33728 89
all 33729
imp 33730 89
imp 568 33731
all 33732
imp 2138 556
imp 223 33734
all 33735
imp 33736 200
imp 33737 89
imp 33738 89
imp 223 33739
imp 33740 89
imp 33741 89
all 33742
imp 33743 89
ind 568
= 59 168
imp 33746 89
all 33747
imp 33748 89
imp 2138 33749
imp 223 33750
all 33751
imp 102 89
imp 33752 33753
imp 33754 89
imp 33755 89
imp 229 33756
imp 33757 89
spec 33742 193 3632
mp 229 3632 32128
spec 17948 0 18634
mp 223 33761 3632
mp 2138 33762 3632
mp 2134 19885 33763
intro 33764
dne 33765
intro 33766
intro 33767
gen 33768
mp 33752 3632 33769
mp 102 33770 28709
intro 33771
mp 33755 33760 33772
intro 33773
mp 33758 33759 33774
intro 33775
mp 33744 33745 33776
imp 20048 556
imp 223 33778
all 33779
imp 33780 19785
imp 33781 89
imp 33782 89
imp 223 33783
imp 33784 89
imp 33785 89
all 33786
imp 33787 89
* 5 168
= 219 33789
imp 33790 89
all 33791
imp 33792 89
* 17 231
= 59 33794
imp 33795 89
all 33796
imp 33797 89
imp 2095 33798
imp 223 33799
all 33800
= 113 33789
imp 33802 89
all 33803
imp 33804 89
imp 33805 89
imp 33801 33806
imp 33807 89
imp 33808 89
imp 33793 33809
imp 33810 89
spec 33786 10855 3632
spec 527 6 23800
mp 223 33813 3632
mp 2091 33814 20082
mp 33793 3632 33815
= 1 168
imp 33817 89
= 70 112
imp 33819 89
all 33820
imp 33821 89
= 70 148
imp 33823 89
all 33824
imp 33825 89
imp 33822 33826
spec 540 1 3632
spec 539 5 33828
spec 33827 168 33829
imp 614 662
imp 223 33831
spec 33832 1 3632
mp 223 33833 3632
spec 216 17 31453
spec 209 168 31451
mp 2095 33836 3632
mp 33818 33837 3632
mp 235 33835 33838
mp 552 33834 33839
mp 556 33830 33840
mp 33798 3632 33841
intro 33842
= 64 33789
spec 33796 5 3632
= 11229 33794
subst 1748 1 168 3632 11612
* 1 231
= 236 33848
spec 66 168 3632
spec 33849 5 33850
subst 33846 168 1 33847 33851
mp 33844 33845 33852
intro 33853
mp 33798 3632 33854
intro 33855
mp 33818 33843 33856
intro 33857
dne 33858
intro 33859
intro 33860
gen 33861
mp 33801 3632 33862
= 8 33789
imp 33864 89
all 33865
imp 33866 89
spec 17213 1 17214
spec 17783 10855 33868
mp 121 33869 3632
spec 547 1 3632
spec 546 6 33871
mp 2091 33872 20082
mp 33867 33870 33873
mp 33805 33863 33874
intro 33875
mp 33808 33816 33876
intro 33877
mp 33811 33812 33878
intro 33879
intro 33880
mp 121 3632 3632
intro 33882
intro 33883
mp 561 3632 33884
intro 33885
dne 33886
mp 121 33881 33887
intro 33888
mp 559 3632 3632
intro 33890
intro 33891
mp 561 3632 33892
intro 33893
dne 33894
mp 559 33889 33895
intro 33896
mp 562 3632 3632
intro 33898
intro 33899
mp 564 3632 33900
intro 33901
dne 33902
mp 562 33897 33903
intro 33904
mp 564 3632 28047
intro 33906
dne 33907
mp 223 33905 33908
intro 33909
mp 565 33910 3632
mp 33788 3632 33911
intro 33912
gen 33913
mp 567 3632 33914
intro 33915
dne 33916
intro 33917
gen 33918
mp 33733 33777 33919
gen 33920
mp 570 33720 33921
intro 33922
+ 9909 1
= 33924 69
imp 33925 89
all 33926
imp 33927 89
= 25 9909
imp 33929 89
all 33930
imp 33931 89
= 113 9911
imp 33933 89
all 33934
imp 33935 89
= 17132 5
imp 33937 89
all 33938
imp 33939 89
imp 33940 121
imp 33936 33941
spec 17784 29750 17785
spec 33942 59 33943
= 5 29750
imp 402 121
spec 110 5 3632
spec 33946 29750 33947
= 1 9909
refl 29750
law 33950
subst 33949 29750 5 24746 33951
mp 33945 33948 33952
mp 33932 33944 33953
= 17132 148
imp 33955 89
all 33956
imp 33957 89
imp 223 33958
imp 18052 33959
all 18058
= 2244 112
imp 33962 89
all 33963
imp 33964 89
= 16577 148
imp 33966 89
all 33967
imp 33968 89
imp 108 33969
imp 33965 33970
all 33971
all 33972
spec 157 5 3632
spec 33973 5 33974
spec 33961 51 33975
spec 33960 1 33976
mp 28078 33977 28080
mp 223 33978 3632
mp 33928 33954 33979
intro 33980
gen 33981
gen 33982
mp 548 33923 33983
intro 33984
= 9931 279
imp 33986 89
all 33987
imp 33988 89
* 112 64
= 33990 69
spec 33987 64 3632
* 127 2139
= 33993 1
* 313 5
* 395 17
= 33996 11229
refl 33995
law 33998
subst 33997 313 17 3632 33999
= 1 33996
spec 24414 5 24946
subst 34001 33995 33990 34002 33999
subst 33994 33995 69 34000 34003
mp 33991 33992 34004
intro 34005
mp 33989 3632 34006
intro 34007
gen 34008
mp 532 3632 34009
intro 34010
dne 34011
intro 34012
gen 34013
gen 34014
gen 34015
mp 541 33985 34016
intro 34017
+ 10788 1
= 34019 69
imp 34020 89
all 34021
imp 34022 89
= 219 10788
imp 34024 89
all 34025
imp 34026 89
= 34019 5
imp 34028 89
all 34029
imp 34030 89
imp 34031 223
imp 34027 34032
spec 17949 10788 17950
spec 34033 59 34034
= 51 10788
= 51 1
imp 34037 223
spec 110 51 3632
spec 34038 10788 34039
= 1 10788
refl 10788
law 34042
subst 34041 10788 51 10799 34043
mp 34036 34040 34044
mp 34027 34035 34045
= 34019 148
imp 34047 89
all 34048
imp 34049 89
imp 223 34050
imp 274 34051
= 11911 395
imp 34053 89
all 34054
imp 34055 89
imp 108 34056
imp 610 34057
all 34058
spec 29317 5 29318
spec 34059 51 34060
spec 34052 1 34061
mp 301 34062 3632
mp 223 34063 3632
mp 34023 34046 34064
intro 34065
intro 34066
gen 34067
gen 34068
mp 529 34018 34069
intro 34070
= 51 459
imp 34072 89
all 34073
imp 34074 89
imp 34075 89
imp 457 34076
imp 34077 89
= 51 478
imp 34079 89
all 34080
imp 34081 89
imp 34082 89
imp 476 34083
imp 34084 89
s 1969
+ 34086 1
= 34087 491
imp 34088 89
all 34089
imp 34090 89
+ 496 1969
= 51 34092
imp 34093 89
all 34094
imp 34095 89
imp 34096 89
imp 34091 34097
imp 34098 89
imp 34085 34099
imp 470 34100
all 34101
all 34102
imp 34078 89
imp 34103 34104
imp 34105 89
imp 34106 89
imp 34078 34107
imp 34108 89
imp 34109 89
all 34110
imp 34111 89
spec 518 51 3632
s 10788
= 451 34114
imp 34115 89
all 34116
imp 34117 89
* 1 34114
+ 34119 51
= 51 34120
imp 34121 89
all 34122
imp 34123 89
imp 34124 89
imp 34118 34125
imp 34126 89
* 168 51
s 34128
= 7 34129
imp 34130 89
all 34131
imp 34132 89
* 1 34129
+ 34134 5
= 51 34135
imp 34136 89
all 34137
imp 34138 89
imp 34139 89
imp 34133 34140
imp 34141 89
s 1921
+ 34143 1
* 489 51
s 34145
= 34144 34146
imp 34147 89
all 34148
imp 34149 89
* 1 34146
+ 34151 1921
= 51 34152
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
imp 34150 34157
imp 34158 89
imp 34142 34159
imp 470 34160
all 34161
all 34162
imp 34127 89
imp 34163 34164
imp 34165 89
imp 34166 89
imp 34127 34167
imp 34168 89
spec 34110 51 3632
+ 450 0
= 34171 34114
spec 34116 0 3632
= 34171 1
= 1 34114
= 34114 1
= 34114 193
refl 34114
law 34178
subst 34177 10788 51 10799 34179
subst 34176 450 8622 8673 34180
subst 34175 34114 8622 34181 34179
+ 8622 0
add0 8622
law 34184
= 34171 10835
refl 34171
law 34187
subst 34186 450 8622 8673 34188
subst 34174 34183 8622 34185 34189
subst 34174 8622 34114 34182 34190
mp 34172 34173 34191
intro 34192
mp 34118 3632 34193
* 0 34114
+ 34195 51
= 51 34196
spec 34122 0 3632
= 1 34196
= 34196 1
= 34196 10829
= 34195 1
* 0 8622
spec 49 8622 3632
= 34195 48
refl 34195
law 34206
subst 34205 34114 8622 34181 34207
subst 34202 34203 0 34204 34208
refl 34196
law 34210
subst 34201 34195 0 34209 34211
subst 34200 19688 51 19689 34212
subst 34199 34196 51 34213 34211
mp 34197 34198 34214
intro 34215
mp 34124 34194 34216
intro 34217
mp 34127 3632 34218
mp 34163 3632 28142
mp 34127 34220 34218
intro 34221
mp 34166 34219 34222
intro 34223
mp 34169 34170 34224
intro 34225
mp 34112 34113 34226
intro 34227
gen 34228
mp 521 34071 34229
intro 34230
imp 325 89
all 34232
spec 5737 5 5738
spec 282 1 3632
imp 1328 2569
= 16445 359
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
imp 278 34241
imp 34242 89
imp 610 34243
imp 34244 89
imp 34236 34245
imp 34246 89
imp 34247 281
imp 1518 34248
= 16577 750
imp 34250 89
imp 15909 34251
imp 34252 89
imp 34253 89
all 34254
imp 34255 89
imp 2230 34256
imp 34257 89
imp 16575 34258
imp 34259 89
imp 1446 2566
= 23906 750
imp 34262 89
all 34263
imp 34264 89
imp 34265 89
imp 394 34266
imp 34267 89
imp 2230 34268
imp 34269 89
imp 34261 34270
imp 34271 89
imp 34272 397
imp 34260 34273
all 34274
imp 268 2563
= 314 757
imp 34277 89
all 34278
imp 34279 89
imp 34280 89
imp 253 34281
imp 34282 89
imp 274 34283
imp 34284 89
imp 34276 34285
imp 34286 89
imp 34287 18092
imp 3348 34288
all 34289
all 34290
spec 425 112 3632
spec 34291 17 34292
spec 34275 5 34293
spec 34249 1 34294
mp 291 34295 3632
mp 325 34296 3632
mp 255 34235 34297
intro 34298
mp 18015 3632 34299
intro 34300
gen 34301
mp 34233 34234 34302
intro 34303
dne 34304
intro 34305
gen 34306
gen 34307
gen 34308
mp 449 34231 34309
intro 34310
+ 32219 1
= 34312 148
imp 34313 89
all 34314
imp 34315 89
= 432 32219
imp 34317 89
all 34318
imp 34319 89
= 1291 27751
imp 34321 89
all 34322
imp 34323 89
+ 27751 1
= 34325 5
imp 34326 89
all 34327
imp 34328 89
= 1291 5
imp 34330 89
all 34331
imp 34332 89
imp 34329 34333
imp 34324 34334
= 24847 17
imp 34336 89
all 34337
imp 34338 89
= 24847 5
imp 34340 89
all 34341
imp 34342 89
imp 108 34343
imp 34339 34344
all 34345
spec 125 31565 3632
spec 34346 17642 34347
spec 34335 70 34348
+ 146 51
+ 34350 1
= 34351 32219
imp 34352 89
all 34353
imp 34354 89
= 432 34350
imp 34356 89
all 34357
imp 34358 89
+ 1289 51
= 1291 34360
imp 34361 89
all 34362
imp 34363 89
+ 34360 1
= 34365 5
imp 34366 89
all 34367
imp 34368 89
imp 34369 34333
imp 34364 34370
+ 148 51
spec 34346 34372 34347
spec 34371 17642 34373
= 31565 34372
= 431 1
imp 34376 34333
spec 110 31565 3632
spec 34377 34372 34378
= 1 34350
= 34350 1
spec 32408 51 32409
= 34350 10829
refl 34372
law 34384
subst 34383 148 1921 31023 34385
subst 34381 31772 31585 34382 34386
subst 34380 34372 31585 34387 34385
+ 24386 51
= 1 34389
= 34389 1
+ 24386 0
s 34392
= 34393 193
add0 1921
law 34395
refl 31778
law 34397
subst 34394 31777 1921 34396 34398
addS 1921 0
law 34400
subst 34391 31778 34143 34399 34401
refl 31772
law 34403
subst 34390 31772 34143 34402 34404
= 431 193
refl 31565
law 34407
subst 34406 148 1921 31023 34408
subst 34376 34143 31772 34405 34409
subst 34376 31772 31585 34382 34410
subst 34376 31585 34372 34388 34411
mp 34375 34379 34412
mp 34359 34374 34413
+ 146 17
+ 34415 1
= 34416 32219
imp 34417 89
all 34418
imp 34419 89
= 34351 34415
imp 34421 89
all 34422
imp 34423 89
+ 1289 112
= 34365 34425
imp 34426 89
all 34427
imp 34428 89
+ 34425 1
= 34430 5
imp 34431 89
all 34432
imp 34433 89
imp 34434 34369
imp 34429 34435
+ 23554 51
+ 34437 1
= 34438 17
imp 34439 89
all 34440
imp 34441 89
= 34438 5
imp 34443 89
all 34444
imp 34445 89
imp 108 34446
imp 34442 34447
all 34448
+ 148 5
spec 125 34372 3632
spec 34449 34450 34451
spec 34436 17642 34452
= 147 146
imp 34454 89
all 34455
imp 34456 89
= 18034 1289
imp 34458 89
all 34459
imp 34460 89
= 34365 24343
imp 34462 89
all 34463
imp 34464 89
imp 223 34465
imp 34461 34466
+ 23554 1
= 34468 23554
imp 34469 89
all 34470
imp 34471 89
+ 23554 17
+ 34473 1
+ 23554 5
= 34474 34475
imp 34476 89
all 34477
imp 34478 89
imp 108 34479
imp 34472 34480
all 34481
= 2788 112
imp 34483 89
all 34484
imp 34485 89
+ 2787 17
+ 34487 1
= 34488 135
imp 34489 89
all 34490
imp 34491 89
imp 108 34492
imp 34486 34493
all 34494
all 34495
spec 144 148 3632
spec 34496 148 34497
spec 34482 51 34498
spec 34467 5 34499
spec 92 148 3632
mp 34457 34500 34501
mp 301 34502 3632
mp 34424 34453 34503
= 34450 17642
= 34415 1
imp 34506 34434
spec 110 34450 3632
spec 34507 17642 34508
= 1 32219
subst 34510 17642 32537 32686 32684
+ 1921 5
spec 32408 5 32409
= 34415 42
refl 34450
law 34515
subst 34514 148 1921 31023 34516
subst 34506 34512 32537 34513 34517
subst 34506 32537 17642 34511 34518
mp 34505 34509 34519
mp 34420 34504 34520
mp 34355 34414 34521
mp 34320 34349 34522
= 34325 395
imp 34524 89
all 34525
imp 34526 89
imp 121 34527
imp 18481 34528
* 1001 17
+ 34530 1
= 34531 17085
imp 34532 89
all 34533
imp 34534 89
imp 108 34535
imp 18491 34536
all 34537
* 3167 17
+ 34539 1
= 34540 148
imp 34541 89
all 34542
imp 34543 89
imp 108 34544
imp 18504 34545
all 34546
all 34547
spec 157 231 3632
spec 34548 17 34549
spec 34538 5 34550
spec 34529 1 34551
mp 430 34552 3632
mp 108 34553 3632
mp 34316 34523 34554
intro 34555
intro 34556
intro 34557
gen 34558
gen 34559
gen 34560
gen 34561
mp 443 34311 34562
intro 34563
imp 34247 284
imp 1518 34565
imp 610 34566
imp 34272 400
imp 34260 34568
imp 2230 34569
all 34570
imp 34287 18095
imp 3348 34572
imp 274 34573
all 34574
all 34575
spec 419 112 3632
spec 34576 17 34577
spec 34571 5 34578
spec 34567 1 34579
mp 274 34580 11673
mp 291 34581 3632
mp 325 34582 3632
mp 257 34583 18392
intro 34584
dne 34585
mp 255 3632 34586
intro 34587
spec 3 1 3632
= 279 1
* 0 5
spec 49 5 3632
= 279 11229
refl 69
law 34594
subst 34593 17 0 3632 34595
subst 34590 34591 0 34592 34596
subst 11124 69 0 34597 11129
subst 11118 2 1 34589 34598
subst 11118 1 112 26442 34599
mp 255 3632 34600
intro 34601
mp 11576 34588 34602
intro 34603
dne 34604
intro 34605
intro 34606
gen 34607
gen 34608
gen 34609
gen 34610
mp 426 34564 34611
intro 34612
mp 274 26110 3632
= 687 127
imp 34615 89
imp 16432 34616
imp 34617 89
= 15910 750
imp 34619 89
imp 15909 34620
imp 34621 89
imp 15850 89
imp 1766 34623
imp 23546 26344
imp 26127 34625
spec 26155 1 26205
spec 34626 17 34627
mp 26118 34628 3632
mp 26297 34629 3632
mp 15850 3632 3632
intro 34631
intro 34632
mp 34624 34630 34633
intro 34634
dne 34635
subst 34622 5 17 34636 3632
intro 34637
mp 26297 34638 26361
mp 390 3632 34639
intro 34640
gen 34641
mp 26291 3632 34642
intro 34643
dne 34644
intro 34645
mp 26292 34646 26375
intro 34647
mp 16432 34648 26383
intro 34649
mp 610 26395 3632
mp 26295 34650 34651
intro 34652
mp 281 34653 26234
intro 34654
mp 278 34655 26242
intro 34656
mp 284 34657 3632
mp 34618 3632 34658
intro 34659
gen 34660
mp 286 34614 34661
intro 34662
dne 34663
intro 34664
intro 34665
intro 34666
gen 34667
gen 34668
gen 34669
gen 34670
mp 420 34613 34671
intro 34672
= 359 193
imp 34674 89
all 34675
spec 224 127 3632
imp 2325 223
imp 29292 34678
spec 17949 168 17950
spec 34679 127 34680
imp 97 229
spec 175 0 3632
spec 34682 17 34683
mp 11660 34684 11666
mp 20042 34681 34685
intro 26359
intro 34687
mp 389 3632 34688
intro 34689
dne 34690
mp 384 34686 34691
mp 2230 34677 34692
imp 401 89
imp 9680 34694
imp 34695 89
* 193 127
+ 34697 112
= 34698 750
imp 34699 89
imp 7536 34700
imp 34701 89
* 193 17
+ 34703 5
= 34704 750
imp 34705 89
imp 173 34706
imp 34707 89
imp 16600 9792
imp 17204 34709
spec 214 127 3632
spec 34710 17 34711
= 380 168
imp 34713 89
all 34714
imp 34715 89
+ 31229 17
= 34717 757
+ 58 127
= 34719 757
imp 34720 614
imp 34718 34721
imp 34716 34722
= 358 231
imp 34724 89
all 34725
imp 34726 89
+ 32373 112
= 34728 902
+ 32875 359
= 34730 902
imp 34731 204
imp 34729 34732
imp 34727 34733
all 34734
= 1589 357
imp 34736 89
all 34737
imp 34738 89
+ 17642 127
= 34740 935
= 800 935
imp 34742 204
imp 34741 34743
imp 34739 34744
all 34745
all 34746
= 366 1469
= 369 1469
imp 34749 204
imp 34748 34750
imp 364 34751
all 34752
all 34753
all 34754
all 34755
spec 378 750 3632
spec 34756 1 34757
spec 28997 5 34758
spec 34747 112 34759
spec 34735 17 34760
spec 34723 127 34761
mp 173 34762 3632
mp 34705 34763 3632
mp 34699 34764 3632
mp 33965 34712 34765
= 1589 168
imp 34767 89
all 34768
imp 34769 89
+ 29139 127
= 34771 757
+ 58 17
= 34773 757
imp 34774 16600
imp 34772 34775
imp 34770 34776
= 1477 231
imp 34778 89
all 34779
imp 34780 89
+ 32373 359
= 34782 902
+ 32875 112
= 34784 902
imp 34785 204
imp 34783 34786
imp 34781 34787
all 34788
= 15880 357
imp 34790 89
all 34791
imp 34792 89
+ 17642 750
= 34794 935
imp 34795 34743
imp 34793 34796
all 34797
all 34798
spec 28997 112 34758
spec 34799 5 34800
spec 34789 127 34801
spec 34777 17 34802
mp 7536 34803 3632
mp 34699 34804 3632
mp 34705 34805 3632
mp 17153 34766 34806
mp 9680 3632 34807
+ 34697 5
= 34698 34809
= 10459 42
imp 34811 9680
spec 28922 5 28923
spec 34812 34697 34813
= 34771 1
= 34717 34773
subst 2566 127 17 34807 17271
refl 34704
law 34818
subst 34816 17 127 34817 34819
= 1 34717
subst 34821 34704 750 3632 34819
subst 21040 34704 34809 34820 34822
subst 34815 750 34809 34823 3632
mp 34810 34814 34824
mp 401 34808 34825
intro 34826
intro 34827
mp 34705 3632 3632
intro 34829
intro 34830
mp 34707 3632 34831
intro 34832
dne 34833
mp 34705 34828 34834
intro 34835
mp 173 3632 3632
intro 34837
intro 34838
mp 34707 3632 34839
intro 34840
dne 34841
mp 173 34836 34842
intro 34843
+ 1209 17
= 34845 757
imp 34846 89
imp 14587 34847
imp 34848 89
subst 34849 359 193 3632 3632
mp 34708 34844 34850
intro 34851
mp 34699 3632 3632
intro 34853
intro 34854
mp 34701 3632 34855
intro 34856
dne 34857
mp 34699 34852 34858
intro 34859
mp 7536 3632 3632
intro 34861
intro 34862
mp 34701 3632 34863
intro 34864
dne 34865
mp 7536 34860 34866
intro 34867
+ 18685 127
= 34869 757
imp 34870 89
imp 10657 34871
imp 34872 89
subst 34873 359 193 3632 3632
mp 34702 34868 34874
mp 34696 3632 34875
intro 34876
gen 34877
mp 34676 34693 34878
intro 34879
dne 34880
intro 34881
intro 34882
gen 34883
gen 34884
gen 34885
gen 34886
gen 34887
gen 34888
mp 413 34673 34889
intro 34890
s 28926
+ 34892 1
= 34893 28926
imp 34894 89
all 34895
imp 34896 89
spec 181 366 3632
+ 28941 1
= 34899 28926
imp 34900 89
all 34901
imp 34902 89
= 34893 28941
imp 34904 89
all 34905
imp 34906 89
+ 25878 359
s 34908
+ 34909 1
+ 34530 127
= 34910 34911
imp 34912 89
all 34913
imp 34914 89
+ 34911 1
= 34916 5
imp 34917 89
all 34918
imp 34919 89
= 34910 5
imp 34921 89
all 34922
imp 34923 89
imp 34920 34924
imp 34915 34925
* 3167 127
+ 34927 750
s 34928
+ 34929 1
= 34930 17
imp 34931 89
all 34932
imp 34933 89
= 34930 5
imp 34935 89
all 34936
imp 34937 89
imp 108 34938
imp 34934 34939
all 34940
s 366
spec 125 34942 3632
spec 34941 369 34943
spec 34926 366 34944
+ 25525 360
+ 34946 1
= 34947 28941
imp 34948 89
all 34949
imp 34950 89
= 34893 34946
imp 34952 89
all 34953
imp 34954 89
+ 25878 1001
= 34910 34956
imp 34957 89
all 34958
imp 34959 89
+ 34956 1
= 34961 5
imp 34962 89
all 34963
imp 34964 89
imp 34965 34924
imp 34960 34966
+ 365 357
spec 34941 34968 34943
spec 34967 369 34969
+ 25525 357
+ 34971 1
= 34972 34946
imp 34973 89
all 34974
imp 34975 89
= 34893 34971
imp 34977 89
all 34978
imp 34979 89
+ 25878 360
= 34910 34981
imp 34982 89
all 34983
imp 34984 89
+ 34981 1
= 34986 5
imp 34987 89
all 34988
imp 34989 89
imp 34990 34924
imp 34985 34991
+ 365 231
spec 34941 34993 34943
spec 34992 34968 34994
= 34942 34993
= 34892 1
imp 34997 34924
spec 110 34942 3632
spec 34998 34993 34999
= 1 34971
addS 365 112
law 35002
refl 34993
law 35004
subst 35001 34993 34942 35003 35005
mp 34996 35000 35006
mp 34980 34995 35007
+ 25525 1
= 35009 25525
imp 35010 89
all 35011
imp 35012 89
+ 25878 1
= 35014 25878
imp 35015 89
all 35016
imp 35017 89
+ 25878 5
= 34986 35019
imp 35020 89
all 35021
imp 35022 89
imp 10657 35023
imp 35018 35024
+ 34927 1
= 35026 34927
imp 35027 89
all 35028
imp 35029 89
+ 34927 17
+ 35031 1
+ 34927 5
= 35032 35033
imp 35034 89
all 35035
imp 35036 89
imp 108 35037
imp 35030 35038
all 35039
+ 27239 1
= 35041 112
imp 35042 89
all 35043
imp 35044 89
+ 27239 17
+ 35046 1
= 35047 135
imp 35048 89
all 35049
imp 35050 89
imp 108 35051
imp 35045 35052
all 35053
all 35054
spec 144 365 3632
spec 35055 365 35056
spec 35040 231 35057
spec 35025 357 35058
spec 92 365 3632
mp 35013 35059 35060
mp 364 35061 3632
mp 34976 35008 35062
mp 34955 34970 35063
+ 1182 1
= 35065 28941
imp 35066 89
all 35067
imp 35068 89
= 34947 1182
imp 35070 89
all 35071
imp 35072 89
= 34961 34530
imp 35074 89
all 35075
imp 35076 89
= 34531 5
imp 35078 89
all 35079
imp 35080 89
imp 35081 34965
imp 35077 35082
+ 34927 3167
+ 35084 1
= 35085 17
imp 35086 89
all 35087
imp 35088 89
= 35085 5
imp 35090 89
all 35091
imp 35092 89
imp 108 35093
imp 35089 35094
all 35095
spec 125 34968 3632
spec 35096 368 35097
spec 35083 369 35098
* 360 168
+ 35100 1
= 35101 1182
imp 35102 89
all 35103
imp 35104 89
= 34947 35100
imp 35106 89
all 35107
imp 35108 89
* 1001 231
= 34961 35110
imp 35111 89
all 35112
imp 35113 89
+ 35110 1
= 35115 5
imp 35116 89
all 35117
imp 35118 89
imp 35119 34965
imp 35114 35120
* 357 6
spec 35096 35122 35097
spec 35121 368 35123
= 34968 35122
= 34946 1
imp 35126 34965
spec 110 34968 3632
spec 35127 35122 35128
= 1 35100
mulS 357 5
law 35131
refl 35122
law 35133
subst 35130 35122 34968 35132 35134
mp 35125 35129 35135
mp 35109 35124 35136
= 35115 1590
imp 35138 89
all 35139
imp 35140 89
imp 14587 35141
imp 25877 35142
= 15880 3167
imp 35144 89
all 35145
imp 35146 89
= 34540 15747
imp 35148 89
all 35149
imp 35150 89
imp 108 35151
imp 35147 35152
all 35153
= 1415 112
imp 35155 89
all 35156
imp 35157 89
* 1414 17
+ 35159 1
= 35160 148
imp 35161 89
all 35162
imp 35163 89
imp 108 35164
imp 35158 35165
all 35166
all 35167
spec 157 357 3632
spec 35168 357 35169
spec 35154 6 35170
spec 35143 1 35171
mp 16847 35172 25911
mp 186 35173 3632
mp 35105 35137 35174
mp 35073 35099 35175
= 369 369
spec 35067 17 3632
mp 35177 35178 29055
intro 35179
mp 35069 35176 35180
mp 34951 35064 35181
mp 34907 34945 35182
= 369 366
= 28941 1
imp 35185 34920
spec 110 369 3632
spec 35186 366 35187
= 1 28926
refl 366
law 35190
subst 35189 366 359 3632 35191
subst 35185 359 366 35192 3632
mp 35184 35188 35193
mp 34903 35183 35194
mp 34897 34898 35195
intro 35196
mp 186 35197 18187
intro 35198
dne 35199
intro 35200
intro 35201
intro 35202
gen 35203
gen 35204
gen 35205
gen 35206
gen 35207
gen 35208
mp 379 34891 35209
intro 35210
imp 1748 89
spec 209 5 31451
imp 560 552
spec 206 5 3632
spec 35214 1 35215
mp 200 35216 3632
mp 204 35213 35217
spec 33946 1 33947
subst 1748 1 5 3632 11612
mp 104 35219 35220
mp 108 3632 35221
intro 35222
mp 35212 35218 35223
intro 35224
gen 35225
gen 35226
mp 356 35211 35227
intro 35228
imp 3216 89
all 35230
imp 35231 89
imp 223 35232
spec 266 5 3632
spec 35233 1 35234
mp 223 35235 19551
imp 34233 89
imp 34247 89
all 35238
imp 35239 89
spec 35238 1 3632
imp 284 34247
imp 400 34272
all 35243
imp 18095 34287
all 35245
all 35246
spec 329 112 3632
spec 35247 17 35248
spec 35244 5 35249
spec 35242 1 35250
mp 258 35251 3632
mp 325 35241 35252
intro 35253
mp 35240 3632 35254
intro 35255
gen 35256
mp 260 3632 35257
intro 35258
dne 35259
mp 35237 3632 35260
intro 35261
gen 35262
mp 263 35236 35263
intro 35264
dne 35265
mp 351 3632 35266
intro 35267
= 5 5
imp 191 35269
+ 59 17
= 35271 17
imp 35272 89
all 35273
imp 35274 89
imp 35275 89
imp 186 35276
imp 35277 89
imp 223 35278
imp 35279 89
imp 35270 35280
imp 35281 89
spec 349 5 3632
intro 14187
mp 35270 3632 35284
mp 223 19085 3632
mp 2531 35286 19092
intro 35287
dne 35288
intro 35289
mp 35279 35285 35290
intro 35291
mp 35282 35283 35292
intro 35293
mp 351 3632 35294
intro 35295
mp 192 35268 35296
intro 35297
dne 35298
gen 35299
gen 35300
mp 353 35229 35301
intro 35302
spec 14230 17 14231
imp 186 223
imp 2091 35305
spec 17949 193 17950
spec 35306 17 35307
spec 34682 1 34683
mp 97 35309 14595
mp 229 35308 35310
mp 253 35311 18400
mp 274 35304 35312
mp 11655 35313 14160
intro 35314
dne 35315
intro 35316
mp 312 3632 35317
mp 253 3632 18400
spec 316 5 3632
mp 255 35320 18395
intro 35321
mp 318 35319 35322
intro 35323
intro 35324
mp 322 35318 35325
intro 35326
intro 35327
gen 35328
gen 35329
gen 35330
gen 35331
mp 330 35303 35332
intro 35333
imp 1081 89
all 35335
imp 35336 89
imp 18088 89
all 35338
imp 35339 89
spec 35338 5 3632
imp 284 1518
imp 400 34260
all 35343
imp 18095 3348
all 35345
all 35346
spec 295 112 3632
spec 35347 17 35348
spec 35344 5 35349
spec 35342 1 35350
mp 258 35351 3632
mp 291 35341 35352
intro 35353
mp 35340 3632 35354
intro 35355
gen 35356
mp 260 3632 35357
intro 35358
dne 35359
mp 35337 3632 35360
intro 35361
gen 35362
mp 263 35236 35363
intro 35364
dne 35365
mp 308 3632 35366
intro 35367
+ 16360 1
= 35369 17
imp 35370 89
imp 336 35371
imp 35372 89
imp 35373 89
all 35374
imp 35375 89
imp 223 35376
imp 35377 89
imp 1902 35378
imp 35379 89
spec 306 0 3632
mp 35377 19857 35290
intro 35382
mp 35380 35381 35383
intro 35384
mp 308 3632 35385
intro 35386
mp 192 35368 35387
intro 35388
dne 35389
gen 35390
gen 35391
mp 310 35334 35392
intro 35393
mp 270 3632 35317
spec 285 1 3632
mp 258 35396 3632
intro 35397
intro 35398
mp 288 35395 35399
intro 35400
intro 35401
gen 35402
gen 35403
gen 35404
gen 35405
mp 296 35394 35406
intro 35407
imp 1077 89
all 35409
imp 35410 89
imp 16493 89
all 35412
imp 35413 89
+ 32875 5
= 35415 127
imp 35416 89
all 35417
imp 35418 89
imp 35419 89
imp 14563 35420
imp 35421 89
imp 35422 89
all 35423
spec 248 1 3632
spec 247 17 35425
+ 17642 1
= 35427 359
imp 35428 89
imp 31252 35429
imp 35430 89
imp 35431 89
all 35432
imp 35433 89
imp 35434 89
all 35435
imp 35436 89
+ 365 1
= 35438 750
imp 35439 89
imp 31334 35440
imp 35441 89
imp 35442 89
all 35443
imp 35444 89
imp 35445 89
all 35446
imp 35447 89
spec 35446 1 3632
imp 799 35417
imp 35450 89
spec 35432 5 3632
mp 35416 29099 3632
intro 35453
mp 35451 35452 35454
intro 35455
mp 35434 35449 35456
intro 35457
mp 35448 3632 35458
intro 35459
gen 35460
mp 35418 3632 35461
intro 35462
dne 35463
intro 35464
mp 35419 3632 3632
intro 35466
intro 35467
mp 35421 3632 35468
intro 35469
dne 35470
mp 35419 35465 35471
intro 35472
mp 14563 3632 3632
intro 35474
intro 35475
mp 35421 3632 35476
intro 35477
dne 35478
mp 14563 35473 35479
intro 35480
mp 35422 35481 3632
mp 35437 3632 35482
intro 35483
gen 35484
mp 35424 35426 35485
intro 35486
dne 35487
subst 35414 193 5 19758 35488
mp 35411 3632 35489
intro 35490
gen 35491
mp 196 32874 35492
intro 35493
dne 35494
intro 35495
gen 35496
gen 35497
mp 267 35408 35498
intro 35499
= 237 168
imp 35501 89
all 35502
imp 35503 89
imp 35504 89
imp 235 35505
imp 35506 89
imp 35507 89
all 35508
imp 35509 89
imp 247 35510
all 35511
= 35415 0
imp 35513 89
all 35514
imp 35515 89
imp 35516 89
imp 14563 35517
imp 35518 89
imp 35519 89
all 35520
imp 35521 89
ind 247
+ 58 0
= 35524 0
imp 35525 89
all 35526
imp 35527 89
imp 35528 89
imp 229 35529
imp 35530 89
spec 35520 0 3632
* 193 0
+ 35533 0
= 35534 0
spec 35526 0 3632
* 6 0
+ 35537 0
= 35538 1
mul0 193
law 35540
add0 35533
law 35542
subst 35539 35533 0 35541 35543
mp 35535 35536 35544
intro 35545
mp 35528 33760 35546
intro 35547
mp 35531 35532 35548
intro 35549
mp 35522 35523 35550
+ 368 5
= 35552 231
imp 35553 89
all 35554
imp 35555 89
imp 35556 89
imp 31252 35557
imp 35558 89
imp 35559 89
all 35560
imp 35561 89
mp 241 3632 3632
intro 35563
intro 35564
mp 243 3632 35565
intro 35566
dne 35567
+ 28928 5
= 35569 357
imp 35570 89
all 35571
imp 35572 89
imp 35573 89
imp 31334 35574
imp 35575 89
imp 35576 89
all 35577
imp 35578 89
= 6 231
imp 35580 89
= 26792 357
imp 35582 89
all 35583
imp 35584 89
+ 368 168
= 35586 231
imp 35587 89
all 35588
imp 35589 89
imp 35590 89
imp 35585 35591
imp 35592 89
spec 35577 6 3632
imp 18359 89
= 2097 5
imp 35596 89
all 35597
imp 35598 89
imp 35595 35599
imp 14587 35600
spec 210 6 3632
spec 35601 231 35602
mp 28086 35603 3632
mp 35581 35604 3632
mp 35585 3632 35605
+ 236 6
= 35607 168
spec 35588 1 3632
+ 365 168
= 35610 1
s 237
s 28916
= 35613 193
refl 35612
law 35615
subst 35614 237 17 3632 35616
addS 236 5
law 35618
subst 35611 35612 168 35617 35619
mp 35608 35609 35620
intro 35621
mp 35590 35606 35622
intro 35623
mp 35593 35594 35624
intro 35625
mp 35579 3632 35626
intro 35627
+ 368 0
= 35629 231
imp 35630 89
all 35631
imp 35632 89
imp 35633 89
imp 29292 35634
imp 35635 89
spec 35577 0 3632
spec 229 112 3632
mp 29292 3632 35638
* 231 193
+ 35640 0
= 35641 168
spec 35631 193 3632
+ 35122 0
= 35644 1
+ 236 231
= 34968 1
+ 64 1
+ 64 168
= 35648 35649
= 1 357
refl 6
law 35652
subst 33817 6 231 3632 35653
subst 35651 231 6 35654 18255
+ 58 6
refl 35656
law 35657
subst 35650 6 231 35655 35658
subst 35647 35607 168 35620 35659
mulS 231 1
law 35661
add0 35640
law 35663
subst 35645 35640 35646 35662 35664
subst 35645 35646 168 35660 35665
mp 35642 35643 35666
intro 35667
mp 35633 35639 35668
intro 35669
mp 35636 35637 35670
intro 35671
mp 35579 3632 35672
intro 35673
mp 35581 35628 35674
intro 35675
dne 35676
mp 35579 3632 35677
intro 35678
gen 35679
mp 240 35568 35680
intro 35681
dne 35682
intro 35683
mp 243 3632 29083
intro 35685
dne 35686
mp 235 35684 35687
mp 35562 3632 35688
intro 35689
gen 35690
mp 246 3632 35691
intro 35692
dne 35693
intro 35694
gen 35695
mp 35512 35551 35696
gen 35697
mp 249 35500 35698
intro 35699
gen 35310
mp 230 35700 35701
intro 35702
mp 192 19714 35288
intro 35704
gen 35705
mp 225 35703 35706
intro 35707
+ 18363 1
= 35709 10832
imp 35710 89
all 35711
imp 35712 89
= 25062 18
imp 35714 89
all 35715
imp 35716 89
imp 35717 17781
all 35718
spec 166 5 3632
spec 35719 1 35720
spec 164 51 35721
= 169 10832
imp 35723 89
all 35724
imp 35725 89
= 35709 168
imp 35727 89
all 35728
imp 35729 89
+ 10458 1
= 35731 231
imp 35732 89
all 35733
imp 35734 89
= 35731 5
imp 35736 89
all 35737
imp 35738 89
imp 14587 35739
imp 35735 35740
+ 10463 1
= 35742 17
imp 35743 89
all 35744
imp 35745 89
= 35742 5
imp 35747 89
all 35748
imp 35749 89
imp 108 35750
imp 35746 35751
all 35752
spec 125 10832 3632
spec 35753 6 35754
spec 35741 10829 35755
= 10832 6
imp 18365 35739
spec 110 10832 3632
spec 35758 6 35759
subst 33817 6 8647 18378 35653
subst 18365 8647 6 35761 18362
mp 35757 35760 35762
mp 35730 35756 35763
= 7 10832
imp 35765 89
all 35766
imp 35767 89
imp 186 14587
imp 34716 35769
spec 25724 193 25725
spec 35770 10829 35771
mp 173 35772 3632
= 193 10829
spec 20634 10829 20635
subst 10833 10829 219 10831 10849
subst 10828 219 10829 35776 10851
mp 35774 35775 35777
mp 35768 35773 35778
mp 35726 35764 35779
mp 35713 35722 35780
intro 35781
gen 35782
gen 35783
mp 218 35708 35784
intro 35785
spec 25724 1 25725
spec 14589 5 35787
spec 27069 1 27070
mp 108 35789 3632
mp 187 35790 3632
mp 186 35788 35791
mp 204 35792 3632
mp 28123 28124 35793
intro 35794
dne 35795
intro 35796
intro 35797
gen 35798
gen 35799
mp 215 35786 35800
intro 35801
spec 428 1 3632
+ 357 5
= 35804 1
= 1 133
refl 135
law 35807
subst 35806 135 17 3632 35808
subst 311 17 135 35809 14159
= 35804 128
+ 112 193
+ 127 6
= 1 35813
= 35813 1
+ 127 8647
= 35816 1
+ 51 11220
= 35818 219
spec 10460 1 10461
refl 25043
law 35821
subst 35819 113 10417 35820 35822
+ 127 219
+ 51 128
= 35824 35825
spec 30137 51 30138
spec 35826 1 35827
subst 35817 25043 10429 35823 35828
= 35813 128
refl 35812
law 35831
subst 35830 193 219 10851 35832
subst 35815 25042 10429 35829 35833
subst 35814 35812 10429 35834 35832
+ 10423 1
+ 10426 5
= 35837 1
+ 10426 1
= 35839 35825
spec 10774 112 10775
spec 35840 1 35841
subst 35838 25043 10429 35823 35842
= 35804 13
refl 380
law 35845
subst 35844 231 10423 10482 35846
subst 35805 35836 10429 35843 35847
subst 35805 10429 35812 35835 35848
subst 35811 193 5 19758 35849
subst 35805 135 17 35810 35850
mp 2318 35803 35851
intro 35852
mp 430 3632 35853
intro 35854
gen 35855
mp 196 19715 35856
intro 35857
dne 35858
mp 2321 3632 35859
intro 35860
= 112 113
subst 35862 0 1 19092 24783
subst 1766 25 5 3632 35863
mp 37 3632 35864
intro 35865
dne 35866
mp 2321 3632 35867
intro 35868
mp 192 35861 35869
intro 35870
dne 35871
mp 2321 3632 35872
intro 35873
gen 35874
mp 107 3632 35875
intro 35876
dne 35877
intro 35878
intro 35879
gen 35880
gen 35881
mp 211 35802 35882
intro 35883
= 8 168
imp 35885 89
all 35886
imp 35887 89
imp 1997 35888
all 35889
imp 206 35890
all 35891
imp 97 89
imp 35893 2138
all 35894
ind 206
mp 97 3632 14595
intro 35897
dne 35898
intro 35899
gen 35900
mp 35895 35896 35901
= 25 231
imp 35903 89
all 35904
imp 35905 89
spec 175 1 3632
spec 174 17 35907
imp 19785 614
spec 35909 1 3632
spec 13999 1 14000
mp 121 35911 3632
subst 2325 193 5 19758 35912
mp 2321 3632 35913
intro 35914
mp 560 35910 35915
mp 552 35908 35916
subst 20048 193 5 19758 35917
mp 35906 3632 35918
intro 35919
gen 35920
mp 196 19715 35921
intro 35922
dne 35923
mp 35888 3632 35924
intro 35925
spec 97 6 3632
subst 2095 0 1 19092 35927
mp 35888 3632 35928
intro 35929
mp 192 35926 35930
intro 35931
dne 35932
intro 35933
gen 35934
intro 35935
gen 35936
mp 35892 35902 35937
mp 207 35884 35938
intro 35939
= 193 0
imp 35941 89
= 6 193
imp 35943 89
all 35944
imp 35945 89
imp 35942 35946
imp 198 35947
all 35948
imp 1900 89
= 0 193
imp 35951 89
all 35952
imp 35953 89
imp 35950 35954
ind 198
mp 1900 3632 11669
intro 35957
dne 35958
intro 35959
mp 35955 35956 35960
= 193 193
spec 35944 1 3632
refl 193
law 35964
mp 35962 35963 35965
intro 35966
intro 35967
intro 35968
gen 35969
mp 35949 35961 35970
mp 199 35940 35971
intro 35972
mp 186 35788 3632
spec 110 1 3632
spec 109 5 35975
subst 331 5 1 3632 14187
mp 1748 35976 35977
mp 204 35974 35978
mp 28123 28124 35979
intro 35980
intro 35981
gen 35982
gen 35983
mp 190 35973 35984
intro 35985
nz 1
law 35987
+ 5 193
= 35989 10837
+ 1 6
= 35991 10835
imp 35992 2086
= 24074 13
= 168 5
imp 35994 35995
all 35996
spec 46 193 3632
spec 35997 0 35998
spec 35993 5 35999
+ 17 6
= 36001 1
= 1 18366
refl 10837
law 36004
subst 36003 10837 5 14117 36005
subst 32142 5 10837 36006 3632
+ 17 8647
= 36008 1
+ 17 219
= 36010 32151
spec 29981 51 29982
spec 36011 1 36012
subst 36009 10432 32139 32149 36013
= 36001 25
refl 35989
law 36016
subst 36015 193 219 10851 36017
subst 36002 10431 32139 36014 36018
subst 36002 32139 7 32161 36019
subst 36002 7 10837 36007 36020
mp 35990 36000 36021
mp 35941 35988 36022
mp 89 3632 36023
intro 36024
gen 36025
mp 179 3632 36026
intro 36027
dne 36028
intro 36029
gen 36030
mp 182 35986 36031
intro 36032
spec 34714 1 3632
= 18458 193
= 1 135
refl 25
law 36037
subst 36036 25 5 3632 36038
subst 331 5 25 36039 14187
= 18458 1
+ 51 42
s 25
= 1 18459
= 18459 1
+ 42 51
+ 5 112
+ 36047 51
= 36048 1
+ 1 18336
spec 10433 17 10435
+ 1 18363
+ 5 10458
= 36053 8
refl 36052
law 36055
subst 36054 18363 18336 25018 36056
+ 36047 1
= 36058 29979
spec 22 17 10449
spec 36059 51 36060
subst 36049 36052 36050 36057 36061
subst 36049 36050 36042 36051 36062
s 42
= 1 36048
+ 42 0
s 36066
+ 36047 0
s 36068
= 36069 193
add0 42
law 36071
refl 36067
law 36073
subst 36070 36066 42 36072 36074
addS 42 0
law 36076
subst 36049 36067 36064 36075 36077
refl 36046
law 36079
subst 36065 36046 36064 36078 36080
= 18459 193
spec 18340 1 18341
refl 36043
law 36084
subst 36082 25 42 36083 36085
subst 36045 36064 36046 36081 36086
subst 36045 36046 36042 36063 36087
subst 36044 36043 36042 36088 36085
+ 10423 5
= 36090 1
+ 51 135
= 36092 219
refl 32151
law 36094
subst 36093 25 42 36083 36095
= 35836 25043
spec 10774 17 10775
spec 36097 1 36098
subst 36091 32151 36042 36096 36099
= 18458 13
refl 169
law 36102
subst 36101 168 18336 25031 36103
subst 36041 32150 36042 36100 36104
subst 36041 36042 36043 36089 36105
subst 36035 25 5 36040 36106
mp 170 36034 36107
intro 36108
mp 34716 3632 36109
intro 36110
gen 36111
mp 107 3632 36112
intro 36113
dne 36114
intro 36115
gen 36116
gen 36117
mp 176 36033 36118
intro 36119
spec 130 1 3632
+ 113 5
= 36122 18
= 25062 113
= 11220 112
imp 36124 36125
= 27607 8
= 27606 5
imp 36127 36128
all 36129
spec 40 113 3632
spec 36130 17 36131
spec 36126 5 36132
+ 11220 17
= 36134 1
+ 1 36047
+ 133 5
= 1 36137
= 36137 1
+ 24987 5
= 36140 1
+ 5 10417
spec 32 112 29997
+ 17 11220
= 36144 25
refl 29979
law 36146
subst 36145 113 10417 35820 36147
+ 24987 1
+ 17 128
= 36149 36150
spec 29664 112 29665
spec 36151 1 36152
subst 36141 29979 36142 36148 36153
subst 36141 36142 36136 36143 36154
= 36137 13
spec 10460 5 10461
refl 159
law 36158
subst 36156 135 36047 36157 36159
subst 36139 36058 36136 36155 36160
subst 36138 159 36136 36161 36159
+ 10417 5
+ 10520 17
= 36164 1
+ 1 135
+ 5 133
= 36167 8
refl 36166
law 36169
subst 36168 135 36047 36157 36170
spec 10538 5 10539
subst 36165 36166 36136 36171 36172
= 36134 42
refl 36122
law 36175
subst 36174 113 10417 35820 36176
subst 36135 36163 36136 36173 36177
subst 36135 36136 159 36162 36178
subst 36135 159 18 3632 36179
mp 36123 36133 36180
mp 114 36121 36181
intro 36182
mp 132 3632 36183
intro 36184
gen 36185
mp 162 3632 36186
intro 36187
dne 36188
intro 36189
gen 36190
gen 36191
gen 36192
mp 167 36120 36193
intro 36194
= 18034 146
imp 36196 89
all 36197
imp 36198 89
= 34468 1289
imp 36200 89
all 36201
imp 36202 89
+ 1921 9931
+ 1289 36204
= 36205 146
spec 36201 36204 3632
+ 24386 64
+ 23554 36208
= 36209 1209
= 1 29558
refl 717
law 36212
subst 36211 717 127 3632 36213
subst 2566 127 717 36214 17271
* 29558 5
+ 24386 36216
+ 23554 36217
* 29558 1
= 36218 36219
= 1 11220
refl 113
law 36222
subst 36221 113 17 3632 36223
subst 311 17 113 36224 14159
= 36218 1
+ 1921 1009
+ 18685 36227
+ 64 36228
* 717 113
* 29558 11220
= 1 36231
= 36231 1
+ 5 359
* 36234 10417
+ 17 750
* 36236 10520
= 36237 1
+ 64 1921
+ 18685 1009
+ 36239 36240
+ 2139 24386
+ 1088 11278
+ 36242 36243
= 36244 1
+ 1921 36240
+ 64 36246
+ 24386 36243
+ 2139 36248
= 36249 11119
+ 24386 8993
+ 1088 24458
= 36251 36252
spec 32566 18685 32567
spec 36253 1009 36254
refl 36247
law 36256
subst 36250 36246 36228 36255 36257
+ 36242 1
+ 2139 24458
= 36259 36260
spec 30473 1921 30474
spec 36261 36240 36262
subst 36245 36247 36229 36258 36263
* 5 10417
* 359 10417
+ 36265 36266
* 17 10520
* 750 10520
+ 36268 36269
= 36270 1
+ 36239 36266
+ 36242 36269
= 36273 36259
= 36269 1
+ 19118 1289
+ 23593 23554
= 36277 1
+ 18685 1289
+ 1088 23554
= 36280 8993
spec 24078 112 24079
refl 36279
law 36283
subst 36281 1289 1009 36282 36284
+ 1 23554
= 36277 36286
refl 36276
law 36288
subst 36287 19118 18685 24080 36289
subst 36278 36279 36240 36285 36290
spec 24452 112 24453
subst 36275 36276 36240 36291 36292
refl 36272
law 36294
subst 36274 36266 36240 36293 36295
+ 1 36269
= 36270 36297
= 36268 1
+ 59 1921
+ 69 24386
= 36301 24387
refl 36300
law 36303
subst 36302 59 64 31654 36304
spec 29766 1 29767
spec 72 112 36306
subst 36299 36300 36239 36305 36307
refl 36267
law 36309
subst 36298 36265 36239 36308 36310
subst 36271 36272 36241 36296 36311
* 36236 1
+ 70 24076
= 36313 36314
* 135 1
+ 313 59
= 36316 36317
all 36318
spec 80 5 3632
spec 36319 359 36320
spec 36315 10417 36321
subst 36238 36267 36241 36312 36322
subst 36238 36241 36229 36264 36323
* 36234 113
* 36236 11220
= 36326 36313
refl 36325
law 36328
subst 36327 113 10417 35820 36329
* 1 11220
= 36231 36331
spec 24247 5 24248
refl 36230
law 36334
subst 36332 717 36234 36333 36335
subst 36233 36325 36235 36330 36336
subst 36233 36235 36229 36324 36337
subst 36232 36230 36229 36338 36335
+ 18685 1921
+ 64 36340
+ 1009 36341
+ 1088 24386
+ 2139 36343
+ 11278 36344
= 36345 1
+ 1009 36340
+ 64 36347
+ 11278 36343
+ 2139 36349
= 36350 11119
= 36349 1
+ 1009 1921
+ 18685 36353
+ 11278 24386
+ 1088 36355
= 36356 8993
+ 11278 1
+ 1 11278
= 36358 36359
spec 15 1009 3632
spec 36360 1921 36361
refl 36354
law 36363
subst 36357 36353 36227 36362 36364
+ 11278 8993
+ 1088 36358
= 36366 36367
+ 26551 8
+ 26551 1
+ 5 36370
= 36369 36371
all 36372
spec 34 1009 3632
spec 36373 18685 36374
spec 36368 1921 36375
subst 36352 36354 36228 36365 36376
refl 36348
law 36378
subst 36351 36347 36228 36377 36379
+ 11278 11119
+ 2139 36358
= 36381 36382
spec 36373 64 36374
spec 36383 36340 36384
subst 36346 36348 36229 36380 36385
* 717 1
+ 1921 36387
+ 1009 36388
+ 11278 36217
= 36390 36358
= 36217 1
+ 64 18685
+ 1921 36393
+ 2139 1088
+ 24386 36395
= 36396 1
+ 1921 18685
+ 64 36398
+ 24386 1088
+ 2139 36400
= 36401 11119
spec 32408 18685 32409
refl 36399
law 36404
subst 36402 36398 36340 36403 36405
+ 24386 11119
= 36407 36260
spec 32566 64 32567
spec 36408 18685 36409
subst 36397 36399 36341 36406 36410
= 36217 24458
= 36216 1
* 36234 1
* 36236 5
= 36415 1
+ 59 19118
+ 69 23593
= 36418 1
+ 64 19118
+ 2139 23593
= 36421 11119
refl 36420
law 36423
subst 36422 19118 18685 24080 36424
= 36418 24259
refl 36417
law 36427
subst 36426 59 64 31654 36428
subst 36419 36420 36393 36425 36429
spec 36315 1 36321
subst 36416 36417 36393 36430 36431
= 36216 64
refl 36387
law 36434
subst 36433 717 36234 36333 36435
subst 36413 36414 36393 36432 36436
refl 36388
law 36438
subst 36412 36387 36393 36437 36439
subst 36392 36394 36341 36411 36440
refl 36389
law 36442
subst 36391 36388 36341 36441 36443
+ 1 36217
= 36218 36445
+ 1289 36388
refl 36447
law 36448
subst 36446 1289 1009 36282 36449
subst 36226 36389 36342 36444 36450
subst 36226 36342 36229 36386 36451
subst 36226 36229 36230 36339 36452
subst 36220 113 17 36225 36453
subst 36210 717 127 36215 36454
mp 36206 36207 36455
intro 36456
mp 36203 3632 36457
intro 36458
gen 36459
mp 116 3632 36460
intro 36461
dne 36462
mp 36199 3632 36463
intro 36464
gen 36465
mp 131 3632 36466
intro 36467
dne 36468
intro 36469
intro 36470
gen 36471
gen 36472
gen 36473
gen 36474
mp 158 36195 36475
intro 36476
+ 18427 1
= 36478 133
imp 36479 89
all 36480
imp 36481 89
+ 1292 1
= 36483 18427
imp 36484 89
all 36485
imp 36486 89
+ 18427 8
= 36488 133
spec 36485 8 3632
+ 1292 18
= 36491 10417
+ 29558 1
= 36491 36493
= 36491 1
+ 5 25038
+ 1 36496
+ 717 113
+ 29558 11220
= 1 36499
= 36499 1
+ 36234 10417
+ 36236 10520
= 36503 1
+ 1 25038
+ 5 36505
spec 32 25038 29997
+ 359 10417
+ 5 36508
+ 750 10520
+ 17 36510
= 36511 25
= 36510 1
+ 1 18427
+ 5 1292
= 36515 8
spec 24247 112 24248
refl 36514
law 36518
subst 36516 18427 25038 36517 36519
+ 757 8
+ 5 4897
= 36521 36522
all 36523
spec 34 359 3632
spec 36524 1 36525
spec 25010 112 36526
subst 36513 36514 36505 36520 36527
refl 36509
law 36529
subst 36512 36508 36505 36528 36530
+ 36236 1
+ 17 4829
= 36532 36533
spec 29664 359 29665
spec 36534 10417 36535
subst 36504 36509 36506 36531 36536
subst 36504 36506 36497 36507 36537
+ 36234 113
+ 36236 11220
= 36540 36532
refl 36539
law 36542
subst 36541 113 10417 35820 36543
+ 1 11220
= 36499 36545
refl 36498
law 36547
subst 36546 717 36234 36333 36548
subst 36501 36539 36502 36544 36549
subst 36501 36502 36497 36538 36550
subst 36500 36498 36497 36551 36548
+ 25038 13
+ 127 750
+ 36554 29708
= 36555 1
+ 1 36234
+ 112 36557
+ 5 36236
+ 127 36559
= 36560 1
+ 112 36234
+ 1 36562
+ 127 36236
+ 5 36564
= 36565 8
+ 127 25
= 36567 36150
spec 30137 5 30138
spec 36568 359 36569
refl 36563
law 36571
subst 36566 36562 36496 36570 36572
spec 25046 36234 30145
subst 36561 36563 36497 36573 36574
+ 359 13
+ 112 36576
+ 750 29708
+ 127 36578
= 36579 128
= 36578 1
+ 1 717
+ 5 29558
= 36583 8
refl 36582
law 36585
subst 36584 717 36234 36333 36586
spec 25010 5 36526
subst 36581 36582 36557 36587 36588
refl 36577
law 36590
subst 36580 36576 36557 36589 36591
+ 36554 1
+ 127 4829
= 36593 36594
+ 717 1
= 36596 30134
all 36597
spec 23 112 3632
spec 36598 359 36599
spec 36595 13 36600
subst 36556 36577 36558 36592 36601
subst 36556 36558 36497 36575 36602
+ 25038 8
+ 36554 18
= 36605 36593
refl 36604
law 36607
subst 36606 8 13 29940 36608
+ 1 18
= 36491 36610
refl 36488
law 36612
subst 36611 18427 25038 36517 36613
subst 36495 36604 36553 36609 36614
subst 36495 36553 36497 36603 36615
subst 36495 36497 36498 36552 36616
subst 36494 113 17 36225 36617
subst 36492 717 127 36215 36618
mp 36489 36490 36619
intro 36620
mp 36487 3632 36621
intro 36622
gen 36623
mp 116 3632 36624
intro 36625
dne 36626
mp 36482 3632 36627
intro 36628
gen 36629
mp 131 3632 36630
intro 36631
dne 36632
intro 36633
intro 36634
gen 36635
gen 36636
gen 36637
gen 36638
mp 145 36477 36639
intro 36640
= 25045 17
spec 33963 8 3632
+ 359 18
= 36644 1
= 36644 13
= 1 27606
subst 36647 11220 112 3632 27732
subst 2569 112 11220 36648 14922
+ 1 10520
+ 27606 5
= 1 36651
= 36651 1
+ 27896 5
= 36654 1
+ 5 10459
spec 32 127 29997
+ 17 717
= 36658 25
spec 24999 1 25000
refl 10537
law 36661
subst 36659 128 10459 36660 36662
+ 27896 1
+ 17 2244
= 36664 36665
spec 29664 127 29665
spec 36666 1 36667
subst 36655 10537 36656 36663 36668
subst 36655 36656 36650 36657 36669
= 36651 13
spec 24999 5 25000
refl 25062
law 36673
subst 36671 11220 10520 36672 36674
subst 36653 10536 36650 36670 36675
subst 36652 25062 36650 36676 36674
+ 127 13
+ 359 29708
= 36679 1
+ 5 27606
= 36681 8
refl 36545
law 36683
subst 36682 11220 10520 36672 36684
spec 25011 1 25012
spec 30136 5 36686
subst 36680 36545 36650 36685 36687
= 36644 2244
refl 25045
law 36690
subst 36689 8 13 29940 36691
subst 36645 36678 36650 36688 36692
subst 36645 36650 25062 36677 36693
subst 36646 11220 112 36649 36694
subst 36645 113 17 36225 36695
mp 36642 36643 36696
intro 36697
mp 33965 3632 36698
intro 36699
gen 36700
mp 116 3632 36701
intro 36702
dne 36703
mp 17781 3632 36704
intro 36705
gen 36706
mp 116 3632 36707
intro 36708
dne 36709
intro 36710
intro 36711
gen 36712
gen 36713
gen 36714
mp 126 36641 36715
intro 36716
= 10837 1
spec 106 0 3632
= 18366 1
subst 36720 5 1 3632 14117
mp 36718 36719 36721
intro 36722
intro 36723
gen 36724
gen 36725
mp 111 36717 36726
intro 36727
= 10829 193
spec 100 51 3632
= 1 6
subst 36731 193 219 10851 35965
subst 10834 219 193 36732 10831
mp 36729 36730 36733
intro 36734
gen 36735
mp 103 36728 36736
intro 36737
spec 95 1 3632
mp 3 36739 34589
intro 36740
gen 36741
mp 98 36738 36742
intro 36743
= 10835 1
spec 90 0 3632
mp 36745 36746 10841
intro 36747
gen 36748
mp 93 36744 36749
intro 36750
* 69 193
* 5 193
* 17 36753
= 36752 36754
imp 84 36755
all 36756
* 59 0
* 5 19695
= 36758 36759
ind 84
* 69 0
= 36762 1
= 16311 70
= 1 16360
mul0 1
law 36766
refl 19695
law 36768
subst 36765 19695 0 36767 36769
refl 16360
law 36771
subst 36764 0 19695 36770 36772
= 1 16311
subst 36774 16360 0 16375 36772
subst 2531 16360 36759 36773 36775
mul0 59
law 36777
subst 36763 0 36759 36776 36778
mp 36760 36761 36779
* 279 6
= 36781 1
+ 82 69
* 279 5
+ 36784 279
= 36785 1
+ 83 69
+ 32814 279
= 36788 1
+ 59 5
* 17 36790
+ 69 17
* 112 36792
= 36793 313
= 1 2363
mulS 5 1
law 36796
refl 36753
law 36798
subst 36795 36753 36790 36797 36799
refl 36791
law 36801
subst 36794 36790 36753 36800 36802
= 1 36793
* 112 254
+ 32814 313
= 36805 36806
spec 9934 59 9935
spec 36807 5 36808
subst 36804 36791 36787 36809 36802
subst 36789 36791 36754 36803 36810
= 36785 11211
refl 36783
law 36813
subst 36812 82 83 3632 36814
subst 36786 36787 36754 36811 36815
mulS 69 1
law 36817
subst 36782 36783 36754 36816 36818
intro 36819
gen 36820
mp 36757 36780 36821
gen 36822
gen 36823
mp 87 36751 36824
intro 36825
* 18309 5
= 36827 1
* 1 18
* 5 18309
= 36830 1
+ 11229 64
+ 1921 2139
= 36833 1
+ 70 64
+ 148 2139
= 36836 1070
spec 66 1 3632
spec 65 5 36838
refl 36835
law 36840
subst 36837 64 59 36839 36841
= 36833 11042
spec 65 17 36838
refl 36832
law 36845
subst 36843 11229 70 36844 36846
subst 36834 36835 77 36842 36847
* 5 113
+ 1921 59
= 36849 36850
spec 73 17 29802
spec 36851 5 36852
subst 36831 36832 77 36848 36853
* 18309 1
* 1 18309
= 36855 36856
spec 66 18 3632
spec 36857 1 36858
subst 36828 36829 77 36854 36859
gen 36860
gen 36861
gen 36862
mp 81 36826 36863
intro 36864
* 17 35989
* 17 193
+ 69 36867
= 36866 36868
imp 72 36869
all 36870
* 5 10835
+ 59 16360
= 36872 36873
ind 72
* 17 10837
= 36876 1
= 69 1
+ 59 0
+ 69 0
= 36880 254
refl 36879
law 36882
subst 36881 0 16360 36775 36883
= 1 36880
add0 59
law 36886
subst 36885 36879 59 36887 36883
subst 36878 36879 36873 36884 36888
= 36876 70
refl 36872
law 36891
subst 36890 10835 1 10841 36892
subst 36877 59 36873 36889 36893
mp 36874 36875 36894
* 112 36001
= 36896 1
* 17 9
s 18
* 112 36899
= 36900 1
+ 68 17
* 112 18
+ 36903 112
= 36904 1
+ 71 17
+ 279 148
+ 36907 112
= 36908 1
+ 70 17
+ 69 36910
+ 148 112
+ 279 36912
= 36913 280
* 112 6
= 1 36915
mulS 17 1
law 36917
refl 36867
law 36919
subst 36916 36867 36910 36918 36920
refl 36911
law 36922
subst 36914 36910 36867 36921 36923
+ 36907 1
+ 279 1070
= 36925 36926
+ 26114 1
+ 385 8
= 36928 36929
all 36930
spec 23 69 3632
spec 36931 70 36932
spec 36927 17 36933
subst 36909 36911 36868 36924 36934
= 36904 10417
refl 36902
law 36937
subst 36936 68 71 3632 36938
subst 36905 36906 36868 36935 36939
mulS 17 8
law 36941
subst 36901 36902 36868 36940 36942
= 36896 313
addS 5 1
law 36945
refl 36866
law 36947
subst 36944 35989 9 36946 36948
subst 36897 36898 36868 36943 36949
intro 36950
gen 36951
mp 36871 36895 36952
gen 36953
gen 36954
mp 75 36865 36955
intro 36956
= 36753 33636
imp 65 36958
all 36959
= 19695 48
ind 65
= 16360 1
= 1 34591
spec 49 1 3632
refl 48
law 36966
subst 36964 48 0 36965 36967
subst 36963 0 48 36968 36767
mp 36961 36962 36969
= 2363 1
= 36792 1
+ 64 5
* 6 17
= 1 36974
spec 62 1 3632
spec 61 5 36976
refl 33636
law 36978
subst 36975 33636 36973 36977 36979
= 36792 42
refl 36790
law 36982
subst 36981 59 64 3632 36983
subst 36972 36973 33636 36980 36984
subst 36971 36790 33636 36985 36797
intro 36986
gen 36987
mp 36960 36970 36988
gen 36989
mp 67 36957 36990
intro 36991
* 6 193
+ 36753 193
= 36993 36994
imp 61 36995
all 36996
+ 19695 0
= 35533 36998
ind 61
= 35537 1
= 1 16361
add0 19695
law 37003
refl 36998
law 37005
subst 37002 36998 19695 37004 37006
subst 2531 19695 36998 37007 36770
subst 37001 0 36998 37008 35541
mp 36999 37000 37009
* 168 6
= 37011 1
+ 32373 168
= 37013 1
+ 60 6
+ 69 5
+ 37016 168
= 37017 1
+ 60 5
s 37019
+ 37016 17
s 37021
= 37022 1
+ 36790 1
s 37024
+ 36792 5
s 37026
= 37027 1
+ 36790 193
+ 36792 6
= 37030 35991
refl 37029
law 37032
subst 37031 36790 36753 36800 37033
= 1 37030
addS 36790 1
law 37036
subst 37035 37029 37025 37037 37033
subst 37028 37029 36994 37034 37038
= 37022 193
+ 37016 1
+ 254 5
= 37041 37042
+ 687 1
+ 280 5
= 37044 37045
all 37046
spec 29 59 3632
spec 37047 1 37048
spec 37043 5 37049
refl 37020
law 37051
subst 37040 37019 37024 37050 37052
subst 37023 37025 36994 37039 37053
addS 60 5
law 37055
subst 37018 37020 36994 37054 37056
= 37013 24074
subst 37058 58 60 3632 35658
subst 37014 37015 36994 37057 37059
mulS 6 1
law 37061
subst 37012 35656 36994 37060 37062
intro 37063
gen 37064
mp 36997 37010 37065
gen 37066
mp 63 36992 37067
intro 37068
* 51 193
= 37070 193
imp 56 37071
all 37072
* 51 0
= 37074 0
ind 56
mul0 51
law 37077
mp 37075 37076 37078
* 51 6
= 37080 1
+ 55 51
+ 452 51
= 37083 1
+ 55 0
s 37085
s 14086
= 37087 1
subst 20639 55 1 3632 20641
= 37087 193
add0 55
law 37091
refl 37086
law 37093
subst 37090 37085 55 37092 37094
subst 37088 20630 193 37089 37095
addS 55 0
law 37097
subst 37084 37086 193 37096 37098
mulS 51 1
law 37100
subst 37081 37082 193 37099 37101
intro 37102
gen 37103
mp 37073 37079 37104
mp 57 37069 37105
intro 37106
= 29750 1
+ 19695 1
+ 16360 5
= 37110 1
= 37110 13
refl 37109
law 37113
subst 37112 19695 0 36767 37114
subst 37111 2 1 34589 37115
mulS 1 0
law 37117
subst 37108 37109 1 37116 37118
gen 37119
mp 54 37107 37120
intro 37121
* 0 193
= 37123 0
imp 49 37124
all 37125
* 0 0
= 37127 0
ind 49
mul0 0
law 37130
mp 37128 37129 37131
* 0 6
= 37133 1
+ 48 0
+ 34591 0
= 37136 1
add0 48
law 37138
subst 37137 48 0 3632 37139
mulS 0 1
law 37141
subst 37134 37135 0 37140 37142
intro 37143
gen 37144
mp 37126 37132 37145
mp 50 37122 37146
intro 37147
= 113 25
imp 37149 14621
= 128 8
imp 37151 5659
all 37152
spec 40 17 3632
spec 37153 5 37154
spec 37150 1 37155
= 135 1
= 36047 1
spec 14 5 10830
subst 37158 13 8 37159 3632
subst 37157 42 8 37160 36083
mp 36 37156 37161
intro 37162
gen 37163
gen 37164
gen 37165
mp 47 37148 37166
intro 37167
+ 17 193
= 37169 35989
imp 37170 37
imp 38 37171
all 37172
= 10837 10835
imp 37174 104
ind 38
subst 36720 10835 1 10841 3632
subst 402 10837 1 37177 36006
intro 37178
mp 37175 37176 37179
= 36043 9
inj 25 8
law 37182
+ 112 6
= 37184 1
subst 37185 35989 9 36946 3632
= 1 37184
addS 17 1
law 37188
refl 37169
law 37190
subst 37187 37169 36043 37189 37191
subst 36045 37169 9 37186 37192
mp 37181 37183 37193
mp 36 3632 37194
intro 37195
intro 37196
gen 37197
mp 37173 37180 37198
gen 37199
gen 37200
mp 41 37168 37201
intro 37202
+ 112 18
= 37204 1
+ 18309 5
= 37206 1
+ 29708 1
+ 17 112
+ 37209 1
= 37210 30394
spec 29664 17 29665
spec 37211 1 37212
= 37206 13
spec 18340 5 18341
refl 19
law 37216
subst 37214 18 29708 37215 37217
subst 37207 37208 31 37213 37218
= 1 37206
+ 18309 1
= 37221 30393
spec 25064 5 25065
spec 37222 1 37223
subst 37220 19 20 37224 37217
subst 37205 19 31 37219 37225
gen 37226
gen 37227
gen 37228
mp 35 37203 37229
intro 37230
+ 17 13
+ 135 17
= 1 37233
spec 25064 1 25065
spec 29663 5 37235
refl 26
law 37237
subst 37234 26 37232 37236 37238
= 37204 113
refl 20
law 37241
subst 37240 8 13 29940 37242
subst 37205 37232 26 37239 37243
subst 37207 20 26 37244 37224
gen 37245
gen 37246
gen 37247
mp 30 37231 37248
intro 37249
+ 18 193
+ 17 35989
= 37251 37252
imp 21 37253
all 37254
+ 8 0
+ 5 10835
= 37256 37257
ind 21
+ 18 0
= 37260 1
= 18 25
= 1 10837
refl 10835
law 37264
subst 37263 10835 1 10841 37265
refl 8
law 37267
subst 37262 1 10835 37266 37268
add0 8
law 37270
subst 37261 8 37257 37269 37271
mp 37258 37259 37272
+ 18309 6
= 37274 1
s 19
s 37206
= 37277 1
s 20
s 37204
= 37280 1
+ 17 9
+ 112 36899
= 37283 113
= 1 36001
subst 37285 35989 9 36946 36017
refl 37282
law 37287
subst 37284 9 35989 37286 37288
= 1 37283
addS 17 8
law 37291
subst 37290 37282 37279 37292 37288
subst 37281 37282 37252 37289 37293
= 37277 193
refl 37276
law 37296
subst 37295 19 20 3632 37297
subst 37278 37279 37252 37294 37298
addS 18 1
law 37300
subst 37275 37276 37252 37299 37301
intro 37302
gen 37303
mp 37255 37273 37304
gen 37305
gen 37306
mp 24 37250 37307
intro 37308
= 35989 32134
imp 14 37310
all 37311
= 10835 2
ind 14
+ 0 5
= 1 37315
refl 2
law 37317
subst 37316 2 1 34589 37318
subst 36718 1 2 37319 10841
mp 37313 37314 37320
= 36899 1
s 13
= 1 32137
spec 11 1 3632
spec 10 5 37325
subst 37324 32134 37323 37326 32166
= 36899 193
refl 9
law 37329
subst 37328 8 13 3632 37330
subst 37322 37323 32134 37327 37331
subst 36002 9 32134 37332 36946
intro 37333
gen 37334
mp 37312 37321 37335
gen 37336
mp 16 37309 37337
intro 37338
+ 6 193
s 35989
= 37340 37341
imp 10 37342
all 37343
+ 193 0
= 37345 10836
ind 10
+ 6 0
= 37348 1
subst 35943 1 10835 37266 35965
add0 193
law 37351
subst 37349 193 10836 37350 37352
mp 37346 37347 37353
+ 168 6
= 37355 1
s 7
s 32140
= 37358 1
s 9
s 36899
= 37361 193
refl 37360
law 37363
subst 37362 9 35989 37286 37364
= 37358 193
refl 37357
law 37367
subst 37366 7 9 3632 37368
subst 37359 37360 37341 37365 37369
addS 6 1
law 37371
subst 37356 37357 37341 37370 37372
intro 37373
gen 37374
mp 37344 37354 37375
gen 37376
mp 12 37339 37377
intro 37378
+ 0 193
= 37380 193
imp 3 37381
all 37382
= 16370 0
ind 3
mp 37384 37385 16372
+ 0 6
= 37387 1
s 2
s 37315
= 37390 193
refl 37389
law 37392
subst 37391 2 1 3632 37393
addS 0 1
law 37395
subst 37388 37389 193 37394 37396
intro 37397
gen 37398
mp 37383 37386 37399
mp 4 37379 37400"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 2 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = (Nat.succ 0)) → False)) → False) → (((∀ n11 : Nat, (((n9 + n11) = (Nat.succ 0)) → False)) → False) → (((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n12 = 0) → (n13 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n13) + n19) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n14 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n14) + n19) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n15 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n15) + n19) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((n13 = 0) → (n18 = (n1 * n17))) → (((((n14 = 0) → (n18 = (n2 * n16))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) → ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n12 = 0) → (n13 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n13) + n19) = (((Nat.succ (Nat.succ 0)) * n4) + n8)) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n14 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n14) + n19) = (((Nat.succ (Nat.succ 0)) * n5) + n9)) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n15 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n15) + n19) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((n13 = 0) → (n18 = (n1 * n17))) → (((((n14 = 0) → (n18 = (n2 * n16))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) → ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((n0 = 0) → (((((n8 = 0) → ((n9 = 0) → (n10 = n0))) → (((((n8 = 0) → ((n9 = (Nat.succ 0)) → (n10 = n1))) → (((((n8 = (Nat.succ 0)) → ((n9 = 0) → (n10 = n2))) → (((n8 = (Nat.succ 0)) → ((n9 = (Nat.succ 0)) → (n10 = n3))) → False)) → False) → False)) → False) → False)) → False) → (n7 = (((Nat.succ (Nat.succ 0)) * n6) + n10)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = (Nat.succ 0))) → ((∃ n11 : Nat, ((n9 + n11) = (Nat.succ 0))) → ((∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)))))))) → ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n13) + n19) = n4))))) → ((((n12 = 0) → (n14 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n14) + n19) = n5))))) → ((((n12 = 0) → (n15 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n15) + n19) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15))))) → (((n13 = 0) → (n18 = (n1 * n17))) ∧ (((n14 = 0) → (n18 = (n2 * n16))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) ∧ (((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))))))))))))))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)))))))) → ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n13) + n19) = (((Nat.succ (Nat.succ 0)) * n4) + n8)))))) → ((((n12 = 0) → (n14 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n14) + n19) = (((Nat.succ (Nat.succ 0)) * n5) + n9)))))) → ((((n12 = 0) → (n15 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n15) + n19) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15))))) → (((n13 = 0) → (n18 = (n1 * n17))) ∧ (((n14 = 0) → (n18 = (n2 * n16))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) ∧ (((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))))))))))))))))))))))) → ((n0 = 0) → ((((n8 = 0) → ((n9 = 0) → (n10 = n0))) ∧ (((n8 = 0) → ((n9 = (Nat.succ 0)) → (n10 = n1))) ∧ (((n8 = (Nat.succ 0)) → ((n9 = 0) → (n10 = n2))) ∧ ((n8 = (Nat.succ 0)) → ((n9 = (Nat.succ 0)) → (n10 = n3)))))) → (n7 = (((Nat.succ (Nat.succ 0)) * n6) + n10)))))))))))))))))))) :=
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
