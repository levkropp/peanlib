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
* 22 119
+ 358 10
= 359 3
imp 360 6
* 22 121
+ 362 16
= 363 3
imp 364 6
= 1 90
imp 254 366
imp 253 367
= 1 87
imp 261 369
imp 253 370
= 1 130
imp 254 372
imp 267 373
= 1 125
imp 261 375
imp 267 376
imp 377 6
imp 374 378
imp 379 6
imp 380 6
imp 371 381
imp 382 6
imp 383 6
imp 368 384
imp 385 6
* 22 54
+ 387 1
= 0 388
imp 386 389
imp 365 390
imp 361 391
imp 357 392
imp 307 393
imp 21 394
imp 15 395
imp 9 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407"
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
imp 1446 89
imp 1328 89
* 757 5
= 1 2595
imp 1446 2596
* 750 17
= 1 2598
imp 1328 2599
= 1 902
imp 269 2601
imp 268 2602
imp 2594 2603
imp 2593 2604
= 5 51
imp 2606 2560
imp 268 2607
imp 2594 2608
imp 2593 2609
imp 269 2563
imp 2540 2611
imp 2594 2612
imp 2593 2613
imp 2606 2566
imp 2540 2615
imp 2594 2616
imp 2593 2617
imp 2618 89
imp 2614 2619
imp 2620 89
imp 2621 89
imp 2610 2622
imp 2623 89
imp 2624 89
imp 2605 2625
imp 2626 89
imp 2627 89
imp 2600 2628
imp 2629 89
imp 2630 89
imp 2597 2631
imp 2632 89
imp 2616 89
imp 2612 2634
imp 2635 89
imp 2636 89
imp 2608 2637
imp 2638 89
imp 2639 89
imp 2603 2640
imp 2641 89
imp 2633 2642
imp 2594 2643
imp 2593 2644
all 2645
all 2646
all 2647
all 2648
all 2649
all 2650
all 2651
all 2652
all 2653
= 51 0
imp 2655 191
= 219 51
imp 2657 89
all 2658
imp 2659 89
= 7 51
imp 2661 89
all 2662
imp 2663 89
+ 452 1
= 2665 17
imp 2666 89
imp 2664 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2660 2672
imp 2673 89
imp 2656 2674
imp 2675 89
imp 2676 1748
all 2677
all 2678
+ 1868 17
= 1 2680
imp 1689 2681
* 450 17
+ 2683 112
= 1754 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 1753 2689
imp 2690 89
imp 1695 2691
imp 2692 89
imp 2682 2693
imp 2694 89
imp 2695 331
all 2696
imp 1899 2697
all 2698
all 2699
+ 1478 1
= 2701 1419
imp 2702 89
all 2703
imp 2704 89
+ 1424 935
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
imp 1413 2714
imp 2715 89
imp 2716 89
imp 466 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 750 0
imp 2726 1445
= 219 757
imp 2728 89
all 2729
imp 2730 89
= 7 902
imp 2732 89
all 2733
imp 2734 89
* 757 750
+ 2736 1
= 2737 1639
imp 2738 89
imp 2735 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2731 2744
imp 2745 89
imp 2727 2746
imp 2747 89
imp 2726 1446
* 757 359
+ 2750 1
v n14
= 2751 2752
imp 2753 89
imp 2735 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2731 2759
imp 2760 89
imp 2749 2761
imp 2762 89
imp 2726 1328
* 757 127
+ 2765 1
= 2766 1648
imp 2767 89
imp 2735 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2731 2773
imp 2774 89
imp 2764 2775
imp 2776 89
= 17 359
imp 1689 2778
= 380 450
imp 2780 89
all 2781
imp 2782 89
+ 1700 112
= 2784 750
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 1695 2791
imp 2792 89
imp 2779 2793
imp 2794 89
imp 1689 2548
= 169 450
imp 2797 89
all 2798
imp 2799 89
+ 1700 17
= 2801 359
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2800 2806
imp 2807 89
imp 1695 2808
imp 2809 89
imp 2796 2810
imp 2811 89
imp 1689 311
= 1754 127
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 1753 2818
imp 2819 89
imp 1695 2820
imp 2821 89
imp 2813 2822
imp 2823 89
v n17
* 2825 5
= 1 2826
imp 1445 2827
v n16
* 2829 17
= 1 2830
imp 1446 2831
imp 1445 89
v n18
= 1 2834
imp 269 2835
imp 268 2836
imp 2593 2837
imp 2833 2838
= 1 2825
imp 2606 2840
imp 268 2841
imp 2593 2842
imp 2833 2843
= 1 2829
imp 269 2845
imp 2540 2846
imp 2593 2847
imp 2833 2848
= 1 1639
imp 2606 2850
imp 2540 2851
imp 2593 2852
imp 2833 2853
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2844 2858
imp 2859 89
imp 2860 89
imp 2839 2861
imp 2862 89
imp 2863 89
imp 2832 2864
imp 2865 89
imp 2866 89
imp 2828 2867
imp 2868 89
imp 2824 2869
imp 2812 2870
imp 2795 2871
imp 2777 2872
imp 2763 2873
imp 2748 2874
imp 2725 2875
all 2876
all 2877
all 2878
all 2879
all 2880
all 2881
all 2882
all 2883
* 450 1639
+ 2885 1469
= 2737 2886
imp 2887 89
imp 2735 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2731 2893
imp 2894 89
imp 2727 2895
imp 2896 89
* 450 2752
+ 2898 1416
= 2751 2899
imp 2900 89
imp 2735 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2731 2906
imp 2907 89
imp 2749 2908
imp 2909 89
= 2766 1390
imp 2911 89
imp 2735 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2731 2917
imp 2918 89
imp 2764 2919
imp 2920 89
imp 2921 2872
imp 2910 2922
imp 2897 2923
imp 2725 2924
all 2925
all 2926
all 2927
all 2928
all 2929
all 2930
all 2931
all 2932
* 450 750
+ 2934 17
= 2935 0
imp 2936 89
* 450 359
+ 2938 5
= 2939 0
imp 2940 89
= 1 1416
imp 269 2942
imp 268 2943
= 1 935
imp 2606 2945
imp 268 2946
imp 2540 2602
imp 2540 2607
imp 2949 89
imp 2948 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 2944 2956
imp 2957 89
imp 470 1410
all 2959
all 2960
= 1415 453
imp 2962 89
all 2963
imp 2964 89
+ 458 902
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 89
imp 2961 2974
imp 2975 89
imp 2976 89
imp 466 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
= 1457 1416
imp 2986 89
imp 1455 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 1451 2992
imp 2993 89
imp 1447 2994
imp 2995 89
= 1589 453
imp 2997 89
all 2998
imp 2999 89
+ 458 359
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 3000 3006
imp 3007 89
imp 3008 89
imp 2961 3009
imp 3010 89
imp 3011 89
imp 466 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
* 450 1469
+ 3021 757
= 280 3022
imp 3023 89
imp 278 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 274 3029
imp 3030 89
imp 270 3031
imp 3032 89
imp 3033 1767
imp 3020 3034
imp 1712 3035
imp 2996 3036
imp 2985 3037
all 3038
all 3039
all 3040
all 3041
all 3042
all 3043
imp 2958 3044
imp 2941 3045
imp 2937 3046
imp 2933 3047
imp 2884 3048
imp 2128 3049
imp 1899 3050
imp 1953 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
all 3059
all 3060
all 3061
all 3062
* 902 17
= 5 3064
imp 1445 3065
* 757 112
= 5 3067
imp 1446 3068
= 5 935
imp 268 3070
imp 1328 3071
imp 2593 3072
imp 2833 3073
= 5 902
imp 2540 3075
imp 1328 3076
imp 2593 3077
imp 2833 3078
imp 2544 2538
imp 2593 3080
imp 2833 3081
imp 2544 2542
imp 2593 3083
imp 2833 3084
imp 3085 89
imp 3082 3086
imp 3087 89
imp 3088 89
imp 3079 3089
imp 3090 89
imp 3091 89
imp 3074 3092
imp 3093 89
imp 3094 89
imp 3069 3095
imp 3096 89
imp 3097 89
imp 3066 3098
imp 3099 89
= 1 3064
imp 1445 3101
= 1 3067
imp 1446 3103
imp 268 2945
imp 1328 3105
imp 2593 3106
imp 2833 3107
imp 2540 2601
imp 1328 3109
imp 2593 3110
imp 2833 3111
imp 2544 2561
imp 2593 3113
imp 2833 3114
imp 2544 2564
imp 2593 3116
imp 2833 3117
imp 3118 89
imp 3115 3119
imp 3120 89
imp 3121 89
imp 3112 3122
imp 3123 89
imp 3124 89
imp 3108 3125
imp 3126 89
imp 3127 89
imp 3104 3128
imp 3129 89
imp 3130 89
imp 3102 3131
imp 3132 89
imp 3133 104
imp 3100 3134
imp 1953 3135
imp 2008 3136
all 3137
all 3138
all 3139
all 3140
all 3141
all 3142
all 3143
all 3144
all 3145
all 3146
s 757
= 169 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 1178
all 3153
all 3154
s 360
* 3156 5
s 3157
= 380 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 112
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3155 3172
imp 3173 89
imp 3174 89
imp 466 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
= 1 1921
imp 3183 3184
imp 1244 3185
all 3186
all 3187
all 3188
all 3189
= 254 127
imp 3191 89
imp 253 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 301 3197
imp 3198 89
imp 297 3199
imp 3200 89
= 1868 0
imp 3202 191
= 219 2683
imp 3204 89
all 3205
imp 3206 89
* 450 112
= 7 3208
imp 3209 89
all 3210
imp 3211 89
* 2683 5
+ 3213 1
* 450 127
+ 3215 112
= 3214 3216
imp 3217 89
imp 3212 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3207 3223
imp 3224 89
imp 3203 3225
imp 3226 89
imp 3201 3227
imp 301 3228
imp 1953 3229
all 3230
all 3231
all 3232
all 3233
s 1648
= 169 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 1410
all 3240
all 3241
s 1469
s 3243
* 3244 5
s 3245
= 1415 3246
imp 3247 89
all 3248
imp 3249 89
* 1 3246
+ 3251 902
= 17 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3250 3257
imp 3258 89
imp 3259 89
imp 3242 3260
imp 3261 89
imp 3262 89
imp 466 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
* 450 757
+ 3272 902
= 1457 3273
imp 3274 89
imp 1455 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 1451 3280
imp 3281 89
imp 1447 3282
imp 3283 89
= 169 1648
imp 3285 89
all 3286
imp 3287 89
imp 3288 1410
all 3289
all 3290
* 3243 5
s 3292
= 1589 3293
imp 3294 89
all 3295
imp 3296 89
* 1 3293
+ 3298 359
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
imp 3306 89
imp 3291 3307
imp 3308 89
imp 3309 89
imp 466 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 280 757
imp 3319 89
imp 278 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 274 3325
imp 3326 89
imp 270 3327
imp 3328 89
imp 3329 1767
imp 3318 3330
imp 1712 3331
imp 3284 3332
imp 3271 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
imp 1899 3340
all 3341
all 3342
all 3343
= 2737 2829
imp 3345 89
imp 2735 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 2731 3351
imp 3352 89
imp 2727 3353
imp 3354 89
= 2751 1639
imp 3356 89
imp 2735 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 2731 3362
imp 3363 89
imp 2749 3364
imp 3365 89
= 2766 2752
imp 3367 89
imp 2735 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 2731 3373
imp 3374 89
imp 2764 3375
imp 3376 89
* 2834 5
= 1 3378
imp 1445 3379
* 2825 17
= 1 3381
imp 1446 3382
v n19
= 1 3384
imp 269 3385
imp 268 3386
imp 2593 3387
imp 2833 3388
imp 2606 2835
imp 268 3390
imp 2593 3391
imp 2833 3392
imp 269 2840
imp 2540 3394
imp 2593 3395
imp 2833 3396
imp 2606 2845
imp 2540 3398
imp 2593 3399
imp 2833 3400
imp 3401 89
imp 3397 3402
imp 3403 89
imp 3404 89
imp 3393 3405
imp 3406 89
imp 3407 89
imp 3389 3408
imp 3409 89
imp 3410 89
imp 3383 3411
imp 3412 89
imp 3413 89
imp 3380 3414
imp 3415 89
imp 2824 3416
imp 2812 3417
imp 2795 3418
imp 3377 3419
imp 3366 3420
imp 3355 3421
imp 2725 3422
all 3423
all 3424
all 3425
all 3426
all 3427
all 3428
all 3429
all 3430
* 450 2829
+ 3432 1390
= 2737 3433
imp 3434 89
imp 2735 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 2731 3440
imp 3441 89
imp 2727 3442
imp 3443 89
= 2751 2886
imp 3445 89
imp 2735 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 2731 3451
imp 3452 89
imp 2749 3453
imp 3454 89
imp 2777 3419
imp 3455 3456
imp 3444 3457
imp 2725 3458
all 3459
all 3460
all 3461
all 3462
all 3463
all 3464
all 3465
all 3466
= 169 3243
imp 3468 89
all 3469
imp 3470 89
imp 3471 1410
all 3472
all 3473
s 1478
* 3475 5
s 3476
= 1415 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 902
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
imp 3490 89
imp 3474 3491
imp 3492 89
imp 3493 89
imp 466 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
= 1457 1469
imp 3503 89
imp 1455 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 1451 3509
imp 3510 89
imp 1447 3511
imp 3512 89
= 1589 3477
imp 3514 89
all 3515
imp 3516 89
+ 3482 359
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 89
imp 3474 3526
imp 3527 89
imp 3528 89
imp 466 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
* 450 1390
+ 3538 902
= 280 3539
imp 3540 89
imp 278 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 274 3546
imp 3547 89
imp 270 3548
imp 3549 89
imp 3550 1767
imp 3537 3551
imp 1712 3552
imp 3513 3553
imp 3502 3554
all 3555
all 3556
all 3557
all 3558
all 3559
all 3560
imp 3467 3561
imp 3431 3562
imp 1899 3563
imp 1953 3564
imp 2008 3565
all 3566
all 3567
all 3568
all 3569
all 3570
all 3571
all 3572
all 3573
all 3574
all 3575
all 3576
all 3577
imp 1827 3551
imp 1712 3579
imp 3513 3580
imp 1803 3581
all 3582
all 3583
all 3584
all 3585
all 3586
all 3587
all 3588
= 1457 1390
imp 3590 89
imp 1455 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 1451 3596
imp 3597 89
imp 1447 3598
imp 3599 89
imp 3600 1841
imp 1803 3601
all 3602
all 3603
all 3604
all 3605
all 3606
all 3607
all 3608
= 127 1
imp 3609 3610
+ 3215 1
hyp
spec 2535 112 3613
spec 3611 3612 3614
imp 3588 3561
all 3616
ind 3588
+ 3272 112
= 3619 0
imp 3620 89
= 1 1469
imp 268 3622
imp 1328 3623
imp 2540 2942
imp 1328 3625
imp 2544 3105
imp 2544 3109
imp 3628 89
imp 3627 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3634 89
imp 3624 3635
imp 3636 89
+ 3538 757
= 280 3638
imp 3639 89
imp 278 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 274 3645
imp 3646 89
imp 270 3647
imp 3648 89
imp 3649 1767
imp 3020 3650
imp 1712 3651
imp 3513 3652
imp 2985 3653
all 3654
all 3655
all 3656
all 3657
all 3658
all 3659
imp 3637 3660
imp 2937 3661
imp 3621 3662
imp 3467 3663
imp 3431 3664
imp 2128 3665
imp 1953 3666
imp 2008 3667
= 2737 2825
imp 3669 89
imp 2735 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 2731 3675
imp 3676 89
imp 2727 3677
imp 3678 89
= 2751 2829
imp 3680 89
imp 2735 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 2731 3686
imp 3687 89
imp 2749 3688
imp 3689 89
= 2766 1639
imp 3691 89
imp 2735 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 2731 3697
imp 3698 89
imp 2764 3699
imp 3700 89
* 3384 5
= 1 3702
imp 1445 3703
* 2834 17
= 1 3705
imp 1446 3706
v n20
= 1 3708
imp 269 3709
imp 268 3710
imp 2593 3711
imp 2833 3712
imp 2606 3385
imp 268 3714
imp 2593 3715
imp 2833 3716
imp 2540 2836
imp 2593 3718
imp 2833 3719
imp 2540 2841
imp 2593 3721
imp 2833 3722
imp 3723 89
imp 3720 3724
imp 3725 89
imp 3726 89
imp 3717 3727
imp 3728 89
imp 3729 89
imp 3713 3730
imp 3731 89
imp 3732 89
imp 3707 3733
imp 3734 89
imp 3735 89
imp 3704 3736
imp 3737 89
imp 2824 3738
imp 2812 3739
imp 2795 3740
imp 3701 3741
imp 3690 3742
imp 3679 3743
imp 2725 3744
all 3745
all 3746
all 3747
all 3748
all 3749
all 3750
all 3751
all 3752
* 450 2825
+ 3754 1648
= 2737 3755
imp 3756 89
imp 2735 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 2731 3762
imp 3763 89
imp 2727 3764
imp 3765 89
+ 3432 1416
= 2751 3767
imp 3768 89
imp 2735 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 2731 3774
imp 3775 89
imp 2749 3776
imp 3777 89
imp 3377 3741
imp 3778 3779
imp 3766 3780
imp 2725 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
all 3789
* 450 902
+ 3791 127
= 3792 0
imp 3793 89
+ 3272 5
= 3795 0
imp 3796 89
= 1 1390
imp 269 3798
imp 1446 3799
imp 2606 3622
imp 1446 3801
= 127 51
imp 3803 2943
imp 3803 2946
imp 3805 89
imp 3804 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3800 3812
imp 3813 89
* 450 1648
+ 3815 757
= 280 3816
imp 3817 89
imp 278 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 274 3823
imp 3824 89
imp 270 3825
imp 3826 89
imp 3827 1767
imp 3020 3828
imp 1712 3829
imp 3600 3830
imp 2985 3831
all 3832
all 3833
all 3834
all 3835
all 3836
all 3837
imp 3814 3838
imp 3797 3839
imp 3794 3840
imp 3790 3841
imp 3753 3842
imp 2128 3843
imp 1899 3844
imp 2248 3845
all 3846
= 2737 2834
imp 3848 89
imp 2735 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 2731 3854
imp 3855 89
imp 2727 3856
imp 3857 89
= 2751 2825
imp 3859 89
imp 2735 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 2731 3865
imp 3866 89
imp 2749 3867
imp 3868 89
= 2766 2829
imp 3870 89
imp 2735 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 2731 3876
imp 3877 89
imp 2764 3878
imp 3879 89
* 3708 5
= 1 3881
imp 1445 3882
* 3384 17
= 1 3884
imp 1446 3885
v n21
= 1 3887
imp 269 3888
imp 268 3889
imp 2593 3890
imp 2833 3891
imp 2606 3709
imp 268 3893
imp 2593 3894
imp 2833 3895
imp 2540 3386
imp 2593 3897
imp 2833 3898
imp 2540 3390
imp 2593 3900
imp 2833 3901
imp 3902 89
imp 3899 3903
imp 3904 89
imp 3905 89
imp 3896 3906
imp 3907 89
imp 3908 89
imp 3892 3909
imp 3910 89
imp 3911 89
imp 3886 3912
imp 3913 89
imp 3914 89
imp 3883 3915
imp 3916 89
imp 2824 3917
imp 2812 3918
imp 2795 3919
imp 3880 3920
imp 3869 3921
imp 3858 3922
imp 2725 3923
all 3924
all 3925
all 3926
all 3927
all 3928
all 3929
all 3930
all 3931
* 450 2834
+ 3933 1469
= 2737 3934
imp 3935 89
imp 2735 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 2731 3941
imp 3942 89
imp 2727 3943
imp 3944 89
+ 3754 1416
= 2751 3946
imp 3947 89
imp 2735 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 2731 3953
imp 3954 89
imp 2749 3955
imp 3956 89
imp 3701 3920
imp 3957 3958
imp 3945 3959
imp 2725 3960
all 3961
all 3962
all 3963
all 3964
all 3965
all 3966
all 3967
all 3968
* 450 935
+ 3970 17
= 3971 0
imp 3972 89
+ 3791 5
= 3974 0
imp 3975 89
= 1 1648
imp 269 3977
imp 268 3978
imp 2606 3798
imp 268 3980
imp 269 3622
imp 2540 3982
imp 2606 2942
imp 2540 3984
imp 3985 89
imp 3983 3986
imp 3987 89
imp 3988 89
imp 3981 3989
imp 3990 89
imp 3991 89
imp 3979 3992
imp 3993 89
+ 2898 757
= 280 3995
imp 3996 89
imp 278 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 274 4002
imp 4003 89
imp 270 4004
imp 4005 89
imp 4006 1767
imp 3020 4007
imp 1712 4008
imp 1688 4009
imp 2985 4010
all 4011
all 4012
all 4013
all 4014
all 4015
all 4016
imp 3994 4017
imp 3976 4018
imp 3973 4019
imp 3969 4020
imp 3932 4021
imp 2128 4022
imp 1899 4023
imp 1953 4024
all 4025
all 4026
= 2737 3384
imp 4028 89
imp 2735 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 2731 4034
imp 4035 89
imp 2727 4036
imp 4037 89
= 2751 2834
imp 4039 89
imp 2735 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 2731 4045
imp 4046 89
imp 2749 4047
imp 4048 89
= 2766 2825
imp 4050 89
imp 2735 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 2731 4056
imp 4057 89
imp 2764 4058
imp 4059 89
* 3887 5
= 1 4061
imp 1445 4062
* 3708 17
= 1 4064
imp 1446 4065
v n22
= 1 4067
imp 269 4068
imp 268 4069
imp 2593 4070
imp 2833 4071
imp 2606 3888
imp 268 4073
imp 2593 4074
imp 2833 4075
imp 2540 3710
imp 2593 4077
imp 2833 4078
imp 2540 3714
imp 2593 4080
imp 2833 4081
imp 4082 89
imp 4079 4083
imp 4084 89
imp 4085 89
imp 4076 4086
imp 4087 89
imp 4088 89
imp 4072 4089
imp 4090 89
imp 4091 89
imp 4066 4092
imp 4093 89
imp 4094 89
imp 4063 4095
imp 4096 89
imp 2824 4097
imp 2812 4098
imp 2795 4099
imp 4060 4100
imp 4049 4101
imp 4038 4102
imp 2725 4103
all 4104
all 4105
all 4106
all 4107
all 4108
all 4109
all 4110
all 4111
* 450 3384
+ 4113 1469
= 2737 4114
imp 4115 89
imp 2735 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 2731 4121
imp 4122 89
imp 2727 4123
imp 4124 89
+ 3933 1416
= 2751 4126
imp 4127 89
imp 2735 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 2731 4133
imp 4134 89
imp 2749 4135
imp 4136 89
imp 2921 4100
imp 4137 4138
imp 4125 4139
imp 2725 4140
all 4141
all 4142
all 4143
all 4144
all 4145
all 4146
all 4147
all 4148
* 450 1416
+ 4150 17
= 4151 0
imp 4152 89
+ 3970 5
= 4154 0
imp 4155 89
= 1 2752
imp 269 4157
imp 268 4158
imp 2606 3977
imp 268 4160
imp 2540 3799
imp 2540 3801
imp 4163 89
imp 4162 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 4169 89
imp 4159 4170
imp 4171 89
+ 2885 757
= 280 4173
imp 4174 89
imp 278 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 274 4180
imp 4181 89
imp 270 4182
imp 4183 89
imp 4184 1767
imp 3020 4185
imp 1712 4186
imp 2996 4187
imp 2985 4188
all 4189
all 4190
all 4191
all 4192
all 4193
all 4194
imp 4172 4195
imp 4156 4196
imp 4153 4197
imp 4149 4198
imp 4112 4199
imp 2128 4200
imp 1899 4201
imp 1953 4202
all 4203
all 4204
all 4205
= 2737 3708
imp 4207 89
imp 2735 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 2731 4213
imp 4214 89
imp 2727 4215
imp 4216 89
= 2751 3384
imp 4218 89
imp 2735 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 2731 4224
imp 4225 89
imp 2749 4226
imp 4227 89
* 4067 5
= 1 4229
imp 1445 4230
* 3887 17
= 1 4232
imp 1446 4233
v n23
= 1 4235
imp 269 4236
imp 268 4237
imp 2593 4238
imp 2833 4239
imp 2606 4068
imp 268 4241
imp 2593 4242
imp 2833 4243
imp 2540 3889
imp 2593 4245
imp 2833 4246
imp 2540 3893
imp 2593 4248
imp 2833 4249
imp 4250 89
imp 4247 4251
imp 4252 89
imp 4253 89
imp 4244 4254
imp 4255 89
imp 4256 89
imp 4240 4257
imp 4258 89
imp 4259 89
imp 4234 4260
imp 4261 89
imp 4262 89
imp 4231 4263
imp 4264 89
imp 2824 4265
imp 2812 4266
imp 2795 4267
imp 2777 4268
imp 4228 4269
imp 4217 4270
imp 2725 4271
all 4272
all 4273
all 4274
all 4275
all 4276
all 4277
all 4278
all 4279
* 450 3708
+ 4281 1469
= 2737 4282
imp 4283 89
imp 2735 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 2731 4289
imp 4290 89
imp 2727 4291
imp 4292 89
+ 4113 1416
= 2751 4294
imp 4295 89
imp 2735 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 2731 4301
imp 4302 89
imp 2749 4303
imp 4304 89
imp 2921 4268
imp 4305 4306
imp 4293 4307
imp 2725 4308
all 4309
all 4310
all 4311
all 4312
all 4313
all 4314
all 4315
all 4316
+ 3021 17
= 4318 0
imp 4319 89
+ 4150 5
= 4321 0
imp 4322 89
imp 269 2850
imp 268 4324
imp 2606 4157
imp 268 4326
imp 2540 3978
imp 2540 3980
imp 4329 89
imp 4328 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 4325 4336
imp 4337 89
imp 4338 3044
imp 4323 4339
imp 4320 4340
imp 4317 4341
imp 4280 4342
imp 2128 4343
imp 1899 4344
imp 1953 4345
all 4346
all 4347
all 4348
all 4349
= 2737 3887
imp 4351 89
imp 2735 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 2731 4357
imp 4358 89
imp 2727 4359
imp 4360 89
* 4235 5
= 1 4362
imp 1445 4363
* 4067 17
= 1 4365
imp 1446 4366
v n24
= 1 4368
imp 269 4369
imp 268 4370
imp 2593 4371
imp 2833 4372
imp 2606 4236
imp 268 4374
imp 2593 4375
imp 2833 4376
imp 2540 4069
imp 2593 4378
imp 2833 4379
imp 2540 4073
imp 2593 4381
imp 2833 4382
imp 4383 89
imp 4380 4384
imp 4385 89
imp 4386 89
imp 4377 4387
imp 4388 89
imp 4389 89
imp 4373 4390
imp 4391 89
imp 4392 89
imp 4367 4393
imp 4394 89
imp 4395 89
imp 4364 4396
imp 4397 89
imp 2824 4398
imp 2812 4399
imp 2795 4400
imp 2777 4401
imp 2763 4402
imp 4361 4403
imp 2725 4404
all 4405
all 4406
all 4407
all 4408
all 4409
all 4410
all 4411
all 4412
* 450 3887
+ 4414 1469
= 2737 4415
imp 4416 89
imp 2735 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 2731 4422
imp 4423 89
imp 2727 4424
imp 4425 89
imp 2921 4401
imp 2910 4427
imp 4426 4428
imp 2725 4429
all 4430
all 4431
all 4432
all 4433
all 4434
all 4435
all 4436
all 4437
+ 3538 17
= 4439 0
imp 4440 89
imp 268 2846
imp 268 2851
imp 2540 4158
imp 2540 4160
imp 4445 89
imp 4444 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
imp 4451 89
imp 4442 4452
imp 4453 89
imp 4454 3044
imp 2941 4455
imp 4441 4456
imp 4438 4457
imp 4413 4458
imp 2128 4459
imp 1899 4460
imp 1953 4461
all 4462
all 4463
all 4464
all 4465
all 4466
* 4368 5
= 1 4468
imp 1445 4469
* 4235 17
= 1 4471
imp 1446 4472
v n25
= 1 4474
imp 269 4475
imp 268 4476
imp 2593 4477
imp 2833 4478
imp 2606 4369
imp 268 4480
imp 2593 4481
imp 2833 4482
imp 2540 4237
imp 2593 4484
imp 2833 4485
imp 2540 4241
imp 2593 4487
imp 2833 4488
imp 4489 89
imp 4486 4490
imp 4491 89
imp 4492 89
imp 4483 4493
imp 4494 89
imp 4495 89
imp 4479 4496
imp 4497 89
imp 4498 89
imp 4473 4499
imp 4500 89
imp 4501 89
imp 4470 4502
imp 4503 89
imp 2824 4504
imp 2812 4505
imp 2795 4506
imp 2777 4507
imp 2763 4508
imp 2748 4509
imp 2725 4510
all 4511
all 4512
all 4513
all 4514
all 4515
all 4516
all 4517
all 4518
imp 2921 4507
imp 2910 4520
imp 2897 4521
imp 2725 4522
all 4523
all 4524
all 4525
all 4526
all 4527
all 4528
all 4529
all 4530
imp 268 3394
imp 268 3398
imp 2540 4324
imp 2540 4326
imp 4535 89
imp 4534 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
imp 4541 89
imp 4532 4542
imp 4543 89
imp 4544 3044
imp 2941 4545
imp 2937 4546
imp 4531 4547
imp 4519 4548
imp 2128 4549
imp 1899 4550
imp 1953 4551
all 4552
all 4553
all 4554
all 4555
all 4556
all 4557
* 4474 5
= 1 4559
imp 1445 4560
* 4368 17
= 1 4562
imp 1446 4563
v n26
= 1 4565
imp 269 4566
imp 268 4567
imp 2593 4568
imp 2833 4569
imp 2606 4475
imp 268 4571
imp 2593 4572
imp 2833 4573
imp 2540 4370
imp 2593 4575
imp 2833 4576
imp 4577 2855
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 4570 4583
imp 4584 89
imp 4585 89
imp 4564 4586
imp 4587 89
imp 4588 89
imp 4561 4589
imp 4590 89
imp 2824 4591
imp 2812 4592
imp 2795 4593
imp 2777 4594
imp 2763 4595
imp 2748 4596
imp 2725 4597
all 4598
all 4599
all 4600
all 4601
all 4602
all 4603
all 4604
all 4605
imp 2921 4594
imp 2910 4607
imp 2897 4608
imp 2725 4609
all 4610
all 4611
all 4612
all 4613
all 4614
all 4615
all 4616
all 4617
imp 2847 2950
imp 4619 89
imp 4620 89
imp 2842 4621
imp 4622 89
imp 4623 89
imp 2837 4624
imp 4625 89
imp 4626 3044
imp 2941 4627
imp 2937 4628
imp 4618 4629
imp 4606 4630
imp 2128 4631
imp 1899 4632
imp 1953 4633
all 4634
all 4635
all 4636
all 4637
all 4638
all 4639
all 4640
* 4565 5
= 1 4642
imp 1445 4643
v n27
= 1 4645
imp 269 4646
imp 268 4647
imp 2593 4648
imp 2833 4649
imp 2606 4566
imp 268 4651
imp 2593 4652
imp 2833 4653
imp 4654 2858
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 4659 89
imp 2832 4660
imp 4661 89
imp 4662 89
imp 4644 4663
imp 4664 89
imp 2824 4665
imp 2812 4666
imp 2795 4667
imp 2777 4668
imp 2763 4669
imp 2748 4670
imp 2725 4671
all 4672
all 4673
all 4674
all 4675
all 4676
all 4677
all 4678
all 4679
imp 2921 4668
imp 2910 4681
imp 2897 4682
imp 2725 4683
all 4684
all 4685
all 4686
all 4687
all 4688
all 4689
all 4690
all 4691
imp 3391 2953
imp 4693 89
imp 4694 89
imp 3387 4695
imp 4696 89
imp 4697 3044
imp 2941 4698
imp 2937 4699
imp 4692 4700
imp 4680 4701
imp 2128 4702
imp 1899 4703
imp 1953 4704
all 4705
all 4706
all 4707
all 4708
all 4709
all 4710
all 4711
all 4712
v n28
= 1 4714
imp 269 4715
imp 268 4716
imp 2593 4717
imp 2833 4718
imp 4719 2861
imp 4720 89
imp 4721 89
imp 2832 4722
imp 4723 89
imp 4724 89
imp 2828 4725
imp 4726 89
imp 2824 4727
imp 2812 4728
imp 2795 4729
imp 2777 4730
imp 2763 4731
imp 2748 4732
imp 2725 4733
all 4734
all 4735
all 4736
all 4737
all 4738
all 4739
all 4740
all 4741
imp 2921 4730
imp 2910 4743
imp 2897 4744
imp 2725 4745
all 4746
all 4747
all 4748
all 4749
all 4750
all 4751
all 4752
all 4753
imp 3711 2956
imp 4755 89
imp 4756 3044
imp 2941 4757
imp 2937 4758
imp 4754 4759
imp 4742 4760
imp 2128 4761
imp 1899 4762
imp 1953 4763
all 4764
all 4765
all 4766
all 4767
all 4768
all 4769
all 4770
all 4771
all 4772
spec 3062 1416 3613
spec 4773 935 4774
spec 4713 902 4775
spec 4641 757 4776
spec 4558 750 4777
spec 4467 359 4778
spec 4350 127 4779
spec 4206 112 4780
spec 4027 17 4781
spec 3847 5 4782
spec 3668 1 4783
mp 1953 4784 3613
mp 1899 4785 3613
mp 2128 4786 3613
mp 2884 4787 3613
mp 2933 4788 3613
mp 2937 4789 3613
mp 2941 4790 3613
mp 2958 4791 3613
mp 3044 3618 4792
= 2751 3433
imp 4794 89
imp 2735 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 2731 4800
imp 4801 89
imp 2749 4802
imp 4803 89
imp 4804 3779
imp 3766 4805
imp 2725 4806
all 4807
all 4808
all 4809
all 4810
all 4811
all 4812
all 4813
all 4814
+ 3815 935
= 280 4816
imp 4817 89
imp 278 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 274 4823
imp 4824 89
imp 270 4825
imp 4826 89
imp 4827 1767
imp 3537 4828
imp 1712 4829
imp 3600 4830
imp 3502 4831
all 4832
all 4833
all 4834
all 4835
all 4836
all 4837
imp 4815 4838
imp 3753 4839
imp 1953 4840
imp 2008 4841
imp 2248 4842
+ 750 1
= 4844 51
imp 4845 89
all 4846
imp 4847 89
+ 3933 2752
= 2737 4849
imp 4850 89
imp 2735 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 2731 4856
imp 4857 89
imp 2727 4858
imp 4859 89
= 2751 3755
imp 4861 89
imp 2735 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 2731 4867
imp 4868 89
imp 2749 4869
imp 4870 89
imp 4871 3958
imp 4860 4872
imp 2725 4873
all 4874
all 4875
all 4876
all 4877
all 4878
all 4879
all 4880
all 4881
+ 2898 902
= 280 4883
imp 4884 89
imp 278 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 274 4890
imp 4891 89
imp 270 4892
imp 4893 89
imp 4894 1767
imp 3537 4895
imp 1712 4896
imp 1688 4897
imp 3502 4898
all 4899
all 4900
all 4901
all 4902
all 4903
all 4904
imp 4882 4905
imp 3932 4906
imp 1899 4907
imp 2248 4908
imp 4848 4909
all 4910
+ 757 1
= 4912 51
imp 4913 89
all 4914
imp 4915 89
+ 4113 1639
= 2737 4917
imp 4918 89
imp 2735 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 2731 4924
imp 4925 89
imp 2727 4926
imp 4927 89
= 2751 3934
imp 4929 89
imp 2735 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 2731 4935
imp 4936 89
imp 2749 4937
imp 4938 89
imp 3880 4100
imp 4939 4940
imp 4928 4941
imp 2725 4942
all 4943
all 4944
all 4945
all 4946
all 4947
all 4948
all 4949
all 4950
= 1457 2752
imp 4952 89
imp 1455 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 1451 4958
imp 4959 89
imp 1447 4960
imp 4961 89
+ 2885 902
= 280 4963
imp 4964 89
imp 278 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 274 4970
imp 4971 89
imp 270 4972
imp 4973 89
imp 4974 1767
imp 3537 4975
imp 1712 4976
imp 4962 4977
imp 3502 4978
all 4979
all 4980
all 4981
all 4982
all 4983
all 4984
imp 4951 4985
imp 4112 4986
imp 1899 4987
imp 1953 4988
imp 4916 4989
all 4990
all 4991
= 2766 2834
imp 4993 89
imp 2735 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 2731 4999
imp 5000 89
imp 2764 5001
imp 5002 89
imp 5003 4268
imp 4228 5004
imp 4217 5005
imp 2725 5006
all 5007
all 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
+ 4281 1390
= 2737 5016
imp 5017 89
imp 2735 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 2731 5023
imp 5024 89
imp 2727 5025
imp 5026 89
= 2751 4114
imp 5028 89
imp 2735 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 2731 5034
imp 5035 89
imp 2749 5036
imp 5037 89
imp 4060 4268
imp 5038 5039
imp 5027 5040
imp 2725 5041
all 5042
all 5043
all 5044
all 5045
all 5046
all 5047
all 5048
all 5049
= 1457 1639
imp 5051 89
imp 1455 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 1451 5057
imp 5058 89
imp 1447 5059
imp 5060 89
+ 3432 902
= 280 5062
imp 5063 89
imp 278 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 274 5069
imp 5070 89
imp 270 5071
imp 5072 89
imp 5073 1767
imp 3537 5074
imp 1712 5075
imp 5061 5076
imp 3502 5077
all 5078
all 5079
all 5080
all 5081
all 5082
all 5083
imp 5050 5084
imp 5015 5085
imp 1899 5086
imp 1953 5087
imp 2008 5088
all 5089
all 5090
all 5091
= 2751 3708
imp 5093 89
imp 2735 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 2731 5099
imp 5100 89
imp 2749 5101
imp 5102 89
= 2766 3384
imp 5104 89
imp 2735 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 2731 5110
imp 5111 89
imp 2764 5112
imp 5113 89
imp 5114 4401
imp 5103 5115
imp 4361 5116
imp 2725 5117
all 5118
all 5119
all 5120
all 5121
all 5122
all 5123
all 5124
all 5125
+ 4414 1390
= 2737 5127
imp 5128 89
imp 2735 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 2731 5134
imp 5135 89
imp 2727 5136
imp 5137 89
= 2751 4282
imp 5139 89
imp 2735 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 2731 5145
imp 5146 89
imp 2749 5147
imp 5148 89
imp 5149 4402
imp 5138 5150
imp 2725 5151
all 5152
all 5153
all 5154
all 5155
all 5156
all 5157
all 5158
all 5159
+ 3754 902
= 280 5161
imp 5162 89
imp 278 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 274 5168
imp 5169 89
imp 270 5170
imp 5171 89
imp 5172 1767
imp 3537 5173
imp 1712 5174
imp 3513 5175
imp 3502 5176
all 5177
all 5178
all 5179
all 5180
all 5181
all 5182
imp 5160 5183
imp 5126 5184
imp 1899 5185
imp 1953 5186
imp 2008 5187
all 5188
all 5189
all 5190
all 5191
= 2737 4067
imp 5193 89
imp 2735 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 2731 5199
imp 5200 89
imp 2727 5201
imp 5202 89
= 2751 3887
imp 5204 89
imp 2735 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 2731 5210
imp 5211 89
imp 2749 5212
imp 5213 89
imp 3377 4507
imp 5214 5215
imp 5203 5216
imp 2725 5217
all 5218
all 5219
all 5220
all 5221
all 5222
all 5223
all 5224
all 5225
* 450 4067
+ 5227 1390
= 2737 5228
imp 5229 89
imp 2735 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 2731 5235
imp 5236 89
imp 2727 5237
imp 5238 89
= 2751 4415
imp 5240 89
imp 2735 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 2731 5246
imp 5247 89
imp 2749 5248
imp 5249 89
imp 5250 4508
imp 5239 5251
imp 2725 5252
all 5253
all 5254
all 5255
all 5256
all 5257
all 5258
all 5259
all 5260
imp 5261 3561
imp 5226 5262
imp 1899 5263
imp 1953 5264
imp 2008 5265
all 5266
all 5267
all 5268
all 5269
all 5270
= 2737 4235
imp 5272 89
imp 2735 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 2731 5278
imp 5279 89
imp 2727 5280
imp 5281 89
imp 2540 4374
imp 2593 5283
imp 2833 5284
imp 5285 89
imp 4577 5286
imp 5287 89
imp 5288 89
imp 4574 5289
imp 5290 89
imp 5291 89
imp 4570 5292
imp 5293 89
imp 5294 89
imp 4564 5295
imp 5296 89
imp 5297 89
imp 4561 5298
imp 5299 89
imp 2824 5300
imp 2812 5301
imp 2795 5302
imp 3377 5303
imp 3366 5304
imp 5282 5305
imp 2725 5306
all 5307
all 5308
all 5309
all 5310
all 5311
all 5312
all 5313
all 5314
* 450 4235
+ 5316 1390
= 2737 5317
imp 5318 89
imp 2735 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 2731 5324
imp 5325 89
imp 2727 5326
imp 5327 89
imp 2777 5303
imp 3455 5329
imp 5328 5330
imp 2725 5331
all 5332
all 5333
all 5334
all 5335
all 5336
all 5337
all 5338
all 5339
imp 5340 3561
imp 5315 5341
imp 1899 5342
imp 1953 5343
imp 2008 5344
all 5345
all 5346
all 5347
all 5348
all 5349
all 5350
* 4474 17
= 1 5352
imp 1446 5353
imp 2540 4476
imp 2593 5355
imp 2833 5356
imp 2540 4480
imp 2593 5358
imp 2833 5359
imp 5360 89
imp 5357 5361
imp 5362 89
imp 5363 89
imp 4654 5364
imp 5365 89
imp 5366 89
imp 4650 5367
imp 5368 89
imp 5369 89
imp 5354 5370
imp 5371 89
imp 5372 89
imp 4644 5373
imp 5374 89
imp 2824 5375
imp 2812 5376
imp 2795 5377
imp 3377 5378
imp 3366 5379
imp 3355 5380
imp 2725 5381
all 5382
all 5383
all 5384
all 5385
all 5386
all 5387
all 5388
all 5389
imp 2777 5378
imp 3455 5391
imp 3444 5392
imp 2725 5393
all 5394
all 5395
all 5396
all 5397
all 5398
all 5399
all 5400
all 5401
imp 5402 3561
imp 5390 5403
imp 1899 5404
imp 1953 5405
imp 2008 5406
all 5407
all 5408
all 5409
all 5410
all 5411
all 5412
all 5413
* 4645 5
= 1 5415
imp 1445 5416
* 4565 17
= 1 5418
imp 1446 5419
imp 2606 4646
imp 268 5421
imp 2593 5422
imp 2833 5423
imp 2540 4567
imp 2593 5425
imp 2833 5426
imp 5427 3402
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
imp 5432 89
imp 4719 5433
imp 5434 89
imp 5435 89
imp 5420 5436
imp 5437 89
imp 5438 89
imp 5417 5439
imp 5440 89
imp 2824 5441
imp 2812 5442
imp 2795 5443
imp 3377 5444
imp 3366 5445
imp 3355 5446
imp 2725 5447
all 5448
all 5449
all 5450
all 5451
all 5452
all 5453
all 5454
all 5455
imp 2777 5444
imp 3455 5457
imp 3444 5458
imp 2725 5459
all 5460
all 5461
all 5462
all 5463
all 5464
all 5465
all 5466
all 5467
imp 5468 3561
imp 5456 5469
imp 1899 5470
imp 1953 5471
imp 2008 5472
all 5473
all 5474
all 5475
all 5476
all 5477
all 5478
all 5479
all 5480
* 4714 5
= 1 5482
imp 1445 5483
v n29
= 1 5485
imp 269 5486
imp 268 5487
imp 2593 5488
imp 2833 5489
imp 2606 4715
imp 268 5491
imp 2593 5492
imp 2833 5493
imp 5494 3405
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 89
imp 3383 5500
imp 5501 89
imp 5502 89
imp 5484 5503
imp 5504 89
imp 2824 5505
imp 2812 5506
imp 2795 5507
imp 3377 5508
imp 3366 5509
imp 3355 5510
imp 2725 5511
all 5512
all 5513
all 5514
all 5515
all 5516
all 5517
all 5518
all 5519
imp 2777 5508
imp 3455 5521
imp 3444 5522
imp 2725 5523
all 5524
all 5525
all 5526
all 5527
all 5528
all 5529
all 5530
all 5531
imp 5532 3561
imp 5520 5533
imp 1899 5534
imp 1953 5535
imp 2008 5536
all 5537
all 5538
all 5539
all 5540
all 5541
all 5542
all 5543
all 5544
all 5545
v n30
= 1 5547
imp 269 5548
imp 268 5549
imp 2593 5550
imp 2833 5551
imp 5552 3408
imp 5553 89
imp 5554 89
imp 3383 5555
imp 5556 89
imp 5557 89
imp 3380 5558
imp 5559 89
imp 2824 5560
imp 2812 5561
imp 2795 5562
imp 3377 5563
imp 3366 5564
imp 3355 5565
imp 2725 5566
all 5567
all 5568
all 5569
all 5570
all 5571
all 5572
all 5573
all 5574
imp 2777 5563
imp 3455 5576
imp 3444 5577
imp 2725 5578
all 5579
all 5580
all 5581
all 5582
all 5583
all 5584
all 5585
all 5586
imp 5587 3561
imp 5575 5588
imp 1899 5589
imp 1953 5590
imp 2008 5591
all 5592
all 5593
all 5594
all 5595
all 5596
all 5597
all 5598
all 5599
all 5600
all 5601
spec 3577 1469 3613
spec 5602 1416 5603
spec 5546 935 5604
spec 5481 902 5605
spec 5414 757 5606
spec 5351 750 5607
spec 5271 359 5608
spec 5192 127 5609
spec 5092 112 5610
spec 4992 17 5611
spec 4911 5 5612
spec 4843 1 5613
mp 2008 5614 3613
mp 1953 5615 3613
mp 1899 5616 3613
mp 3431 5617 3613
mp 3467 5618 3613
intro 5619
gen 5620
mp 3617 4793 5621
mp 3589 3615 5622
intro 5623
intro 5624
intro 5625
intro 5626
intro 5627
intro 5628
intro 5629
intro 5630
gen 5631
gen 5632
gen 5633
gen 5634
gen 5635
gen 5636
gen 5637
gen 5638
gen 5639
gen 5640
gen 5641
intro 5642
= 380 1419
imp 5644 89
all 5645
imp 5646 89
+ 1424 112
= 17 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
imp 5655 89
imp 1413 5656
imp 5657 89
imp 5658 89
imp 466 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 2431 89
all 5670
imp 5671 89
spec 1047 450 3613
spec 5672 750 5673
= 127 5
= 254 2829
imp 5676 89
imp 253 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 301 5682
imp 5683 89
imp 297 5684
imp 5685 89
imp 5686 89
all 5687
= 254 2825
imp 5689 89
imp 253 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 301 5695
imp 5696 89
imp 297 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
spec 309 2752 3613
spec 5702 1 5703
= 359 17
= 1070 2829
imp 5706 89
imp 278 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 274 5712
imp 5713 89
imp 1069 5714
imp 5715 89
imp 5716 89
all 5717
spec 5702 5 5703
= 750 112
imp 1328 191
= 396 2829
imp 5722 89
imp 394 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 610 5728
imp 5729 89
imp 5721 5730
imp 5731 89
imp 5732 89
all 5733
spec 5702 17 5703
= 757 127
imp 2824 89
all 5737
imp 269 2569
= 337 359
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 336 5744
imp 5745 89
imp 301 5746
imp 5747 89
imp 5739 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
spec 352 17 3613
spec 5753 450 5754
= 902 359
= 935 750
= 1416 757
= 1469 1
= 169 2834
imp 5760 89
all 5761
imp 5762 89
imp 5763 1410
all 5764
all 5765
s 2829
* 5767 5
s 5768
= 2701 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 935
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
imp 5782 89
imp 5766 5783
imp 5784 89
imp 5785 89
imp 466 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
= 757 902
imp 1689 5795
= 1415 450
imp 5797 89
all 5798
imp 5799 89
+ 1700 902
= 5801 935
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 1695 5808
imp 5809 89
imp 5796 5810
imp 5811 89
= 935 0
= 902 0
imp 5813 5814
= 219 1416
imp 5816 89
all 5817
imp 5818 89
= 7 1469
imp 5820 89
all 5821
imp 5822 89
* 1416 935
+ 5824 1
= 5825 4917
imp 5826 89
imp 5823 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5819 5832
imp 5833 89
imp 5815 5834
imp 5835 89
s 2834
= 169 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 1410
all 5842
all 5843
s 1390
+ 5845 1
s 5767
* 5847 5
s 5848
= 5846 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 1390
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
imp 5862 89
imp 5844 5863
imp 5864 89
imp 5865 89
imp 466 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
s 3384
= 169 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 1410
all 5880
all 5881
+ 3235 1
s 2825
s 5884
* 5885 5
s 5886
= 5883 5887
imp 5888 89
all 5889
imp 5890 89
* 1 5887
+ 5892 1648
= 17 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5891 5898
imp 5899 89
imp 5900 89
imp 5882 5901
imp 5902 89
imp 5903 89
imp 466 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
= 1416 0
imp 5913 5813
= 219 1469
imp 5915 89
all 5916
imp 5917 89
= 7 1390
imp 5919 89
all 5920
imp 5921 89
* 1469 1416
+ 5923 1
+ 4281 2829
= 5924 5925
imp 5926 89
imp 5922 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5918 5932
imp 5933 89
imp 5914 5934
imp 5935 89
= 902 935
imp 1689 5937
= 2701 450
imp 5939 89
all 5940
imp 5941 89
+ 1700 935
= 5943 1416
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 1695 5950
imp 5951 89
imp 5938 5952
imp 5953 89
= 169 3384
imp 5955 89
all 5956
imp 5957 89
imp 5958 1410
all 5959
all 5960
+ 1417 1
* 5884 5
s 5963
= 5962 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 1416
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 89
imp 5961 5978
imp 5979 89
imp 5980 89
imp 466 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
= 757 0
imp 5990 1446
= 219 902
imp 5992 89
all 5993
imp 5994 89
= 7 935
imp 5996 89
all 5997
imp 5998 89
* 902 359
+ 6000 1
= 6001 3708
imp 6002 89
imp 5999 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 5995 6008
imp 6009 89
imp 5991 6010
imp 6011 89
imp 1689 2569
= 1754 359
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 1753 6018
imp 6019 89
imp 1695 6020
imp 6021 89
imp 6013 6022
imp 6023 89
= 902 1
imp 6024 6025
imp 6012 6026
imp 5989 6027
imp 5954 6028
imp 5936 6029
imp 5912 6030
s 3708
= 169 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 1410
all 6037
all 6038
s 2752
+ 6040 1
s 5837
* 6042 5
s 6043
= 6041 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 2752
= 17 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
imp 6057 89
imp 6039 6058
imp 6059 89
imp 6060 89
imp 466 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 1469 0
imp 6070 5913
= 219 1390
imp 6072 89
all 6073
imp 6074 89
= 7 1648
imp 6076 89
all 6077
imp 6078 89
* 1390 1469
+ 6080 1
+ 4414 2825
= 6081 6082
imp 6083 89
imp 6079 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6075 6089
imp 6090 89
imp 6071 6091
imp 6092 89
= 935 1416
imp 1689 6094
= 5962 450
imp 6096 89
all 6097
imp 6098 89
+ 1700 1416
= 6100 1469
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 1695 6107
imp 6108 89
imp 6095 6109
imp 6110 89
= 169 3708
imp 6112 89
all 6113
imp 6114 89
imp 6115 1410
all 6116
all 6117
+ 3243 1
* 5837 5
s 6120
= 6119 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 1469
= 17 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
imp 6134 89
imp 6118 6135
imp 6136 89
imp 6137 89
imp 466 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 5814 269
= 219 935
imp 6148 89
all 6149
imp 6150 89
= 7 1416
imp 6152 89
all 6153
imp 6154 89
* 935 17
+ 6156 1
= 6157 3887
imp 6158 89
imp 6155 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6151 6164
imp 6165 89
imp 6147 6166
imp 6167 89
= 935 1
imp 1765 6169
imp 6168 6170
imp 6146 6171
imp 6111 6172
imp 6093 6173
imp 6069 6174
all 6175
s 3887
= 169 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 1410
all 6182
all 6183
s 1639
+ 6185 1
s 5875
* 6187 5
s 6188
= 6186 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 1639
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
imp 6202 89
imp 6184 6203
imp 6204 89
imp 6205 89
imp 466 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
= 1390 0
imp 6215 6070
= 219 1648
imp 6217 89
all 6218
imp 6219 89
= 7 2752
imp 6221 89
all 6222
imp 6223 89
* 1648 1390
+ 6225 1
+ 5227 2834
= 6226 6227
imp 6228 89
imp 6224 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6220 6234
imp 6235 89
imp 6216 6236
imp 6237 89
= 1416 1469
imp 1689 6239
= 6119 450
imp 6241 89
all 6242
imp 6243 89
+ 1700 1469
= 6245 1390
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6244 6250
imp 6251 89
imp 1695 6252
imp 6253 89
imp 6240 6254
imp 6255 89
= 169 3887
imp 6257 89
all 6258
imp 6259 89
imp 6260 1410
all 6261
all 6262
* 5875 5
s 6264
= 1589 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 359
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6278 89
imp 6263 6279
imp 6280 89
imp 6281 89
imp 466 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
= 280 4067
imp 6291 89
imp 278 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 274 6297
imp 6298 89
imp 270 6299
imp 6300 89
= 1416 1
imp 1765 6302
imp 6301 6303
imp 6290 6304
imp 6256 6305
imp 6238 6306
imp 6214 6307
all 6308
all 6309
s 4067
= 169 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 1410
all 6316
all 6317
+ 5767 1
s 6032
* 6320 5
s 6321
= 6319 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 2829
= 17 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6335 89
imp 6318 6336
imp 6337 89
imp 6338 89
imp 466 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
= 1648 0
imp 6348 6215
= 219 2752
imp 6350 89
all 6351
imp 6352 89
= 7 1639
imp 6354 89
all 6355
imp 6356 89
* 2752 1648
+ 6358 1
+ 5316 3384
= 6359 6360
imp 6361 89
imp 6357 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6353 6367
imp 6368 89
imp 6349 6369
imp 6370 89
= 112 1390
imp 1689 6372
= 1701 1648
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 1699 6378
imp 6379 89
imp 1695 6380
imp 6381 89
imp 6373 6382
imp 6383 89
= 169 4067
imp 6385 89
all 6386
imp 6387 89
imp 6388 1410
all 6389
all 6390
* 6032 5
s 6392
= 1589 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 359
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6406 89
imp 6391 6407
imp 6408 89
imp 6409 89
imp 466 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
= 280 4235
imp 6419 89
imp 278 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 274 6425
imp 6426 89
imp 270 6427
imp 6428 89
imp 6429 1767
imp 6418 6430
imp 6384 6431
imp 6371 6432
imp 6347 6433
all 6434
all 6435
all 6436
s 4235
= 169 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 1410
all 6443
all 6444
+ 5884 1
s 6177
* 6447 5
s 6448
= 6446 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 2825
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6462 89
imp 6445 6463
imp 6464 89
imp 6465 89
imp 466 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
= 2752 0
imp 6475 1446
= 219 1639
imp 6477 89
all 6478
imp 6479 89
= 7 2829
imp 6481 89
all 6482
imp 6483 89
* 1639 359
+ 6485 1
* 450 4368
+ 6487 3708
= 6486 6488
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6480 6495
imp 6496 89
imp 6476 6497
imp 6498 89
= 169 4235
imp 6500 89
all 6501
imp 6502 89
imp 6503 1410
all 6504
all 6505
* 6177 5
s 6507
= 1589 6508
imp 6509 89
all 6510
imp 6511 89
* 1 6508
+ 6513 359
= 17 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6512 6519
imp 6520 89
imp 6521 89
imp 6506 6522
imp 6523 89
imp 6524 89
imp 466 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
= 280 4368
imp 6534 89
imp 278 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 274 6540
imp 6541 89
imp 270 6542
imp 6543 89
imp 6544 1767
imp 6533 6545
imp 1712 6546
imp 6499 6547
imp 6474 6548
all 6549
all 6550
all 6551
all 6552
s 4368
= 169 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 1410
all 6559
all 6560
s 6311
* 6562 5
s 6563
= 1415 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 902
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
imp 6577 89
imp 6561 6578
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
* 450 4474
+ 6590 3887
= 1457 6591
imp 6592 89
imp 1455 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 1451 6598
imp 6599 89
imp 1447 6600
imp 6601 89
= 169 4368
imp 6603 89
all 6604
imp 6605 89
imp 6606 1410
all 6607
all 6608
* 6311 5
s 6610
= 1589 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 359
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 89
imp 6609 6625
imp 6626 89
imp 6627 89
imp 466 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 280 4474
imp 6637 89
imp 278 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 274 6643
imp 6644 89
imp 270 6645
imp 6646 89
imp 6647 1767
imp 6636 6648
imp 1712 6649
imp 6602 6650
imp 6589 6651
all 6652
all 6653
all 6654
all 6655
all 6656
+ 1639 1
= 6658 51
imp 6659 89
all 6660
imp 6661 89
+ 2829 1
= 6663 51
imp 6664 89
all 6665
imp 6666 89
s 4474
= 169 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 1410
all 6673
all 6674
s 6438
* 6676 5
s 6677
= 1415 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 902
= 17 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
imp 6691 89
imp 6675 6692
imp 6693 89
imp 6694 89
imp 466 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
+ 3272 4067
= 1457 6704
imp 6705 89
imp 1455 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 1451 6711
imp 6712 89
imp 1447 6713
imp 6714 89
= 169 4474
imp 6716 89
all 6717
imp 6718 89
imp 6719 1410
all 6720
all 6721
* 6438 5
s 6723
= 1589 6724
imp 6725 89
all 6726
imp 6727 89
* 1 6724
+ 6729 359
= 17 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
imp 6737 89
imp 6722 6738
imp 6739 89
imp 6740 89
imp 466 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 3330
imp 1712 6750
imp 6715 6751
imp 6703 6752
all 6753
all 6754
all 6755
all 6756
all 6757
all 6758
imp 6667 6759
s 4565
= 169 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 1410
all 6766
all 6767
s 6554
* 6769 5
s 6770
= 1415 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 902
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
imp 6784 89
imp 6768 6785
imp 6786 89
imp 6787 89
imp 466 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
= 169 4565
imp 6797 89
all 6798
imp 6799 89
imp 6800 1410
all 6801
all 6802
* 6554 5
s 6804
= 1589 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 359
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
imp 6818 89
imp 6803 6819
imp 6820 89
imp 6821 89
imp 466 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 3330
imp 1712 6831
imp 3284 6832
imp 6796 6833
all 6834
all 6835
all 6836
all 6837
all 6838
all 6839
imp 1899 6840
all 6841
spec 3343 1648 3613
spec 6842 2752 6843
spec 6760 2834 6844
mp 6662 6845 3613
spec 6657 935 6846
spec 6553 902 6847
spec 6437 757 6848
spec 6310 750 6849
spec 6176 112 6850
spec 6031 1 6851
mp 5874 6852 3613
mp 5836 6853 3613
mp 5812 6854 3613
mp 5794 6855 3613
mp 5114 6856 3613
mp 2824 6857 3613
refl 757
law 6859
subst 2601 757 1 6858 6860
= 1416 4362
imp 1445 6862
= 1416 4365
imp 1446 6864
= 1416 4368
imp 269 6866
imp 268 6867
imp 2593 6868
imp 2833 6869
= 1416 4235
imp 2606 6871
imp 268 6872
imp 2593 6873
imp 2833 6874
= 1416 4067
imp 269 6876
imp 2540 6877
imp 2593 6878
imp 2833 6879
= 1416 3887
imp 2606 6881
imp 2540 6882
imp 2593 6883
imp 2833 6884
imp 6885 89
imp 6880 6886
imp 6887 89
imp 6888 89
imp 6875 6889
imp 6890 89
imp 6891 89
imp 6870 6892
imp 6893 89
imp 6894 89
imp 6865 6895
imp 6896 89
imp 6897 89
imp 6863 6898
imp 6899 89
= 1469 4562
imp 2726 6901
* 4235 112
= 1469 6903
imp 1445 6904
imp 2726 89
= 1469 4474
imp 268 6907
imp 1328 6908
imp 2833 6909
imp 6906 6910
= 1469 4368
imp 2540 6912
imp 1328 6913
imp 2833 6914
imp 6906 6915
= 1469 4235
imp 268 6917
imp 2544 6918
imp 2833 6919
imp 6906 6920
= 1469 4067
imp 2540 6922
imp 2544 6923
imp 2833 6924
imp 6906 6925
imp 6926 89
imp 6921 6927
imp 6928 89
imp 6929 89
imp 6916 6930
imp 6931 89
imp 6932 89
imp 6911 6933
imp 6934 89
imp 6935 89
imp 6905 6936
imp 6937 89
imp 6938 89
imp 6902 6939
imp 6940 89
imp 2726 4563
= 1 6903
imp 1445 6943
imp 268 4475
imp 1328 6945
imp 2833 6946
imp 6906 6947
imp 2540 4369
imp 1328 6949
imp 2833 6950
imp 6906 6951
imp 268 4236
imp 2544 6953
imp 2833 6954
imp 6906 6955
imp 2540 4068
imp 2544 6957
imp 2833 6958
imp 6906 6959
imp 6960 89
imp 6956 6961
imp 6962 89
imp 6963 89
imp 6952 6964
imp 6965 89
imp 6966 89
imp 6948 6967
imp 6968 89
imp 6969 89
imp 6944 6970
imp 6971 89
imp 6972 89
imp 6942 6973
imp 6974 89
imp 6975 5759
imp 6941 6976
imp 1953 6977
imp 2008 6978
* 4474 112
= 5 6980
imp 5990 6981
* 4368 127
= 5 6983
imp 2726 6984
imp 5990 89
= 5 4565
imp 1328 6987
imp 1446 6988
imp 6906 6989
imp 6986 6990
= 5 4474
imp 2544 6992
imp 1446 6993
imp 6906 6994
imp 6986 6995
= 5 4368
imp 1328 6997
imp 3803 6998
imp 6906 6999
imp 6986 7000
= 5 4235
imp 2544 7002
imp 3803 7003
imp 6906 7004
imp 6986 7005
imp 7006 89
imp 7001 7007
imp 7008 89
imp 7009 89
imp 6996 7010
imp 7011 89
imp 7012 89
imp 6991 7013
imp 7014 89
imp 7015 89
imp 6985 7016
imp 7017 89
imp 7018 89
imp 6982 7019
imp 7020 89
= 1 6980
imp 5990 7022
= 1 6983
imp 2726 7024
imp 1328 4566
imp 1446 7026
imp 6906 7027
imp 6986 7028
imp 2544 4475
imp 1446 7030
imp 6906 7031
imp 6986 7032
imp 1328 4369
imp 3803 7034
imp 6906 7035
imp 6986 7036
imp 2544 4236
imp 3803 7038
imp 6906 7039
imp 6986 7040
imp 7041 89
imp 7037 7042
imp 7043 89
imp 7044 89
imp 7033 7045
imp 7046 89
imp 7047 89
imp 7029 7048
imp 7049 89
imp 7050 89
imp 7025 7051
imp 7052 89
imp 7053 89
imp 7023 7054
imp 7055 89
imp 7056 104
imp 7021 7057
imp 2008 7058
imp 2248 7059
all 7060
= 5 5418
imp 5814 7062
* 4474 359
= 5 7064
imp 5990 7065
imp 5814 89
= 5 4645
imp 268 7068
imp 1445 7069
imp 6986 7070
imp 7067 7071
imp 2540 6987
imp 1445 7073
imp 6986 7074
imp 7067 7075
= 359 51
imp 268 6992
imp 7077 7078
imp 6986 7079
imp 7067 7080
imp 2540 6997
imp 7077 7082
imp 6986 7083
imp 7067 7084
imp 7085 89
imp 7081 7086
imp 7087 89
imp 7088 89
imp 7076 7089
imp 7090 89
imp 7091 89
imp 7072 7092
imp 7093 89
imp 7094 89
imp 7066 7095
imp 7096 89
imp 7097 89
imp 7063 7098
imp 7099 89
imp 5814 5419
= 1 7064
imp 5990 7102
imp 268 4646
imp 1445 7104
imp 6986 7105
imp 7067 7106
imp 2540 4566
imp 1445 7108
imp 6986 7109
imp 7067 7110
imp 7077 6945
imp 6986 7112
imp 7067 7113
imp 7077 6949
imp 6986 7115
imp 7067 7116
imp 7117 89
imp 7114 7118
imp 7119 89
imp 7120 89
imp 7111 7121
imp 7122 89
imp 7123 89
imp 7107 7124
imp 7125 89
imp 7126 89
imp 7103 7127
imp 7128 89
imp 7129 89
imp 7101 7130
imp 7131 89
imp 7132 104
imp 7100 7133
imp 1953 7134
imp 4848 7135
all 7136
all 7137
* 4645 17
= 5 7139
imp 5813 7140
* 4565 112
= 5 7142
imp 5814 7143
imp 5813 89
= 5 4714
imp 268 7146
imp 1328 7147
imp 7067 7148
imp 7145 7149
imp 2540 7068
imp 1328 7151
imp 7067 7152
imp 7145 7153
imp 268 6987
imp 2544 7155
imp 7067 7156
imp 7145 7157
imp 2540 6992
imp 2544 7159
imp 7067 7160
imp 7145 7161
imp 7162 89
imp 7158 7163
imp 7164 89
imp 7165 89
imp 7154 7166
imp 7167 89
imp 7168 89
imp 7150 7169
imp 7170 89
imp 7171 89
imp 7144 7172
imp 7173 89
imp 7174 89
imp 7141 7175
imp 7176 89
= 1 7139
imp 5813 7178
= 1 7142
imp 5814 7180
imp 268 4715
imp 1328 7182
imp 7067 7183
imp 7145 7184
imp 2540 4646
imp 1328 7186
imp 7067 7187
imp 7145 7188
imp 268 4566
imp 2544 7190
imp 7067 7191
imp 7145 7192
imp 2540 4475
imp 2544 7194
imp 7067 7195
imp 7145 7196
imp 7197 89
imp 7193 7198
imp 7199 89
imp 7200 89
imp 7189 7201
imp 7202 89
imp 7203 89
imp 7185 7204
imp 7205 89
imp 7206 89
imp 7181 7207
imp 7208 89
imp 7209 89
imp 7179 7210
imp 7211 89
imp 7212 104
imp 7177 7213
imp 1953 7214
imp 2008 7215
all 7216
all 7217
all 7218
* 4714 17
= 5 7220
imp 5913 7221
* 4645 112
= 5 7223
imp 1446 7224
imp 5913 89
= 5 5485
imp 268 7227
imp 1328 7228
imp 2593 7229
imp 7226 7230
imp 2540 7146
imp 1328 7232
imp 2593 7233
imp 7226 7234
imp 2544 7069
imp 2593 7236
imp 7226 7237
imp 2544 7073
imp 2593 7239
imp 7226 7240
imp 7241 89
imp 7238 7242
imp 7243 89
imp 7244 89
imp 7235 7245
imp 7246 89
imp 7247 89
imp 7231 7248
imp 7249 89
imp 7250 89
imp 7225 7251
imp 7252 89
imp 7253 89
imp 7222 7254
imp 7255 89
= 1 7220
imp 5913 7257
= 1 7223
imp 1446 7259
imp 268 5486
imp 1328 7261
imp 2593 7262
imp 7226 7263
imp 2540 4715
imp 1328 7265
imp 2593 7266
imp 7226 7267
imp 2544 7104
imp 2593 7269
imp 7226 7270
imp 2544 7108
imp 2593 7272
imp 7226 7273
imp 7274 89
imp 7271 7275
imp 7276 89
imp 7277 89
imp 7268 7278
imp 7279 89
imp 7280 89
imp 7264 7281
imp 7282 89
imp 7283 89
imp 7260 7284
imp 7285 89
imp 7286 89
imp 7258 7287
imp 7288 89
imp 7289 104
imp 7256 7290
imp 1953 7291
imp 2008 7292
all 7293
all 7294
all 7295
all 7296
* 5485 17
= 5 7298
imp 1445 7299
* 4714 112
= 5 7301
imp 1446 7302
= 5 5547
imp 268 7304
imp 1328 7305
imp 2593 7306
imp 2833 7307
imp 2540 7227
imp 1328 7309
imp 2593 7310
imp 2833 7311
imp 2544 7147
imp 2593 7313
imp 2833 7314
imp 2544 7151
imp 2593 7316
imp 2833 7317
imp 7318 89
imp 7315 7319
imp 7320 89
imp 7321 89
imp 7312 7322
imp 7323 89
imp 7324 89
imp 7308 7325
imp 7326 89
imp 7327 89
imp 7303 7328
imp 7329 89
imp 7330 89
imp 7300 7331
imp 7332 89
= 1 7298
imp 1445 7334
= 1 7301
imp 1446 7336
imp 268 5548
imp 1328 7338
imp 2593 7339
imp 2833 7340
imp 2540 5486
imp 1328 7342
imp 2593 7343
imp 2833 7344
imp 2544 7182
imp 2593 7346
imp 2833 7347
imp 2544 7186
imp 2593 7349
imp 2833 7350
imp 7351 89
imp 7348 7352
imp 7353 89
imp 7354 89
imp 7345 7355
imp 7356 89
imp 7357 89
imp 7341 7358
imp 7359 89
imp 7360 89
imp 7337 7361
imp 7362 89
imp 7363 89
imp 7335 7364
imp 7365 89
imp 7366 104
imp 7333 7367
imp 1953 7368
imp 2008 7369
all 7370
all 7371
all 7372
all 7373
all 7374
* 5547 17
= 5 7376
imp 1445 7377
* 5485 112
= 5 7379
imp 1446 7380
v n31
= 5 7382
imp 268 7383
imp 1328 7384
imp 2593 7385
imp 2833 7386
imp 2540 7304
imp 1328 7388
imp 2593 7389
imp 2833 7390
imp 2544 7228
imp 2593 7392
imp 2833 7393
imp 7394 3086
imp 7395 89
imp 7396 89
imp 7391 7397
imp 7398 89
imp 7399 89
imp 7387 7400
imp 7401 89
imp 7402 89
imp 7381 7403
imp 7404 89
imp 7405 89
imp 7378 7406
imp 7407 89
= 1 7376
imp 1445 7409
= 1 7379
imp 1446 7411
= 1 7382
imp 268 7413
imp 1328 7414
imp 2593 7415
imp 2833 7416
imp 2540 5548
imp 1328 7418
imp 2593 7419
imp 2833 7420
imp 2544 7261
imp 2593 7422
imp 2833 7423
imp 7424 3119
imp 7425 89
imp 7426 89
imp 7421 7427
imp 7428 89
imp 7429 89
imp 7417 7430
imp 7431 89
imp 7432 89
imp 7412 7433
imp 7434 89
imp 7435 89
imp 7410 7436
imp 7437 89
imp 7438 104
imp 7408 7439
imp 1953 7440
imp 2008 7441
all 7442
all 7443
all 7444
all 7445
all 7446
all 7447
* 7382 17
= 5 7449
imp 1445 7450
v n32
= 5 7452
imp 268 7453
imp 1328 7454
imp 2593 7455
imp 2833 7456
imp 2540 7383
imp 1328 7458
imp 2593 7459
imp 2833 7460
imp 7461 3089
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
imp 7466 89
imp 3069 7467
imp 7468 89
imp 7469 89
imp 7451 7470
imp 7471 89
= 1 7449
imp 1445 7473
= 1 7452
imp 268 7475
imp 1328 7476
imp 2593 7477
imp 2833 7478
imp 2540 7413
imp 1328 7480
imp 2593 7481
imp 2833 7482
imp 7483 3122
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
imp 7488 89
imp 3104 7489
imp 7490 89
imp 7491 89
imp 7474 7492
imp 7493 89
imp 7494 104
imp 7472 7495
imp 1953 7496
imp 2008 7497
all 7498
all 7499
all 7500
all 7501
all 7502
all 7503
all 7504
v n33
= 5 7506
imp 268 7507
imp 1328 7508
imp 2593 7509
imp 2833 7510
imp 7511 3092
imp 7512 89
imp 7513 89
imp 3069 7514
imp 7515 89
imp 7516 89
imp 3066 7517
imp 7518 89
= 1 7506
imp 268 7520
imp 1328 7521
imp 2593 7522
imp 2833 7523
imp 7524 3125
imp 7525 89
imp 7526 89
imp 3104 7527
imp 7528 89
imp 7529 89
imp 3102 7530
imp 7531 89
imp 7532 104
imp 7519 7533
imp 1953 7534
imp 2008 7535
all 7536
all 7537
all 7538
all 7539
all 7540
all 7541
all 7542
all 7543
spec 3146 4368 3613
spec 7544 4235 7545
spec 7505 4067 7546
spec 7448 3887 7547
spec 7375 359 7548
spec 7297 127 7549
spec 7219 17 7550
spec 7138 5 7551
spec 7061 1416 7552
spec 6979 1 7553
= 358 6
imp 7555 89
all 7556
imp 7557 89
imp 7558 848
spec 217 17 3613
spec 7559 51 7560
mp 2792 3613 3613
intro 7562
intro 7563
mp 2794 3613 7564
intro 7565
dne 7566
spec 229 51 3613
mp 1695 7567 7568
mp 2783 3613 3613
intro 7570
intro 7571
mp 2790 7569 7572
intro 7573
dne 7574
mp 2783 7561 7575
mp 1953 7554 7576
= 380 6
imp 7578 89
all 7579
imp 7580 89
imp 7581 121
spec 217 5 3613
spec 7582 51 7583
mp 2809 3613 3613
intro 7585
intro 7586
mp 2811 3613 7587
intro 7588
dne 7589
mp 1695 7590 7568
mp 2800 3613 3613
intro 7592
intro 7593
mp 2807 7591 7594
intro 7595
dne 7596
mp 2800 7584 7597
mp 1899 7577 7598
= 6226 2834
imp 7600 89
imp 6224 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 6220 7606
imp 7607 89
imp 6216 7608
imp 7609 89
imp 6215 1446
* 1648 359
+ 7612 1
= 7613 5925
imp 7614 89
imp 6224 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 6220 7620
imp 7621 89
imp 7611 7622
imp 7623 89
imp 6215 1445
* 1648 750
+ 7626 1
= 7627 6082
imp 7628 89
imp 6224 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 6220 7634
imp 7635 89
imp 7625 7636
imp 7637 89
= 6186 5849
imp 7639 89
all 7640
imp 7641 89
+ 5854 1639
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 89
imp 5844 7651
imp 7652 89
imp 7653 89
imp 466 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 6319 5887
imp 7663 89
all 7664
imp 7665 89
+ 5892 2829
= 17 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 89
imp 5882 7675
imp 7676 89
imp 7677 89
imp 466 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 6348 2726
* 2752 757
+ 7688 1
= 7689 6227
imp 7690 89
imp 6357 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 6353 7696
imp 7697 89
imp 7687 7698
imp 7699 89
imp 6348 1445
* 2752 750
+ 7702 1
= 7703 6082
imp 7704 89
imp 6357 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 6353 7710
imp 7711 89
imp 7701 7712
imp 7713 89
= 6359 3384
imp 7715 89
imp 6357 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 6353 7721
imp 7722 89
imp 6349 7723
imp 7724 89
= 112 750
imp 1689 7726
= 1701 757
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 1699 7732
imp 7733 89
imp 1695 7734
imp 7735 89
imp 7727 7736
imp 7737 89
imp 1689 3798
= 1754 1648
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 1753 7744
imp 7745 89
imp 1695 7746
imp 7747 89
imp 7739 7748
imp 7749 89
imp 7750 6975
imp 2795 7751
imp 7738 7752
imp 7725 7753
imp 7714 7754
imp 7700 7755
imp 7686 7756
= 6446 6044
imp 7758 89
all 7759
imp 7760 89
+ 6049 2825
= 17 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7761 7767
imp 7768 89
imp 7769 89
imp 6039 7770
imp 7771 89
imp 7772 89
imp 466 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 6475 5990
* 1639 902
+ 7783 1
= 7784 6360
imp 7785 89
imp 6484 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 6480 7791
imp 7792 89
imp 7782 7793
imp 7794 89
imp 6475 2726
* 1639 757
+ 7797 1
= 7798 6227
imp 7799 89
imp 6484 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 6480 7805
imp 7806 89
imp 7796 7807
imp 7808 89
imp 6475 6348
* 1639 2752
+ 7811 1
= 7812 3708
imp 7813 89
imp 6484 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 6480 7819
imp 7820 89
imp 7810 7821
imp 7822 89
= 127 757
imp 1689 7824
= 1589 450
imp 7826 89
all 7827
imp 7828 89
+ 1700 359
= 7830 902
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7829 7835
imp 7836 89
imp 1695 7837
imp 7838 89
imp 7825 7839
imp 7840 89
imp 1689 2541
= 2801 757
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 2800 7847
imp 7848 89
imp 1695 7849
imp 7850 89
imp 7842 7851
imp 7852 89
imp 1689 3977
= 1754 2752
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 1753 7859
imp 7860 89
imp 1695 7861
imp 7862 89
imp 7854 7863
imp 7864 89
imp 5990 4560
imp 1446 4567
imp 6906 7867
imp 6986 7868
imp 1446 4571
imp 6906 7870
imp 6986 7871
imp 3803 4370
imp 6906 7873
imp 6986 7874
imp 3803 4374
imp 6906 7876
imp 6986 7877
imp 7878 89
imp 7875 7879
imp 7880 89
imp 7881 89
imp 7872 7882
imp 7883 89
imp 7884 89
imp 7869 7885
imp 7886 89
imp 7887 89
imp 7025 7888
imp 7889 89
imp 7890 89
imp 7866 7891
imp 7892 89
imp 7865 7893
imp 7853 7894
imp 7841 7895
imp 7823 7896
imp 7809 7897
imp 7795 7898
imp 7781 7899
all 7900
+ 5837 1
= 7902 6189
imp 7903 89
all 7904
imp 7905 89
+ 6194 2834
= 17 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7906 7912
imp 7913 89
imp 7914 89
imp 6184 7915
imp 7916 89
imp 7917 89
imp 466 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
= 1639 0
imp 7927 5814
= 219 2829
imp 7929 89
all 7930
imp 7931 89
= 7 2825
imp 7933 89
all 7934
imp 7935 89
* 2829 935
+ 7937 1
= 7938 6488
imp 7939 89
imp 7936 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7932 7945
imp 7946 89
imp 7928 7947
imp 7948 89
imp 7927 5990
* 2829 902
+ 7951 1
= 7952 6360
imp 7953 89
imp 7936 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7932 7959
imp 7960 89
imp 7950 7961
imp 7962 89
imp 7927 6475
* 2829 1639
+ 7965 1
= 7966 3887
imp 7967 89
imp 7936 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7932 7973
imp 7974 89
imp 7964 7975
imp 7976 89
= 17 902
imp 1689 7978
= 2784 935
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 2783 7984
imp 7985 89
imp 1695 7986
imp 7987 89
imp 7979 7988
imp 7989 89
imp 1689 2537
= 2801 902
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 2800 7996
imp 7997 89
imp 1695 7998
imp 7999 89
imp 7991 8000
imp 8001 89
imp 1689 4157
= 1754 1639
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 1753 8008
imp 8009 89
imp 1695 8010
imp 8011 89
imp 8003 8012
imp 8013 89
imp 5814 4643
imp 5990 5353
imp 6986 4648
imp 7067 8017
imp 6986 4652
imp 7067 8019
imp 6986 5355
imp 7067 8021
imp 6986 5358
imp 7067 8023
imp 8024 89
imp 8022 8025
imp 8026 89
imp 8027 89
imp 8020 8028
imp 8029 89
imp 8030 89
imp 8018 8031
imp 8032 89
imp 8033 89
imp 8016 8034
imp 8035 89
imp 8036 89
imp 8015 8037
imp 8038 89
imp 8014 8039
imp 8002 8040
imp 7990 8041
imp 7977 8042
imp 7963 8043
imp 7949 8044
imp 7926 8045
all 8046
all 8047
+ 5875 1
= 8049 6322
imp 8050 89
all 8051
imp 8052 89
+ 6327 3384
= 17 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
imp 8061 89
imp 6318 8062
imp 8063 89
imp 8064 89
imp 466 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
= 2829 0
imp 8074 5813
= 219 2825
imp 8076 89
all 8077
imp 8078 89
= 7 2834
imp 8080 89
all 8081
imp 8082 89
* 2825 1416
+ 8084 1
= 8085 6591
imp 8086 89
imp 8083 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8079 8092
imp 8093 89
imp 8075 8094
imp 8095 89
imp 8074 5814
* 2825 935
+ 8098 1
= 8099 6488
imp 8100 89
imp 8083 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8079 8106
imp 8107 89
imp 8097 8108
imp 8109 89
imp 8074 1328
* 2825 127
+ 8112 1
= 8113 4067
imp 8114 89
imp 8083 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8079 8120
imp 8121 89
imp 8111 8122
imp 8123 89
= 17 935
imp 1689 8125
= 2784 1416
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 2783 8131
imp 8132 89
imp 1695 8133
imp 8134 89
imp 8126 8135
imp 8136 89
imp 1689 3075
= 2801 935
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 2800 8143
imp 8144 89
imp 1695 8145
imp 8146 89
imp 8138 8147
imp 8148 89
imp 5813 5416
imp 7067 4717
imp 7145 8151
imp 7067 5422
imp 7145 8153
imp 7067 5425
imp 7145 8155
imp 2540 4571
imp 7067 8157
imp 7145 8158
imp 8159 89
imp 8156 8160
imp 8161 89
imp 8162 89
imp 8154 8163
imp 8164 89
imp 8165 89
imp 8152 8166
imp 8167 89
imp 8168 89
imp 7101 8169
imp 8170 89
imp 8171 89
imp 8150 8172
imp 8173 89
imp 2824 8174
imp 8149 8175
imp 8137 8176
imp 8124 8177
imp 8110 8178
imp 8096 8179
imp 8073 8180
all 8181
all 8182
all 8183
+ 6032 1
= 8185 6449
imp 8186 89
all 8187
imp 8188 89
+ 6454 3708
= 17 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
imp 8197 89
imp 6445 8198
imp 8199 89
imp 8200 89
imp 466 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
= 2825 0
imp 8210 5913
= 219 2834
imp 8212 89
all 8213
imp 8214 89
= 7 3384
imp 8216 89
all 8217
imp 8218 89
* 2834 1469
+ 8220 1
* 450 4565
+ 8222 4067
= 8221 8223
imp 8224 89
imp 8219 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8215 8230
imp 8231 89
imp 8211 8232
imp 8233 89
imp 8210 1446
* 2834 359
+ 8236 1
= 8237 6591
imp 8238 89
imp 8219 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8215 8244
imp 8245 89
imp 8235 8246
imp 8247 89
imp 8210 1328
* 2834 127
+ 8250 1
= 8251 4235
imp 8252 89
imp 8219 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8215 8258
imp 8259 89
imp 8249 8260
imp 8261 89
= 17 1416
imp 1689 8263
= 2784 1469
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 2783 8269
imp 8270 89
imp 1695 8271
imp 8272 89
imp 8264 8273
imp 8274 89
imp 5913 5483
imp 1446 7178
imp 7226 5489
imp 7226 5493
imp 2540 4647
imp 2593 8280
imp 7226 8281
imp 2540 4651
imp 2593 8283
imp 7226 8284
imp 8285 89
imp 8282 8286
imp 8287 89
imp 8288 89
imp 8279 8289
imp 8290 89
imp 8291 89
imp 8278 8292
imp 8293 89
imp 8294 89
imp 8277 8295
imp 8296 89
imp 8297 89
imp 8276 8298
imp 8299 89
imp 2824 8300
imp 2812 8301
imp 8275 8302
imp 8262 8303
imp 8248 8304
imp 8234 8305
imp 8209 8306
all 8307
all 8308
all 8309
all 8310
+ 6177 1
= 8312 6564
imp 8313 89
all 8314
imp 8315 89
+ 6569 3887
= 17 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8316 8322
imp 8323 89
imp 8324 89
imp 6561 8325
imp 8326 89
imp 8327 89
imp 466 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
= 2834 0
imp 8337 1445
= 219 3384
imp 8339 89
all 8340
imp 8341 89
= 7 3708
imp 8343 89
all 8344
imp 8345 89
* 3384 750
+ 8347 1
* 450 4645
+ 8349 4235
= 8348 8350
imp 8351 89
imp 8346 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8342 8357
imp 8358 89
imp 8338 8359
imp 8360 89
imp 8337 1446
* 3384 359
+ 8363 1
= 8364 8223
imp 8365 89
imp 8346 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8342 8371
imp 8372 89
imp 8362 8373
imp 8374 89
imp 8337 1328
* 3384 127
+ 8377 1
= 8378 4368
imp 8379 89
imp 8346 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8342 8385
imp 8386 89
imp 8376 8387
imp 8388 89
* 5485 5
= 1 8390
imp 1445 8391
imp 1446 7257
imp 2606 5486
imp 268 8394
imp 2593 8395
imp 2833 8396
imp 2540 4716
imp 2593 8398
imp 2833 8399
imp 2540 5421
imp 2593 8401
imp 2833 8402
imp 8403 89
imp 8400 8404
imp 8405 89
imp 8406 89
imp 8397 8407
imp 8408 89
imp 8409 89
imp 5552 8410
imp 8411 89
imp 8412 89
imp 8393 8413
imp 8414 89
imp 8415 89
imp 8392 8416
imp 8417 89
imp 2824 8418
imp 2812 8419
imp 2795 8420
imp 8389 8421
imp 8375 8422
imp 8361 8423
imp 8336 8424
all 8425
all 8426
all 8427
all 8428
all 8429
= 2701 6678
imp 8431 89
all 8432
imp 8433 89
+ 6683 935
= 17 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
imp 8442 89
imp 6675 8443
imp 8444 89
imp 8445 89
imp 466 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
* 450 4714
+ 8455 4368
= 2737 8456
imp 8457 89
imp 2735 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 2731 8463
imp 8464 89
imp 2727 8465
imp 8466 89
= 2751 8350
imp 8468 89
imp 2735 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 2731 8474
imp 8475 89
imp 2749 8476
imp 8477 89
= 2766 4474
imp 8479 89
imp 2735 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 2731 8485
imp 8486 89
imp 2764 8487
imp 8488 89
* 5547 5
= 1 8490
imp 1445 8491
imp 1446 7334
imp 269 7413
imp 268 8494
imp 2593 8495
imp 2833 8496
imp 2606 5548
imp 268 8498
imp 2593 8499
imp 2833 8500
imp 2540 5487
imp 2593 8502
imp 2833 8503
imp 2540 5491
imp 2593 8505
imp 2833 8506
imp 8507 89
imp 8504 8508
imp 8509 89
imp 8510 89
imp 8501 8511
imp 8512 89
imp 8513 89
imp 8497 8514
imp 8515 89
imp 8516 89
imp 8493 8517
imp 8518 89
imp 8519 89
imp 8492 8520
imp 8521 89
imp 2824 8522
imp 2812 8523
imp 2795 8524
imp 8489 8525
imp 8478 8526
imp 8467 8527
imp 8454 8528
all 8529
all 8530
all 8531
all 8532
all 8533
all 8534
* 450 5485
+ 8536 4474
= 2737 8537
imp 8538 89
imp 2735 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 2731 8544
imp 8545 89
imp 2727 8546
imp 8547 89
= 2751 8456
imp 8549 89
imp 2735 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 2731 8555
imp 8556 89
imp 2749 8557
imp 8558 89
= 2766 4565
imp 8560 89
imp 2735 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 2731 8566
imp 8567 89
imp 2764 8568
imp 8569 89
* 7382 5
= 1 8571
imp 1445 8572
imp 1446 7409
imp 269 7475
imp 268 8575
imp 2593 8576
imp 2833 8577
imp 2606 7413
imp 268 8579
imp 2593 8580
imp 2833 8581
imp 2540 5549
imp 2593 8583
imp 2833 8584
imp 2540 8394
imp 2593 8586
imp 2833 8587
imp 8588 89
imp 8585 8589
imp 8590 89
imp 8591 89
imp 8582 8592
imp 8593 89
imp 8594 89
imp 8578 8595
imp 8596 89
imp 8597 89
imp 8574 8598
imp 8599 89
imp 8600 89
imp 8573 8601
imp 8602 89
imp 2824 8603
imp 2812 8604
imp 2795 8605
imp 8570 8606
imp 8559 8607
imp 8548 8608
imp 2725 8609
all 8610
all 8611
all 8612
all 8613
all 8614
all 8615
all 8616
spec 8617 3235 3613
spec 8535 1390 8618
spec 8430 359 8619
spec 8311 127 8620
spec 8184 1469 8621
spec 8048 17 8622
spec 7901 5 8623
spec 7757 1416 8624
mp 7662 8625 3613
imp 191 2726
+ 970 1
= 8628 6227
imp 8629 89
imp 336 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 223 8635
imp 8636 89
imp 8627 8637
imp 8638 89
= 1648 1
* 750 450
* 757 450
= 8642 1
+ 750 750
= 1 3272
= 3272 1
+ 51 51
* 8647 750
* 8647 757
= 8649 1
* 51 750
+ 8651 8651
* 51 757
+ 8653 8653
= 8654 1
+ 750 8651
+ 757 8653
= 8657 4912
spec 56 750 3613
refl 8656
law 8660
subst 8658 8651 750 8659 8661
+ 1 8653
= 8654 8663
refl 8652
law 8665
subst 8664 8651 750 8659 8666
subst 8655 8656 8644 8662 8667
* 8647 1
+ 55 55
= 8669 8670
+ 51 5
* 8672 1
+ 55 59
= 8673 8674
all 8675
spec 80 51 3613
spec 8676 51 8677
spec 8671 750 8678
subst 8650 8652 8644 8668 8679
* 1 757
= 3272 8681
= 1 8647
= 8647 1
+ 51 0
s 8685
= 8686 193
add0 51
law 8688
refl 8686
law 8690
subst 8687 8685 51 8689 8691
addS 51 0
law 8693
subst 8684 8686 450 8692 8694
refl 8647
law 8696
subst 8683 8647 450 8695 8697
refl 2934
law 8699
subst 8682 450 8647 8698 8700
subst 8646 8648 8644 8680 8701
subst 8645 2934 8644 8702 8700
* 750 8647
* 757 8647
= 8705 1
* 750 51
+ 8707 8707
* 757 51
+ 8709 8709
= 8710 1
+ 750 8707
+ 757 8709
= 8713 4912
spec 53 750 3613
refl 8712
law 8716
subst 8714 8707 750 8715 8717
+ 1 8709
= 8710 8719
refl 8708
law 8721
subst 8720 8707 750 8715 8722
subst 8711 8712 8644 8718 8723
* 757 219
* 757 1
+ 8709 8726
= 8725 8727
* 902 8
* 902 5
* 902 1
+ 8730 8731
= 8729 8732
all 8733
spec 74 750 3613
spec 8734 51 8735
spec 8728 51 8736
subst 8706 8708 8644 8724 8737
= 8642 8726
refl 8641
law 8740
subst 8739 450 8647 8698 8741
subst 8643 8704 8644 8738 8742
subst 8643 8644 2934 8703 8743
= 380 5887
imp 8745 89
all 8746
imp 8747 89
+ 5892 112
= 17 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8756 89
imp 5882 8757
imp 8758 89
imp 8759 89
imp 466 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
= 1 8642
imp 8768 8769
imp 5989 8770
= 358 6121
imp 8772 89
all 8773
imp 8774 89
+ 6126 127
= 17 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
imp 8783 89
imp 6118 8784
imp 8785 89
imp 8786 89
imp 466 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
= 380 6044
imp 8796 89
all 8797
imp 8798 89
+ 6049 112
= 17 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8799 8805
imp 8806 89
imp 8807 89
imp 6039 8808
imp 8809 89
imp 8810 89
imp 466 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
= 1 1395
imp 8819 8820
imp 8795 8821
all 8822
imp 1162 1410
all 8824
all 8825
imp 8826 1233
imp 8827 89
imp 8828 89
imp 466 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 3152 1410
all 8838
all 8839
imp 8840 3172
imp 8841 89
imp 8842 89
imp 466 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 8820
imp 8837 8852
all 8853
all 8854
spec 3189 450 3613
spec 8855 1648 8856
spec 8823 750 8857
spec 8771 1390 8858
mp 5794 8859 3613
mp 7662 8860 3613
subst 8640 8641 2934 8744 8861
refl 1390
law 8863
subst 3977 1390 2934 8862 8864
+ 2825 1
= 8866 51
imp 8867 89
all 8868
imp 8869 89
+ 2834 1
= 8871 51
imp 8872 89
all 8873
imp 8874 89
imp 5990 191
+ 8730 1
= 8877 4067
imp 8878 89
imp 5999 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 5995 8884
imp 8885 89
imp 8876 8886
imp 8887 89
= 3272 0
imp 8889 191
= 219 3791
imp 8891 89
all 8892
imp 8893 89
= 7 3970
imp 8895 89
all 8896
imp 8897 89
* 3791 5
+ 8899 1
= 8900 6227
imp 8901 89
imp 8898 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8894 8907
imp 8908 89
imp 8890 8909
imp 8910 89
imp 8888 8911
imp 5995 8912
imp 8875 8913
+ 3384 1
= 8915 51
imp 8916 89
all 8917
imp 8918 89
= 254 4235
imp 8920 89
imp 253 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 301 8926
imp 8927 89
imp 297 8928
imp 8929 89
= 3214 6360
imp 8931 89
imp 3212 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 3207 8937
imp 8938 89
imp 3203 8939
imp 8940 89
imp 8930 8941
imp 301 8942
imp 8919 8943
all 8944
= 254 4368
imp 8946 89
imp 253 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 301 8952
imp 8953 89
imp 297 8954
imp 8955 89
+ 6487 112
= 3214 8957
imp 8958 89
imp 3212 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 3207 8964
imp 8965 89
imp 3203 8966
imp 8967 89
imp 8956 8968
imp 301 8969
imp 1953 8970
all 8971
all 8972
spec 3233 3708 3613
spec 8973 2829 8974
spec 8945 750 8975
spec 8914 359 8976
mp 8870 8977 3613
= 380 5964
imp 8979 89
all 8980
imp 8981 89
+ 5969 112
= 17 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8982 8988
imp 8989 89
imp 8990 89
imp 5961 8991
imp 8992 89
imp 8993 89
imp 466 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 223
imp 2431 223
all 9004
spec 1388 450 3613
mp 1695 9006 7568
spec 9005 1648 9007
spec 9003 750 9008
mp 5794 9009 3613
mp 2731 8978 9010
mp 4361 9011 3613
subst 8639 2934 1390 8865 9012
mp 7638 8626 9013
imp 191 1445
+ 1088 1
= 9016 6082
imp 9017 89
imp 336 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 223 9023
imp 9024 89
imp 9015 9025
imp 9026 89
= 8877 3887
imp 9028 89
imp 5999 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 5995 9034
imp 9035 89
imp 8876 9036
imp 9037 89
= 8900 6082
imp 9039 89
imp 8898 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 8894 9045
imp 9046 89
imp 8890 9047
imp 9048 89
imp 9038 9049
imp 5995 9050
imp 8870 9051
= 254 4067
imp 9053 89
imp 253 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 301 9059
imp 9060 89
imp 297 9061
imp 9062 89
= 3214 6227
imp 9064 89
imp 3212 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 3207 9070
imp 9071 89
imp 3203 9072
imp 9073 89
imp 9063 9074
imp 301 9075
imp 8875 9076
all 9077
+ 5316 112
= 3214 9079
imp 9080 89
imp 3212 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 3207 9086
imp 9087 89
imp 3203 9088
imp 9089 89
imp 8930 9090
imp 301 9091
imp 1953 9092
all 9093
all 9094
spec 3233 3384 3613
spec 9095 1639 9096
spec 9078 750 9097
spec 9052 127 9098
mp 6667 9099 3613
mp 2731 9100 9010
mp 5103 9101 3613
subst 9027 2934 1390 8865 9102
mp 7624 9014 9103
mp 7610 9104 3613
mp 2795 9105 3613
mp 2812 9106 3613
mp 6256 9107 3613
mp 6900 7599 9108
imp 5990 2726
* 902 757
+ 9111 1
= 9112 4067
imp 9113 89
imp 5999 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 5995 9119
imp 9120 89
imp 9110 9121
imp 9122 89
imp 5990 1445
* 902 750
+ 9125 1
= 9126 3887
imp 9127 89
imp 5999 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 5995 9133
imp 9134 89
imp 9124 9135
imp 9136 89
imp 6024 6975
imp 2795 9138
imp 7738 9139
imp 6012 9140
imp 9137 9141
imp 9123 9142
imp 5989 9143
imp 5814 5990
* 935 902
+ 9146 1
= 9147 4235
imp 9148 89
imp 6155 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 6151 9154
imp 9155 89
imp 9145 9156
imp 9157 89
imp 5814 2726
* 935 757
+ 9160 1
= 9161 4067
imp 9162 89
imp 6155 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 6151 9168
imp 9169 89
imp 9159 9170
imp 9171 89
imp 5814 1445
* 935 750
+ 9174 1
= 9175 3887
imp 9176 89
imp 6155 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 6151 9182
imp 9183 89
imp 9173 9184
imp 9185 89
imp 1689 2566
= 1754 750
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 1753 9192
imp 9193 89
imp 1695 9194
imp 9195 89
imp 9187 9196
imp 9197 89
imp 9198 7893
imp 7853 9199
imp 7841 9200
imp 9186 9201
imp 9172 9202
imp 9158 9203
imp 6146 9204
all 9205
= 5846 6265
imp 9207 89
all 9208
imp 9209 89
+ 6270 1390
= 17 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9210 9216
imp 9217 89
imp 9218 89
imp 6263 9219
imp 9220 89
imp 9221 89
imp 466 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
= 5825 4368
imp 9231 89
imp 5823 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 5819 9237
imp 9238 89
imp 5815 9239
imp 9240 89
imp 5813 5990
* 1416 902
+ 9243 1
= 9244 4235
imp 9245 89
imp 5823 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 5819 9251
imp 9252 89
imp 9242 9253
imp 9254 89
imp 5813 2726
* 1416 757
+ 9257 1
= 9258 4067
imp 9259 89
imp 5823 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 5819 9265
imp 9266 89
imp 9256 9267
imp 9268 89
imp 1689 2563
= 1754 757
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 1753 9275
imp 9276 89
imp 1695 9277
imp 9278 89
imp 9270 9279
imp 9280 89
imp 9281 8039
imp 8002 9282
imp 7990 9283
imp 9269 9284
imp 9255 9285
imp 9241 9286
imp 9230 9287
all 9288
all 9289
= 5883 6393
imp 9291 89
all 9292
imp 9293 89
+ 6398 1648
= 17 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 9302 89
imp 6391 9303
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
= 5924 4474
imp 9315 89
imp 5922 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 5918 9321
imp 9322 89
imp 5914 9323
imp 9324 89
imp 5913 5814
* 1469 935
+ 9327 1
= 9328 4368
imp 9329 89
imp 5922 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 5918 9335
imp 9336 89
imp 9326 9337
imp 9338 89
imp 5913 1328
* 1469 127
+ 9341 1
= 9342 4235
imp 9343 89
imp 5922 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 5918 9349
imp 9350 89
imp 9340 9351
imp 9352 89
imp 9353 8177
imp 9339 9354
imp 9325 9355
imp 9314 9356
all 9357
all 9358
all 9359
= 6041 6508
imp 9361 89
all 9362
imp 9363 89
+ 6513 2752
= 17 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 9364 9370
imp 9371 89
imp 9372 89
imp 6506 9373
imp 9374 89
imp 9375 89
imp 466 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
= 6081 4565
imp 9385 89
imp 6079 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 6075 9391
imp 9392 89
imp 6071 9393
imp 9394 89
imp 6070 1446
* 1390 359
+ 9397 1
= 9398 4474
imp 9399 89
imp 6079 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 6075 9405
imp 9406 89
imp 9396 9407
imp 9408 89
imp 6070 1328
* 1390 127
+ 9411 1
= 9412 4368
imp 9413 89
imp 6079 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 6075 9419
imp 9420 89
imp 9410 9421
imp 9422 89
imp 9423 8303
imp 9409 9424
imp 9395 9425
imp 9384 9426
all 9427
all 9428
all 9429
all 9430
= 6186 6611
imp 9432 89
all 9433
imp 9434 89
+ 6616 1639
= 17 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9435 9441
imp 9442 89
imp 9443 89
imp 6609 9444
imp 9445 89
imp 9446 89
imp 466 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
= 7627 4645
imp 9456 89
imp 6224 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 6220 9462
imp 9463 89
imp 7625 9464
imp 9465 89
= 7613 4565
imp 9467 89
imp 6224 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 6220 9473
imp 9474 89
imp 7611 9475
imp 9476 89
imp 6215 1328
* 1648 127
+ 9479 1
= 9480 4474
imp 9481 89
imp 6224 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 6220 9487
imp 9488 89
imp 9478 9489
imp 9490 89
imp 9491 8421
imp 9477 9492
imp 9466 9493
imp 9455 9494
all 9495
all 9496
all 9497
all 9498
all 9499
= 2701 6724
imp 9501 89
all 9502
imp 9503 89
+ 6729 935
= 17 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9504 9510
imp 9511 89
imp 9512 89
imp 6722 9513
imp 9514 89
imp 9515 89
imp 466 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
= 2737 4714
imp 9525 89
imp 2735 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 2731 9531
imp 9532 89
imp 2727 9533
imp 9534 89
= 2751 4645
imp 9536 89
imp 2735 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 2731 9542
imp 9543 89
imp 2749 9544
imp 9545 89
imp 8570 8525
imp 9546 9547
imp 9535 9548
imp 9524 9549
all 9550
all 9551
all 9552
all 9553
all 9554
all 9555
= 2737 5485
imp 9557 89
imp 2735 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 2731 9563
imp 9564 89
imp 2727 9565
imp 9566 89
= 2751 4714
imp 9568 89
imp 2735 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 2731 9574
imp 9575 89
imp 2749 9576
imp 9577 89
= 2766 4645
imp 9579 89
imp 2735 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 2731 9585
imp 9586 89
imp 2764 9587
imp 9588 89
imp 9589 8606
imp 9578 9590
imp 9567 9591
imp 2725 9592
all 9593
all 9594
all 9595
all 9596
all 9597
all 9598
all 9599
spec 9600 1648 3613
spec 9556 750 9601
spec 9500 359 9602
spec 9431 127 9603
spec 9360 112 9604
spec 9290 17 9605
spec 9206 5 9606
spec 9144 1 9607
mp 5794 9608 3613
mp 4361 9609 3613
mp 5103 9610 3613
mp 5114 9611 3613
mp 2795 9612 3613
mp 2812 9613 3613
mp 2824 9614 3613
mp 4398 9109 9615
subst 5759 1 757 6861 9616
mp 5758 3613 9617
intro 9618
gen 9619
mp 5738 5755 9620
intro 9621
dne 9622
mp 5757 3613 9623
intro 9624
gen 9625
mp 5738 5755 9626
intro 9627
dne 9628
mp 5756 3613 9629
intro 9630
gen 9631
mp 5738 5755 9632
intro 9633
dne 9634
mp 5736 3613 9635
intro 9636
gen 9637
mp 5734 5735 9638
intro 9639
dne 9640
mp 5720 3613 9641
intro 9642
gen 9643
mp 5718 5719 9644
intro 9645
dne 9646
mp 5705 3613 9647
intro 9648
gen 9649
mp 5688 5704 9650
intro 9651
dne 9652
mp 5675 3613 9653
intro 9654
gen 9655
mp 5669 5674 9656
intro 9657
dne 9658
intro 9659
intro 9660
intro 9661
intro 9662
intro 9663
intro 9664
gen 9665
gen 9666
gen 9667
gen 9668
gen 9669
gen 9670
intro 9671
intro 9672
intro 9673
intro 9674
intro 9675
gen 9676
gen 9677
gen 9678
gen 9679
gen 9680
gen 9681
gen 9682
gen 9683
gen 9684
gen 9685
gen 9686
gen 9687
mp 3578 5643 9688
intro 9689
imp 1689 401
= 1701 17
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 1699 9696
imp 9697 89
imp 1695 9698
imp 9699 89
imp 9691 9700
imp 9701 89
= 127 17
imp 1689 9703
= 7830 112
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 7829 9709
imp 9710 89
imp 1695 9711
imp 9712 89
imp 9704 9713
imp 9714 89
imp 1689 331
= 1754 112
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 1753 9721
imp 9722 89
imp 1695 9723
imp 9724 89
imp 9716 9725
imp 9726 89
imp 9727 3610
imp 9715 9728
imp 1689 1049
= 2801 127
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 2800 9735
imp 9736 89
imp 1695 9737
imp 9738 89
imp 9730 9739
imp 9740 89
imp 2824 104
imp 9741 9742
all 9743
imp 268 2548
= 1051 359
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 952 9750
imp 9751 89
imp 274 9752
imp 9753 89
imp 9745 9754
imp 9755 89
imp 268 2569
= 314 359
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 253 9762
imp 9763 89
imp 274 9764
imp 9765 89
imp 9757 9766
imp 9767 89
imp 9768 104
imp 9756 9769
all 9770
all 9771
spec 1067 5 3613
spec 9772 450 9773
spec 9744 112 9774
spec 9729 1 9775
imp 1689 3610
= 7830 5
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 7829 9782
imp 9783 89
imp 1695 9784
imp 9785 89
imp 9777 9786
imp 9787 89
imp 1445 269
+ 2598 1
= 9790 3273
imp 9791 89
imp 1455 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 1451 9797
imp 9798 89
imp 9789 9799
imp 9800 89
+ 3791 935
= 2737 9802
imp 9803 89
imp 2735 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 2731 9809
imp 9810 89
imp 2727 9811
imp 9812 89
imp 2726 191
+ 2595 1
= 9815 9802
imp 9816 89
imp 2735 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 2731 9822
imp 9823 89
imp 9814 9824
imp 9825 89
= 359 1
imp 9826 9827
imp 9813 9828
imp 5990 269
+ 3064 1
+ 3970 1416
= 9831 9832
imp 9833 89
imp 5999 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 5995 9839
imp 9840 89
imp 9830 9841
imp 9842 89
= 8877 9832
imp 9844 89
imp 5999 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 5995 9850
imp 9851 89
imp 8876 9852
imp 9853 89
imp 9854 104
imp 9843 9855
all 9856
+ 4150 1469
= 280 9858
imp 9859 89
imp 278 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 274 9865
imp 9866 89
imp 270 9867
imp 9868 89
= 1070 9858
imp 9870 89
imp 278 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 274 9876
imp 9877 89
imp 1069 9878
imp 9879 89
imp 9880 104
imp 9869 9881
all 9882
all 9883
+ 2934 757
spec 1086 9885 3613
spec 9884 359 9886
spec 9857 127 9887
spec 9829 5 9888
mp 3284 9889 3613
imp 191 268
+ 1921 1
= 9892 9802
imp 9893 89
imp 336 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 223 9899
imp 9900 89
imp 9891 9901
imp 9902 89
= 750 1
* 17 450
* 112 450
= 9906 1
+ 17 17
= 1 3208
= 3208 1
* 8647 17
* 8647 112
= 9912 1
* 51 17
+ 9914 9914
* 51 112
+ 9916 9916
= 9917 1
+ 17 9914
+ 112 9916
= 9920 113
spec 56 17 3613
refl 9919
law 9923
subst 9921 9914 17 9922 9924
+ 1 9916
= 9917 9926
refl 9915
law 9928
subst 9927 9914 17 9922 9929
subst 9918 9919 9908 9925 9930
spec 8671 17 8678
subst 9913 9915 9908 9931 9932
= 3208 1209
refl 2683
law 9935
subst 9934 450 8647 8698 9936
subst 9910 9911 9908 9933 9937
subst 9909 2683 9908 9938 9936
* 17 8647
* 112 8647
= 9941 1
* 17 51
+ 9943 9943
* 112 51
+ 9945 9945
= 9946 1
+ 17 9943
+ 112 9945
= 9949 113
spec 53 17 3613
refl 9948
law 9952
subst 9950 9943 17 9951 9953
+ 1 9945
= 9946 9955
refl 9944
law 9957
subst 9956 9943 17 9951 9958
subst 9947 9948 9908 9954 9959
* 112 219
+ 9945 313
= 9961 9962
* 127 8
* 127 1
+ 395 9965
= 9964 9966
all 9967
spec 74 17 3613
spec 9968 51 9969
spec 9963 51 9970
subst 9942 9944 9908 9960 9971
= 9906 313
refl 9905
law 9974
subst 9973 450 8647 8698 9975
subst 9907 9940 9908 9972 9976
subst 9907 9908 2683 9939 9977
= 169 2752
imp 9979 89
all 9980
imp 9981 89
imp 9982 1410
all 9983
all 9984
* 5845 5
s 9986
= 1477 9987
imp 9988 89
all 9989
imp 9990 89
* 1 9987
+ 9992 750
= 17 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9991 9998
imp 9999 89
imp 10000 89
imp 9985 10001
imp 10002 89
imp 10003 89
imp 466 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
= 169 6040
imp 10013 89
all 10014
imp 10015 89
imp 10016 1410
all 10017
all 10018
s 5845
* 10020 5
s 10021
= 380 10022
imp 10023 89
all 10024
imp 10025 89
* 1 10022
+ 10027 112
= 17 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10026 10033
imp 10034 89
imp 10035 89
imp 10019 10036
imp 10037 89
imp 10038 89
imp 466 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
= 1 9906
imp 10047 10048
imp 10012 10049
= 169 1639
imp 10051 89
all 10052
imp 10053 89
imp 10054 1410
all 10055
all 10056
* 3235 5
s 10058
= 358 10059
imp 10060 89
all 10061
imp 10062 89
* 1 10059
+ 10064 127
= 17 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10063 10070
imp 10071 89
imp 10072 89
imp 10057 10073
imp 10074 89
imp 10075 89
imp 466 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
= 169 6185
imp 10085 89
all 10086
imp 10087 89
imp 10088 1410
all 10089
all 10090
s 3235
* 10092 5
s 10093
= 380 10094
imp 10095 89
all 10096
imp 10097 89
* 1 10094
+ 10099 112
= 17 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10098 10105
imp 10106 89
imp 10107 89
imp 10091 10108
imp 10109 89
imp 10110 89
imp 466 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 8820
imp 10084 10120
all 10121
spec 8855 902 8856
spec 10122 17 10123
spec 10050 359 10124
mp 3318 10125 3613
mp 3271 10126 3613
subst 9904 9905 2683 9978 10127
refl 359
law 10129
subst 2563 359 2683 10128 10130
+ 902 1
= 10132 51
imp 10133 89
all 10134
imp 10135 89
+ 935 1
= 10137 51
imp 10138 89
all 10139
imp 10140 89
= 396 902
imp 10142 89
imp 394 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 610 10148
imp 10149 89
imp 5721 10150
imp 10151 89
= 3208 0
imp 10153 191
= 219 3215
imp 10155 89
all 10156
imp 10157 89
= 7 2938
imp 10159 89
all 10160
imp 10161 89
* 3215 5
+ 10163 1
= 10164 9802
imp 10165 89
imp 10162 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10158 10171
imp 10172 89
imp 10154 10173
imp 10174 89
imp 10152 10175
imp 610 10176
imp 10141 10177
+ 1416 1
= 10179 51
imp 10180 89
all 10181
imp 10182 89
= 3214 9832
imp 10184 89
imp 3212 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 3207 10190
imp 10191 89
imp 3203 10192
imp 10193 89
imp 1566 10194
imp 301 10195
imp 10183 10196
all 10197
= 254 1416
imp 10199 89
imp 253 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 301 10205
imp 10206 89
imp 297 10207
imp 10208 89
+ 4150 112
= 3214 10210
imp 10211 89
imp 3212 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 3207 10217
imp 10218 89
imp 3203 10219
imp 10220 89
imp 10209 10221
imp 301 10222
imp 1953 10223
all 10224
all 10225
spec 3233 750 3613
spec 10226 757 10227
spec 10198 17 10228
spec 10178 5 10229
mp 10136 10230 3613
= 380 9987
imp 10232 89
all 10233
imp 10234 89
+ 9992 112
= 17 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10235 10241
imp 10242 89
imp 10243 89
imp 9985 10244
imp 10245 89
imp 10246 89
imp 466 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 223
spec 9005 902 9007
spec 10256 17 10257
mp 3318 10258 3613
mp 274 10231 10259
mp 3329 10260 3613
subst 9903 2683 359 10131 10261
mp 9801 9890 10262
subst 9788 127 5 10263 3613
mp 9702 9776 10264
mp 1765 10265 3613
intro 10266
intro 10267
intro 10268
intro 10269
intro 10270
intro 10271
gen 10272
gen 10273
gen 10274
gen 10275
gen 10276
gen 10277
intro 10278
gen 10279
gen 10280
gen 10281
mp 3344 9690 10282
intro 10283
mp 3198 3613 3613
intro 10285
intro 10286
mp 3200 3613 10287
intro 10288
dne 10289
mp 301 10290 3613
= 2683 0
imp 10292 269
= 219 3208
imp 10294 89
all 10295
imp 10296 89
= 7 3215
imp 10298 89
all 10299
imp 10300 89
* 3208 17
+ 10302 1
+ 2938 127
= 10303 10304
imp 10305 89
imp 10301 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10297 10311
imp 10312 89
imp 10293 10313
imp 10314 89
+ 1868 127
s 10316
+ 10317 1
= 10318 3208
imp 10319 89
all 10320
imp 10321 89
+ 3213 2784
= 10323 3216
imp 10324 89
imp 10322 10325
imp 10326 89
imp 10153 268
* 3215 112
+ 10329 1
+ 2934 359
= 10330 10331
imp 10332 89
imp 10162 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10158 10338
imp 10339 89
imp 10328 10340
imp 10341 89
imp 10308 10342
= 10164 10331
imp 10344 89
imp 10162 10345
imp 10346 89
= 3215 0
imp 10348 269
= 219 2938
imp 10350 89
all 10351
imp 10352 89
= 7 2934
imp 10354 89
all 10355
imp 10356 89
* 2938 17
+ 10358 1
+ 3272 750
= 10359 10360
imp 10361 89
imp 10357 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10353 10367
imp 10368 89
imp 10349 10369
imp 10370 89
imp 10347 10371
all 10372
= 254 10360
imp 10374 89
imp 253 10375
imp 10376 89
+ 3791 757
= 280 10378
imp 10379 89
imp 278 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 274 10385
imp 10386 89
imp 270 10387
imp 10388 89
imp 10377 10389
all 10390
all 10391
spec 295 3216 3613
spec 10392 2683 10393
spec 10373 5 10394
spec 10343 2784 10395
+ 1868 357
+ 10397 1
= 10398 3208
imp 10399 89
all 10400
imp 10401 89
= 10318 10397
imp 10403 89
all 10404
imp 10405 89
+ 2683 359
s 10407
+ 10408 1
+ 2683 360
= 10409 10410
imp 10411 89
all 10412
imp 10413 89
+ 10410 1
= 10415 5
imp 10416 89
all 10417
imp 10418 89
= 10409 5
imp 10420 89
all 10421
imp 10422 89
imp 10419 10423
imp 10414 10424
+ 3208 750
s 10426
+ 10427 1
= 10428 17
imp 10429 89
all 10430
imp 10431 89
= 10428 5
imp 10433 89
all 10434
imp 10435 89
imp 108 10436
imp 10432 10437
all 10438
+ 1700 231
s 2784
spec 125 10441 3613
spec 10439 10440 10442
spec 10425 2683 10443
= 10441 10440
= 10317 1
imp 10446 10423
spec 110 10441 3613
spec 10447 10440 10448
+ 1 112
+ 1 10450
+ 51 10451
= 1 10397
= 10397 1
+ 1 1
+ 51 112
+ 10455 10456
+ 5 5
+ 51 127
+ 10458 10459
= 10460 1
+ 51 10450
+ 1 10462
+ 5 219
+ 51 8
= 10464 10465
spec 34 1 3613
spec 33 51 10467
spec 10466 10450 10468
+ 1 10456
+ 1 10470
+ 5 10459
+ 5 10472
= 10473 8
spec 10466 112 10468
refl 10471
law 10476
subst 10474 10470 10462 10475 10477
+ 10458 1
+ 5 8
= 10479 10480
spec 23 1 3613
spec 22 1 10482
spec 10481 10456 10483
subst 10461 10471 10463 10478 10484
subst 10461 10463 10452 10469 10485
+ 10455 231
+ 10458 357
= 10488 10479
= 357 1
+ 112 51
+ 1 127
= 128 10492
spec 15 112 3613
spec 10493 51 10494
+ 127 51
= 1 10496
= 10496 1
+ 112 0
s 10499
+ 127 0
s 10501
= 10502 193
add0 112
law 10504
refl 10500
law 10506
subst 10503 10499 112 10505 10507
addS 112 0
law 10509
subst 10498 10500 231 10508 10510
refl 10491
law 10512
subst 10497 10491 231 10511 10513
subst 10490 10491 10456 10495 10514
refl 10487
law 10516
subst 10489 231 10456 10515 10517
+ 1 357
= 10397 10519
= 1868 1
* 8647 5
= 10522 1
+ 452 452
= 10524 1
+ 1 55
+ 5 452
= 10527 8
spec 56 1 3613
refl 10526
law 10530
subst 10528 55 1 10529 10531
+ 1 452
= 10524 10533
refl 8670
law 10535
subst 10534 55 1 10529 10536
subst 10525 10526 10455 10532 10537
spec 8671 1 8678
subst 10523 8670 10455 10538 10539
= 1868 64
refl 1700
law 10542
subst 10541 450 8647 8698 10543
subst 10521 8669 10455 10540 10544
refl 10440
law 10546
subst 10520 1700 10455 10545 10547
subst 10454 10487 10457 10518 10548
subst 10454 10457 10452 10486 10549
subst 10453 10440 10452 10550 10547
+ 10451 51
+ 5 127
+ 5 10553
+ 10554 51
= 10555 1
+ 10450 51
+ 1 10557
+ 10553 51
+ 5 10559
= 10560 8
= 10559 1
+ 1 10491
+ 5 10496
= 10564 8
refl 10563
law 10566
subst 10565 10491 10456 10495 10567
+ 10553 1
+ 5 128
= 10569 10570
spec 22 112 10482
spec 10571 51 10572
subst 10562 10563 10470 10568 10573
subst 10562 10470 10462 10475 10574
refl 10558
law 10576
subst 10561 10557 10462 10575 10577
+ 10554 1
+ 5 10569
= 10579 10580
spec 22 10450 10482
spec 10581 51 10582
subst 10556 10558 10463 10578 10583
subst 10556 10463 10452 10469 10584
s 10451
= 1 10555
+ 10451 0
s 10588
+ 10554 0
s 10590
= 10591 193
add0 10451
law 10593
refl 10589
law 10595
subst 10592 10588 10451 10594 10596
addS 10451 0
law 10598
subst 10556 10589 10586 10597 10599
refl 10552
law 10601
subst 10587 10552 10586 10600 10602
= 10317 193
= 10316 1
+ 10455 112
spec 10481 112 10483
= 10316 10492
refl 2784
law 10609
subst 10608 1700 10455 10545 10610
subst 10605 10606 10451 10607 10611
refl 10441
law 10613
subst 10604 2784 10451 10612 10614
subst 10446 10586 10552 10603 10615
subst 10446 10552 10452 10585 10616
subst 10446 10452 10440 10551 10617
mp 10445 10449 10618
mp 10406 10444 10619
+ 3208 1
= 10621 3208
imp 10622 89
all 10623
imp 10624 89
= 10415 3215
imp 10626 89
all 10627
imp 10628 89
= 3612 5
imp 10630 89
all 10631
imp 10632 89
imp 10633 10419
imp 10629 10634
+ 3208 1001
+ 10636 1
= 10637 17
imp 10638 89
all 10639
imp 10640 89
= 10637 5
imp 10642 89
all 10643
imp 10644 89
imp 108 10645
imp 10641 10646
all 10647
spec 125 10440 3613
spec 10648 2683 10649
spec 10635 2683 10650
+ 1868 450
+ 10652 1
= 10653 3208
imp 10654 89
all 10655
imp 10656 89
= 10398 10652
imp 10658 89
all 10659
imp 10660 89
+ 2683 450
= 10415 10662
imp 10663 89
all 10664
imp 10665 89
+ 10662 1
= 10667 5
imp 10668 89
all 10669
imp 10670 89
imp 10671 10419
imp 10666 10672
+ 1700 450
spec 10648 10674 10649
spec 10673 2683 10675
+ 1868 1
= 10677 1868
imp 10678 89
all 10679
imp 10680 89
+ 2683 1
= 10682 2683
imp 10683 89
all 10684
imp 10685 89
= 1589 5
imp 10687 89
all 10688
imp 10689 89
+ 2683 5
= 10415 10691
imp 10692 89
all 10693
imp 10694 89
imp 10690 10695
imp 10686 10696
+ 3208 17
+ 10698 1
+ 3208 5
= 10699 10700
imp 10701 89
all 10702
imp 10703 89
imp 108 10704
imp 10625 10705
all 10706
= 3612 112
imp 10708 89
all 10709
imp 10710 89
+ 3215 17
+ 10712 1
= 10713 135
imp 10714 89
all 10715
imp 10716 89
imp 108 10717
imp 10711 10718
all 10719
all 10720
spec 144 1700 3613
spec 10721 1700 10722
spec 10707 231 10723
spec 10697 450 10724
spec 92 1700 3613
mp 10681 10725 10726
= 2244 5
imp 10728 89
all 10729
imp 10730 89
= 1589 6
imp 10732 89
all 10733
imp 10734 89
imp 10731 10735
spec 175 112 3613
spec 10736 51 10737
mp 2008 10738 3613
mp 1699 10727 10739
mp 10661 10676 10740
* 450 6
+ 10742 1
= 10743 3208
imp 10744 89
all 10745
imp 10746 89
= 10653 10742
imp 10748 89
all 10749
imp 10750 89
* 450 168
= 10667 10752
imp 10753 89
all 10754
imp 10755 89
+ 10752 1
= 10757 5
imp 10758 89
all 10759
imp 10760 89
imp 10761 10671
imp 10756 10762
+ 3208 450
+ 10764 1
= 10765 17
imp 10766 89
all 10767
imp 10768 89
= 10765 5
imp 10770 89
all 10771
imp 10772 89
imp 108 10773
imp 10769 10774
all 10775
* 450 193
spec 125 10674 3613
spec 10776 10777 10778
spec 10763 2683 10779
= 10674 10777
= 10652 1
imp 10782 10671
spec 110 10674 3613
spec 10783 10777 10784
+ 51 10455
+ 51 10786
= 1 10742
= 10742 1
* 8647 219
* 8647 8672
= 10791 1
+ 219 219
+ 8672 8672
= 10794 1
+ 1 219
+ 51 10796
+ 5 8672
+ 51 10798
= 10799 219
spec 10466 1 10468
refl 10797
law 10802
subst 10800 10796 10786 10801 10803
+ 8672 1
= 10805 10465
all 10806
spec 23 51 3613
spec 10807 1 10808
spec 10806 219 10809
subst 10795 10797 10787 10804 10810
* 51 219
+ 10812 10812
* 51 8672
+ 10814 10814
= 10815 1
+ 219 10812
+ 8672 10814
= 10818 10805
= 10814 1
* 51 51
+ 10821 55
+ 10821 452
= 10823 1
+ 51 55
+ 51 452
= 10826 219
refl 10825
law 10828
subst 10827 55 1 10529 10829
= 10823 10533
spec 56 51 3613
refl 10822
law 10833
subst 10831 10821 51 10832 10834
subst 10824 10825 219 10830 10835
= 10812 10822
* 51 8
+ 452 55
= 10838 10839
all 10840
spec 74 51 3613
spec 10841 51 10842
spec 10837 1 10843
subst 10820 10822 219 10836 10844
refl 10817
law 10846
subst 10819 10812 219 10845 10847
+ 1 10814
= 10815 10849
refl 10813
law 10851
subst 10850 10812 219 10845 10852
subst 10816 10817 10793 10848 10853
spec 8671 219 8678
subst 10792 10813 10793 10854 10855
subst 10792 10793 10787 10811 10856
* 8647 193
* 8647 6
= 10859 8669
= 6 1
+ 1 51
spec 15 1 3613
spec 14 51 10863
+ 5 51
= 1 10865
= 10865 1
+ 1 0
s 10868
+ 5 0
s 10870
= 10871 193
add0 1
law 10873
refl 10869
law 10875
subst 10872 10868 1 10874 10876
addS 1 0
law 10878
subst 10867 10869 193 10877 10879
refl 10862
law 10881
subst 10866 10862 193 10880 10882
subst 10861 10862 219 10864 10883
refl 10858
law 10885
subst 10860 193 219 10884 10886
* 1 6
= 10742 10888
refl 10777
law 10890
subst 10889 450 8647 8698 10891
subst 10789 10858 10790 10887 10892
subst 10789 10790 10787 10857 10893
subst 10788 10777 10787 10894 10891
+ 10455 8647
+ 10458 8647
= 10897 1
+ 51 219
+ 1 10899
+ 51 8672
+ 5 10901
= 10902 1
spec 10466 219 10468
subst 10903 10797 10787 10804 10904
+ 1 8647
+ 1 10906
+ 5 8647
+ 5 10908
= 10909 8
= 10908 1
+ 51 10862
+ 51 10865
= 10913 219
refl 10912
law 10915
subst 10914 10862 219 10864 10916
spec 10466 51 10468
subst 10911 10912 10899 10917 10918
refl 10907
law 10920
subst 10910 10906 10899 10919 10921
spec 10481 8647 10483
subst 10898 10907 10900 10922 10923
subst 10898 10900 10787 10905 10924
+ 10455 450
+ 10458 450
= 10927 10479
refl 10926
law 10929
subst 10928 450 8647 8698 10930
+ 1 450
= 10652 10932
refl 10674
law 10934
subst 10933 1700 10455 10545 10935
subst 10782 10926 10896 10931 10936
subst 10782 10896 10787 10925 10937
subst 10782 10787 10777 10895 10938
mp 10781 10785 10939
mp 10751 10780 10940
= 10757 3215
imp 10942 89
all 10943
imp 10944 89
imp 10633 10761
imp 10945 10946
* 450 231
+ 10948 1
= 10949 17
imp 10950 89
all 10951
imp 10952 89
= 10949 5
imp 10954 89
all 10955
imp 10956 89
imp 108 10957
imp 10953 10958
all 10959
spec 125 10777 3613
spec 10960 2683 10961
spec 10947 2683 10962
= 10757 1868
imp 10964 89
all 10965
imp 10966 89
imp 186 10967
imp 2417 10968
= 10682 1868
imp 10970 89
all 10971
imp 10972 89
imp 108 10973
imp 2417 10974
all 10975
= 10682 148
imp 10977 89
all 10978
imp 10979 89
imp 108 10980
imp 1949 10981
all 10982
all 10983
spec 157 450 3613
spec 10984 450 10985
spec 10976 193 10986
spec 10969 17 10987
spec 92 450 3613
mp 2417 10988 10989
mp 253 10990 3613
mp 10747 10963 10991
= 2683 2683
imp 9910 10633
spec 110 2683 3613
spec 10994 2683 10995
mp 10993 10996 9936
mp 10625 10992 10997
mp 10747 10941 10998
mp 10657 10741 10999
mp 10402 10651 11000
mp 10625 11001 10997
mp 10402 10620 11002
mp 10322 3613 11003
+ 10302 10316
= 11005 1
* 450 254
+ 11007 112
* 450 687
+ 11009 127
= 11010 1701
refl 11008
law 11012
subst 11011 254 127 3613 11013
+ 2139 112
+ 2139 11015
+ 1 11016
+ 1 11017
= 1 11010
= 11010 1
+ 2139 2139
+ 1 11021
+ 1 11022
+ 11023 112
* 17 112
+ 11025 11025
+ 5 11026
+ 5 11027
+ 11028 127
= 11029 1
+ 11022 112
+ 1 11031
+ 11027 127
+ 5 11033
= 11034 8
= 11033 1
+ 11021 112
+ 1 11037
+ 11026 127
+ 5 11039
= 11040 8
+ 11026 1
+ 11025 1
+ 11025 11043
= 11042 11044
* 112 127
+ 11046 5
+ 11047 1
+ 11046 8
= 11048 11049
all 11050
spec 23 2139 3613
spec 11051 2139 11052
spec 11045 112 11053
refl 11038
law 11055
subst 11041 11037 11016 11054 11056
+ 11027 1
+ 5 11042
= 11058 11059
spec 22 11021 10482
spec 11060 112 11061
subst 11036 11038 11017 11057 11062
refl 11032
law 11064
subst 11035 11031 11017 11063 11065
+ 11028 1
+ 5 11058
= 11067 11068
spec 22 11022 10482
spec 11069 112 11070
subst 11030 11032 11018 11066 11071
= 11010 10492
= 11009 1
+ 1 2139
* 8647 11075
+ 5 11025
* 8647 11077
= 11078 1
+ 11075 11075
+ 11077 11077
= 11081 1
+ 2139 11075
+ 1 11083
+ 11025 11077
+ 5 11085
= 11086 8
+ 11025 8
+ 5 11043
= 11088 11089
+ 11046 1
+ 5 11091
= 11049 11092
all 11093
spec 34 2139 3613
spec 11094 1 11095
spec 11090 2139 11096
refl 11084
law 11098
subst 11087 11083 11022 11097 11099
+ 11077 1
= 11101 11089
spec 22 2139 10482
spec 11102 11075 11103
subst 11082 11084 11023 11100 11104
* 51 11075
+ 11106 11106
* 51 11077
+ 11108 11108
= 11109 1
+ 11075 11106
+ 11077 11108
= 11112 11101
= 11108 1
* 51 2139
+ 55 11115
* 51 11025
+ 452 11117
= 11118 1
+ 1 11115
+ 5 11117
= 11121 8
spec 56 2139 3613
refl 11120
law 11124
subst 11122 11115 2139 11123 11125
+ 1 11117
= 11118 11127
refl 11116
law 11129
subst 11128 55 1 10529 11130
subst 11119 11120 11075 11126 11131
spec 10841 1 10842
spec 10840 2139 11133
subst 11114 11116 11075 11132 11134
refl 11111
law 11136
subst 11113 11106 11075 11135 11137
+ 1 11108
= 11109 11139
refl 11107
law 11141
subst 11140 11106 11075 11135 11142
subst 11110 11111 11080 11138 11143
spec 8671 11075 8678
subst 11079 11107 11080 11144 11145
subst 11079 11080 11023 11105 11146
* 8647 254
* 8647 687
= 11149 8669
= 687 1
+ 2139 1
+ 1 11025
= 11043 11153
spec 15 2139 3613
spec 11154 1 11155
= 687 13
= 313 1209
spec 66 17 3613
spec 11158 5 11159
refl 254
law 11161
subst 11157 69 2139 11160 11162
subst 11151 11152 11075 11156 11163
refl 11148
law 11165
subst 11150 254 11075 11164 11166
= 11009 690
refl 11007
law 11169
subst 11168 450 8647 8698 11170
subst 11074 11148 11076 11167 11171
subst 11074 11076 11023 11147 11172
subst 11073 11007 11023 11173 11013
subst 11020 11024 11018 11072 11174
subst 11019 11008 11018 11175 11013
+ 11021 10451
+ 11026 10554
= 11178 1
+ 1 11015
+ 1 11180
+ 2139 11181
+ 11025 127
+ 5 11183
+ 5 11184
+ 11025 11185
= 11186 1
+ 2139 11180
+ 1 11188
+ 11025 11184
+ 5 11190
= 11191 8
spec 11090 11015 11096
refl 11189
law 11194
subst 11192 11188 11017 11193 11195
spec 11090 11180 11096
subst 11187 11189 11018 11196 11197
+ 2139 10451
+ 2139 11199
+ 11025 10554
+ 11025 11201
= 11202 11043
= 11201 1
+ 2139 10450
+ 1 11205
+ 11025 10553
+ 5 11207
= 11208 8
spec 11090 112 11096
refl 11206
law 11211
subst 11209 11205 11180 11210 11212
spec 11090 10450 11096
subst 11204 11206 11181 11213 11214
refl 11200
law 11216
subst 11203 11199 11181 11215 11217
spec 11045 10451 11053
subst 11179 11200 11182 11218 11219
subst 11179 11182 11018 11198 11220
+ 11021 2784
+ 11026 10316
= 11223 11042
refl 11222
law 11225
subst 11224 2784 10451 10612 11226
+ 1 10316
= 11005 11228
= 10302 1
* 9908 5
+ 112 112
* 11232 17
= 11233 1
+ 69 69
+ 279 279
= 11236 1
+ 2139 69
+ 11025 279
= 11239 11043
refl 11238
law 11241
subst 11240 69 2139 11160 11242
+ 1 279
= 11236 11244
refl 11235
law 11246
subst 11245 69 2139 11160 11247
subst 11237 11238 11021 11243 11248
* 11232 1
+ 313 313
= 11250 11251
+ 127 5
* 11253 1
+ 9965 59
= 11254 11255
all 11256
spec 80 17 3613
spec 11257 17 11258
spec 11252 5 11259
subst 11234 11235 11021 11249 11260
* 1 17
= 10302 11262
refl 3213
law 11264
subst 11263 2683 9908 9938 11265
subst 11230 11231 11021 11261 11266
refl 10323
law 11268
subst 11229 3213 11021 11267 11269
subst 11006 11222 11177 11227 11270
subst 11006 11177 11018 11221 11271
subst 11006 11018 11008 11176 11272
subst 11006 11008 3216 11014 11273
mp 10324 11004 11274
intro 11275
mp 10327 10396 11276
intro 11277
mp 3191 3613 3613
intro 11279
intro 11280
mp 3193 3613 11281
intro 11282
dne 11283
mp 3191 11278 11284
intro 11285
mp 253 3613 3613
intro 11287
intro 11288
mp 3193 3613 11289
intro 11290
dne 11291
mp 253 11286 11292
intro 11293
mp 3194 11294 3613
mp 10315 3613 11295
intro 11296
gen 11297
mp 3196 10291 11298
intro 11299
dne 11300
intro 11301
intro 11302
intro 11303
gen 11304
gen 11305
gen 11306
gen 11307
mp 3234 10284 11308
intro 11309
* 127 750
s 11311
+ 11312 1
= 11313 3158
imp 11314 89
all 11315
imp 11316 89
+ 3163 11311
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11325 89
imp 3155 11326
imp 11327 89
imp 11328 89
imp 466 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
= 169 1414
imp 11338 89
all 11339
imp 11340 89
imp 11341 1266
all 11342
all 11343
s 1001
* 11345 5
s 11346
= 358 11347
imp 11348 89
all 11349
imp 11350 89
* 1 11347
+ 11352 127
= 17 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 11351 11358
imp 11359 89
imp 11360 89
imp 11344 11361
imp 11362 89
imp 11363 89
imp 466 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
= 380 11347
imp 11373 89
all 11374
imp 11375 89
+ 11352 112
= 17 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
imp 11344 11385
imp 11386 89
imp 11387 89
imp 466 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 104
imp 11372 11397
= 169 1478
imp 11399 89
all 11400
imp 11401 89
imp 11402 2265
all 11403
all 11404
s 3148
* 11406 5
s 11407
= 358 11408
imp 11409 89
all 11410
imp 11411 89
* 1 11408
+ 11413 127
= 17 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
imp 11421 89
imp 11405 11422
imp 11423 89
imp 11424 89
imp 466 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
= 380 11408
imp 11434 89
all 11435
imp 11436 89
+ 11413 112
= 17 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 89
imp 11405 11446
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
imp 11457 104
imp 11433 11458
all 11459
* 5 1469
s 11461
+ 11462 1
= 11463 491
imp 11464 89
all 11465
imp 11466 89
+ 496 11461
= 127 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 11467 11473
imp 11474 89
imp 485 11475
imp 1162 11476
all 11477
all 11478
imp 11479 1233
imp 11480 89
imp 11481 89
imp 466 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11479 1197
imp 11491 89
imp 11492 89
imp 466 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 104
imp 11490 11502
all 11503
all 11504
spec 1249 112 3613
spec 11505 168 11506
spec 11460 1 11507
spec 11398 1921 11508
mp 3183 11509 3613
imp 2194 2281
imp 11511 89
imp 11512 89
imp 466 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
* 112 757
s 11522
+ 11523 1
= 11524 11347
imp 11525 89
all 11526
imp 11527 89
+ 11352 11522
= 17 11529
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
imp 11528 11534
imp 11535 89
imp 11536 89
imp 11344 11537
imp 11538 89
imp 11539 89
imp 466 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11521 11548
imp 895 2265
all 11550
all 11551
imp 11552 989
imp 11553 89
imp 11554 89
imp 466 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 1005 2265
all 11564
all 11565
* 112 902
s 11567
+ 11568 1
= 11569 1014
imp 11570 89
all 11571
imp 11572 89
+ 1019 11567
= 17 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11573 11579
imp 11580 89
imp 11581 89
imp 11566 11582
imp 11583 89
imp 11584 89
imp 466 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11563 11593
all 11594
spec 1042 112 3613
spec 11595 17 11596
spec 11549 5 11597
mp 1244 11598 3613
mp 11337 11510 11599
intro 11600
intro 11601
gen 11602
gen 11603
gen 11604
gen 11605
mp 3190 11310 11606
intro 11607
imp 268 89
mp 3130 3613 3613
intro 11610
intro 11611
mp 3132 3613 11612
intro 11613
dne 11614
mp 3127 3613 3613
intro 11616
intro 11617
mp 3129 11615 11618
intro 11619
dne 11620
mp 3124 3613 3613
intro 11622
intro 11623
mp 3126 11621 11624
intro 11625
dne 11626
mp 3121 3613 3613
intro 11628
intro 11629
mp 3123 11627 11630
intro 11631
dne 11632
mp 3118 3613 3613
intro 11634
intro 11635
mp 3120 11633 11636
intro 11637
dne 11638
mp 2833 11639 3613
mp 2593 11640 3613
mp 2544 11641 3613
mp 2540 11642 3613
refl 1
law 11644
subst 1748 1 750 11643 11645
mp 3097 3613 3613
intro 11647
intro 11648
mp 3099 3613 11649
intro 11650
dne 11651
mp 3094 3613 3613
intro 11653
intro 11654
mp 3096 11652 11655
intro 11656
dne 11657
mp 3091 3613 3613
intro 11659
intro 11660
mp 3093 11658 11661
intro 11662
dne 11663
mp 3088 3613 3613
intro 11665
intro 11666
mp 3090 11664 11667
intro 11668
dne 11669
mp 3085 3613 3613
intro 11671
intro 11672
mp 3087 11670 11673
intro 11674
dne 11675
mp 2833 11676 3613
mp 2593 11677 3613
mp 2544 11678 3613
mp 2540 11679 3613
subst 402 750 1 11646 11680
intro 11681
imp 614 1766
imp 848 11683
spec 214 17 3613
spec 11684 51 11685
mp 1953 11686 3613
= 0 17
imp 11688 89
= 2 112
imp 11690 89
all 11691
imp 11692 89
imp 2531 89
imp 11694 223
imp 97 11695
spec 210 0 3613
spec 11696 17 11697
spec 97 17 3613
mp 11693 11698 11699
refl 0
law 11701
subst 191 0 17 3613 11702
mp 268 3613 11703
intro 11704
mp 11689 11700 11705
mp 274 11687 11706
mp 2540 11682 11707
mp 104 3613 11708
intro 11709
mp 3115 3613 3613
intro 11711
intro 11712
mp 3120 11633 11713
intro 11714
dne 11715
mp 2833 11716 3613
mp 2593 11717 3613
mp 2544 11718 3613
mp 268 11719 3613
subst 1748 1 757 11720 11645
mp 3082 3613 3613
intro 11722
intro 11723
mp 3087 11670 11724
intro 11725
dne 11726
mp 2833 11727 3613
mp 2593 11728 3613
mp 2544 11729 3613
mp 268 11730 3613
subst 402 757 1 11721 11731
mp 104 3613 11732
intro 11733
mp 11609 11710 11734
intro 11735
dne 11736
intro 11737
imp 2296 3610
imp 10731 11739
spec 214 112 3613
spec 11740 51 11741
mp 2008 11742 3613
= 0 112
imp 11744 89
= 2 127
imp 11746 89
all 11747
imp 11748 89
spec 11696 112 11697
spec 97 112 3613
mp 11749 11750 11751
subst 191 0 112 3613 11702
mp 1328 3613 11753
intro 11754
mp 11745 11752 11755
mp 610 11743 11756
mp 2544 11738 11757
mp 104 3613 11758
intro 11759
mp 3112 3613 3613
intro 11761
intro 11762
mp 3123 11627 11763
intro 11764
dne 11765
mp 2833 11766 3613
mp 2593 11767 3613
mp 1328 11768 3613
mp 2540 11769 3613
subst 1748 1 902 11770 11645
mp 3079 3613 3613
intro 11772
intro 11773
mp 3090 11664 11774
intro 11775
dne 11776
mp 2833 11777 3613
mp 2593 11778 3613
mp 1328 11779 3613
mp 2540 11780 3613
subst 402 902 1 11771 11781
intro 11782
mp 2540 11783 11707
mp 104 3613 11784
intro 11785
mp 3108 3613 3613
intro 11787
intro 11788
mp 3126 11621 11789
intro 11790
dne 11791
mp 2833 11792 3613
mp 2593 11793 3613
mp 1328 11794 3613
mp 268 11795 3613
subst 1748 1 935 11796 11645
mp 3074 3613 3613
intro 11798
intro 11799
mp 3093 11658 11800
intro 11801
dne 11802
mp 2833 11803 3613
mp 2593 11804 3613
mp 1328 11805 3613
mp 268 11806 3613
subst 402 935 1 11797 11807
mp 104 3613 11808
intro 11809
mp 11609 11786 11810
intro 11811
dne 11812
mp 104 3613 11813
intro 11814
mp 2594 11760 11815
intro 11816
dne 11817
mp 104 3613 11818
intro 11819
mp 3104 3613 3613
intro 11821
intro 11822
mp 3129 11615 11823
intro 11824
dne 11825
mp 1446 11826 3613
subst 1748 1 3067 11827 11645
mp 3069 3613 3613
intro 11829
intro 11830
mp 3096 11652 11831
intro 11832
dne 11833
mp 1446 11834 3613
subst 402 3067 1 11828 11835
mp 104 3613 11836
intro 11837
mp 2593 11820 11838
intro 11839
dne 11840
mp 104 3613 11841
intro 11842
mp 3102 3613 3613
intro 11844
intro 11845
mp 3132 3613 11846
intro 11847
dne 11848
mp 1445 11849 3613
subst 1748 1 3064 11850 11645
mp 3066 3613 3613
intro 11852
intro 11853
mp 3099 3613 11854
intro 11855
dne 11856
mp 1445 11857 3613
subst 402 3064 1 11851 11858
mp 104 3613 11859
intro 11860
mp 2833 11843 11861
intro 11862
dne 11863
intro 11864
intro 11865
intro 11866
intro 11867
gen 11868
gen 11869
gen 11870
gen 11871
gen 11872
gen 11873
gen 11874
gen 11875
gen 11876
gen 11877
mp 3147 11608 11878
intro 11879
+ 4150 750
= 1 11881
imp 1689 11882
= 1754 3022
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 1753 11888
imp 11889 89
imp 1695 11890
imp 11891 89
imp 11883 11892
imp 11893 89
= 1 3022
imp 1689 11895
= 1754 3539
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 1753 11901
imp 11902 89
imp 1695 11903
imp 11904 89
imp 11896 11905
imp 11906 89
imp 11907 2560
+ 1868 902
= 1 11909
imp 1689 11910
+ 2683 935
= 1754 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 1753 11917
imp 11918 89
imp 1695 11919
imp 11920 89
imp 11911 11921
imp 11922 89
imp 11923 2601
all 11924
imp 10136 11925
spec 2699 750 3613
spec 11926 1416 11927
mp 4916 11928 3613
spec 11908 1 11929
imp 1689 104
= 2801 5
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 2800 11936
imp 11937 89
imp 1695 11938
imp 11939 89
imp 11931 11940
imp 11941 89
imp 2655 269
+ 9914 1
= 11944 3022
imp 11945 89
imp 2664 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 2660 11951
imp 11952 89
imp 11943 11953
imp 11954 89
= 2665 3539
imp 11956 89
imp 2664 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 2660 11962
imp 11963 89
imp 2656 11964
imp 11965 89
imp 11966 11895
spec 2678 11881 3613
spec 11967 5 11968
= 9892 3539
imp 11970 89
imp 336 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 223 11976
imp 11977 89
imp 9891 11978
imp 11979 89
imp 2961 1119
imp 11981 89
imp 11982 89
imp 466 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 1131
spec 1133 450 3613
spec 11992 17 11993
mp 3020 11994 3613
subst 11980 17 51 11995 3613
mp 11955 11969 11996
subst 11942 5 11881 11997 3613
mp 11894 11930 11998
subst 1748 1 750 11999 11645
= 750 2829
imp 5990 12001
imp 5814 12002
= 757 51
= 750 1639
imp 12004 12005
imp 5814 12006
= 902 51
= 750 2752
imp 5990 12009
imp 12008 12010
= 750 1648
imp 12004 12012
imp 12008 12013
imp 12014 89
imp 12011 12015
imp 12016 89
imp 12017 89
imp 12007 12018
imp 12019 89
imp 12020 89
imp 12003 12021
imp 12022 89
= 112 2829
imp 5990 12024
imp 5814 12025
= 112 1639
imp 12004 12027
imp 5814 12028
= 112 2752
imp 5990 12030
imp 12008 12031
= 112 1648
imp 12004 12033
imp 12008 12034
imp 12035 89
imp 12032 12036
imp 12037 89
imp 12038 89
imp 12029 12039
imp 12040 89
imp 12041 89
imp 12026 12042
imp 12043 89
= 127 2825
imp 5814 12045
imp 5813 12046
= 127 2829
imp 12008 12048
imp 5813 12049
= 935 51
= 127 1639
imp 5814 12052
imp 12051 12053
= 127 2752
imp 12008 12055
imp 12051 12056
imp 12057 89
imp 12054 12058
imp 12059 89
imp 12060 89
imp 12050 12061
imp 12062 89
imp 12063 89
imp 12047 12064
imp 12065 89
imp 5814 2840
imp 5813 12067
imp 12008 2845
imp 5813 12069
imp 5814 2850
imp 12051 12071
imp 12008 4157
imp 12051 12073
imp 12074 89
imp 12072 12075
imp 12076 89
imp 12077 89
imp 12070 12078
imp 12079 89
imp 12080 89
imp 12068 12081
imp 12082 89
imp 12083 3610
imp 12066 12084
imp 10141 12085
imp 10183 12086
+ 1469 1
= 12088 51
imp 12089 89
all 12090
imp 12091 89
= 5 2834
imp 5813 12093
imp 5913 12094
= 5 2825
imp 12051 12096
imp 5913 12097
= 1416 51
= 5 2829
imp 5813 12100
imp 12099 12101
= 5 1639
imp 12051 12103
imp 12099 12104
imp 12105 89
imp 12102 12106
imp 12107 89
imp 12108 89
imp 12098 12109
imp 12110 89
imp 12111 89
imp 12095 12112
imp 12113 89
imp 5813 2835
imp 5913 12115
imp 12051 2840
imp 5913 12117
imp 5813 2845
imp 12099 12119
imp 12051 2850
imp 12099 12121
imp 12122 89
imp 12120 12123
imp 12124 89
imp 12125 89
imp 12118 12126
imp 12127 89
imp 12128 89
imp 12116 12129
imp 12130 89
imp 12131 104
imp 12114 12132
imp 10183 12133
imp 12092 12134
all 12135
+ 1390 1
= 12137 51
imp 12138 89
all 12139
imp 12140 89
= 5 3384
imp 268 12142
imp 6070 12143
imp 2540 12093
imp 6070 12145
= 1469 51
imp 268 12096
imp 12147 12148
imp 2540 12100
imp 12147 12150
imp 12151 89
imp 12149 12152
imp 12153 89
imp 12154 89
imp 12146 12155
imp 12156 89
imp 12157 89
imp 12144 12158
imp 12159 89
imp 268 3385
imp 6070 12161
imp 2540 2835
imp 6070 12163
imp 268 2840
imp 12147 12165
imp 2540 2845
imp 12147 12167
imp 12168 89
imp 12166 12169
imp 12170 89
imp 12171 89
imp 12164 12172
imp 12173 89
imp 12174 89
imp 12162 12175
imp 12176 89
imp 12177 104
imp 12160 12178
imp 1953 12179
imp 12141 12180
all 12181
all 12182
= 5 3708
imp 268 12184
imp 1328 12185
imp 2540 12142
imp 1328 12187
imp 268 12093
imp 2544 12189
imp 2540 12096
imp 2544 12191
imp 12192 89
imp 12190 12193
imp 12194 89
imp 12195 89
imp 12188 12196
imp 12197 89
imp 12198 89
imp 12186 12199
imp 12200 89
imp 268 3709
imp 1328 12202
imp 2540 3385
imp 1328 12204
imp 268 2835
imp 2544 12206
imp 2540 2840
imp 2544 12208
imp 12209 89
imp 12207 12210
imp 12211 89
imp 12212 89
imp 12205 12213
imp 12214 89
imp 12215 89
imp 12203 12216
imp 12217 89
imp 12218 104
imp 12201 12219
imp 1953 12220
imp 2008 12221
all 12222
all 12223
all 12224
= 5 3887
imp 268 12226
imp 1328 12227
imp 2540 12184
imp 1328 12229
imp 2544 12143
imp 12231 2551
imp 12232 89
imp 12233 89
imp 12230 12234
imp 12235 89
imp 12236 89
imp 12228 12237
imp 12238 89
imp 268 3888
imp 1328 12240
imp 2540 3709
imp 1328 12242
imp 2544 12161
imp 12244 2572
imp 12245 89
imp 12246 89
imp 12243 12247
imp 12248 89
imp 12249 89
imp 12241 12250
imp 12251 89
imp 12252 104
imp 12239 12253
imp 1953 12254
imp 2008 12255
all 12256
all 12257
all 12258
all 12259
= 5 4067
imp 268 12261
imp 1328 12262
imp 2540 12226
imp 1328 12264
imp 12265 2554
imp 12266 89
imp 12267 89
imp 12263 12268
imp 12269 89
imp 268 4068
imp 1328 12271
imp 2540 3888
imp 1328 12273
imp 12274 2575
imp 12275 89
imp 12276 89
imp 12272 12277
imp 12278 89
imp 12279 104
imp 12270 12280
imp 1953 12281
imp 2008 12282
all 12283
all 12284
all 12285
all 12286
all 12287
imp 268 7002
imp 1328 12289
imp 12290 2557
imp 12291 89
imp 1328 6953
imp 12293 2578
imp 12294 89
imp 12295 104
imp 12292 12296
imp 1953 12297
imp 2008 12298
all 12299
all 12300
all 12301
all 12302
all 12303
all 12304
spec 2591 2829 3613
spec 12305 1639 12306
spec 12288 2752 12307
spec 12260 1648 12308
spec 12225 902 12309
spec 12183 757 12310
spec 12136 112 12311
spec 12087 750 12312
mp 10141 12313 3613
mp 10136 12314 3613
= 3539 0
= 112 7797
imp 12316 12317
= 3022 0
* 2752 902
= 112 12320
imp 12319 12321
imp 12316 89
imp 12319 89
imp 12324 12026
imp 12323 12325
imp 12324 12029
imp 12323 12327
imp 12324 12032
imp 12323 12329
imp 12324 12035
imp 12323 12331
imp 12332 89
imp 12330 12333
imp 12334 89
imp 12335 89
imp 12328 12336
imp 12337 89
imp 12338 89
imp 12326 12339
imp 12340 89
imp 12341 89
imp 12322 12342
imp 12343 89
imp 12344 89
imp 12318 12345
imp 12346 89
= 4816 0
imp 12348 89
= 1 7951
imp 12348 12350
* 1639 935
= 1 12352
imp 12316 12353
imp 12323 12068
imp 12349 12355
imp 12323 12070
imp 12349 12357
imp 12323 12072
imp 12349 12359
imp 12323 12074
imp 12349 12361
imp 12362 89
imp 12360 12363
imp 12364 89
imp 12365 89
imp 12358 12366
imp 12367 89
imp 12368 89
imp 12356 12369
imp 12370 89
imp 12371 89
imp 12354 12372
imp 12373 89
imp 12374 89
imp 12351 12375
imp 12376 89
imp 12377 12083
imp 12323 12378
imp 12349 12379
= 2899 0
imp 12381 89
imp 12381 2827
* 2829 1416
= 1 12384
imp 12348 12385
imp 5913 2836
imp 12349 12387
imp 12382 12388
imp 5913 2841
imp 12349 12390
imp 12382 12391
imp 12099 2846
imp 12349 12393
imp 12382 12394
imp 12099 2851
imp 12349 12396
imp 12382 12397
imp 12398 89
imp 12395 12399
imp 12400 89
imp 12401 89
imp 12392 12402
imp 12403 89
imp 12404 89
imp 12389 12405
imp 12406 89
imp 12407 89
imp 12386 12408
imp 12409 89
imp 12410 89
imp 12383 12411
imp 12412 89
imp 12396 89
imp 12393 12414
imp 12415 89
imp 12416 89
imp 12390 12417
imp 12418 89
imp 12419 89
imp 12387 12420
imp 12421 89
imp 12413 12422
imp 12349 12423
imp 12382 12424
all 12425
= 2886 0
imp 12427 89
imp 12427 3379
imp 12381 3382
imp 12382 3387
imp 12428 12431
imp 12382 3391
imp 12428 12433
imp 12382 3395
imp 12428 12435
imp 12382 3399
imp 12428 12437
imp 12438 89
imp 12436 12439
imp 12440 89
imp 12441 89
imp 12434 12442
imp 12443 89
imp 12444 89
imp 12432 12445
imp 12446 89
imp 12447 89
imp 12430 12448
imp 12449 89
imp 12450 89
imp 12429 12451
imp 12452 89
imp 3399 89
imp 3395 12454
imp 12455 89
imp 12456 89
imp 3391 12457
imp 12458 89
imp 12459 89
imp 3387 12460
imp 12461 89
imp 12453 12462
imp 12382 12463
imp 12428 12464
all 12465
all 12466
= 3433 0
imp 12468 89
imp 12468 3703
imp 1328 3706
imp 2594 3711
imp 12469 12472
imp 2594 3715
imp 12469 12474
imp 2594 3718
imp 12469 12476
imp 2594 3721
imp 12469 12478
imp 12479 89
imp 12477 12480
imp 12481 89
imp 12482 89
imp 12475 12483
imp 12484 89
imp 12485 89
imp 12473 12486
imp 12487 89
imp 12488 89
imp 12471 12489
imp 12490 89
imp 12491 89
imp 12470 12492
imp 12493 89
imp 3721 89
imp 3718 12495
imp 12496 89
imp 12497 89
imp 3715 12498
imp 12499 89
imp 12500 89
imp 3711 12501
imp 12502 89
imp 12494 12503
imp 2594 12504
imp 12469 12505
all 12506
all 12507
all 12508
imp 1446 3882
imp 1328 3885
imp 2594 3890
imp 2593 12512
imp 2594 3894
imp 2593 12514
imp 2594 3897
imp 2593 12516
imp 2594 3900
imp 2593 12518
imp 12519 89
imp 12517 12520
imp 12521 89
imp 12522 89
imp 12515 12523
imp 12524 89
imp 12525 89
imp 12513 12526
imp 12527 89
imp 12528 89
imp 12511 12529
imp 12530 89
imp 12531 89
imp 12510 12532
imp 12533 89
imp 3900 89
imp 3897 12535
imp 12536 89
imp 12537 89
imp 3894 12538
imp 12539 89
imp 12540 89
imp 3890 12541
imp 12542 89
imp 12534 12543
imp 2594 12544
imp 2593 12545
all 12546
all 12547
all 12548
all 12549
imp 1446 4062
imp 1328 4065
imp 2594 4070
imp 2593 12553
imp 2594 4074
imp 2593 12555
imp 2594 4077
imp 2593 12557
imp 12558 2619
imp 12559 89
imp 12560 89
imp 12556 12561
imp 12562 89
imp 12563 89
imp 12554 12564
imp 12565 89
imp 12566 89
imp 12552 12567
imp 12568 89
imp 12569 89
imp 12551 12570
imp 12571 89
imp 4077 2634
imp 12573 89
imp 12574 89
imp 4074 12575
imp 12576 89
imp 12577 89
imp 4070 12578
imp 12579 89
imp 12572 12580
imp 2594 12581
imp 2593 12582
all 12583
all 12584
all 12585
all 12586
all 12587
imp 1446 4230
imp 2594 4238
imp 2593 12590
imp 2594 4242
imp 2593 12592
imp 12593 2622
imp 12594 89
imp 12595 89
imp 12591 12596
imp 12597 89
imp 12598 89
imp 2600 12599
imp 12600 89
imp 12601 89
imp 12589 12602
imp 12603 89
imp 4242 2637
imp 12605 89
imp 12606 89
imp 4238 12607
imp 12608 89
imp 12604 12609
imp 2594 12610
imp 2593 12611
all 12612
all 12613
all 12614
all 12615
all 12616
all 12617
imp 2594 4371
imp 2593 12619
imp 12620 2625
imp 12621 89
imp 12622 89
imp 2600 12623
imp 12624 89
imp 12625 89
imp 2597 12626
imp 12627 89
imp 4371 2640
imp 12629 89
imp 12628 12630
imp 2594 12631
imp 2593 12632
all 12633
all 12634
all 12635
all 12636
all 12637
all 12638
all 12639
spec 2653 2829 3613
spec 12640 1639 12641
spec 12618 2752 12642
spec 12588 1648 12643
spec 12550 3539 12644
spec 12509 3022 12645
spec 12467 902 12646
spec 12426 757 12647
spec 12380 112 12648
mp 12323 12649 3613
mp 12324 12650 3613
= 112 935
imp 1689 12652
= 1701 1416
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 1699 12658
imp 12659 89
imp 1695 12660
imp 12661 89
imp 12653 12662
imp 12663 89
= 757 3022
imp 1689 12665
= 5801 3539
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 5800 12671
imp 12672 89
imp 1695 12673
imp 12674 89
imp 12666 12675
imp 12676 89
= 902 3539
imp 1689 12678
= 5943 4816
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 5942 12684
imp 12685 89
imp 1695 12686
imp 12687 89
imp 12679 12688
imp 12689 89
imp 2655 5813
* 51 1416
+ 12692 1
= 12693 1416
imp 12694 89
imp 2664 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 2660 12700
imp 12701 89
imp 12691 12702
imp 12703 89
imp 2655 12319
* 51 3539
+ 12706 1
= 12707 3539
imp 12708 89
imp 2664 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 2660 12714
imp 12715 89
imp 12705 12716
imp 12717 89
imp 2655 12316
* 51 4816
+ 12720 1
= 12721 4816
imp 12722 89
imp 2664 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 2660 12728
imp 12729 89
imp 12719 12730
imp 12731 89
imp 2961 509
imp 12733 89
imp 12734 89
imp 466 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 2655 12348
* 51 2899
+ 12745 1
= 12746 2899
imp 12747 89
imp 2664 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 2660 12753
imp 12754 89
imp 12744 12755
imp 12756 89
imp 2655 5913
* 51 1469
+ 12759 1
= 12760 1469
imp 12761 89
imp 2664 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 2660 12767
imp 12768 89
imp 12758 12769
imp 12770 89
= 935 4816
imp 1689 12772
= 6100 2899
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
imp 6099 12778
imp 12779 89
imp 1695 12780
imp 12781 89
imp 12773 12782
imp 12783 89
imp 1689 2942
= 1754 1469
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 1753 12790
imp 12791 89
imp 1695 12792
imp 12793 89
imp 12785 12794
imp 12795 89
imp 12796 12377
imp 12690 12797
imp 12784 12798
imp 12771 12799
imp 12732 12800
imp 12757 12801
imp 12743 12802
imp 2655 12381
* 51 2886
+ 12805 1
= 12806 2886
imp 12807 89
imp 2664 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 2660 12813
imp 12814 89
imp 12804 12815
imp 12816 89
imp 2655 6070
* 51 1390
+ 12819 1
= 12820 1390
imp 12821 89
imp 2664 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 2660 12827
imp 12828 89
imp 12818 12829
imp 12830 89
= 1416 2899
imp 1689 12832
= 6245 2886
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 6244 12838
imp 12839 89
imp 1695 12840
imp 12841 89
imp 12833 12842
imp 12843 89
= 5 4816
imp 1689 12845
= 2801 2899
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 2800 12851
imp 12852 89
imp 1695 12853
imp 12854 89
imp 12846 12855
imp 12856 89
imp 1689 3622
= 1754 1390
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 1753 12863
imp 12864 89
imp 1695 12865
imp 12866 89
imp 12858 12867
imp 12868 89
imp 12869 12413
imp 12857 12870
imp 12844 12871
imp 12831 12872
imp 12757 12873
imp 12817 12874
imp 12743 12875
all 12876
imp 2655 12427
* 51 3433
+ 12879 1
= 12880 3433
imp 12881 89
imp 2664 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 2660 12887
imp 12888 89
imp 12878 12889
imp 12890 89
imp 2655 6215
* 51 1648
+ 12893 1
= 12894 1648
imp 12895 89
imp 2664 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 2660 12901
imp 12902 89
imp 12892 12903
imp 12904 89
= 17 2886
imp 1689 12906
= 2784 3433
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 2783 12912
imp 12913 89
imp 1695 12914
imp 12915 89
imp 12907 12916
imp 12917 89
= 5 2899
imp 1689 12919
= 2801 2886
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 2800 12925
imp 12926 89
imp 1695 12927
imp 12928 89
imp 12920 12929
imp 12930 89
imp 7750 12453
imp 12931 12932
imp 12918 12933
imp 12905 12934
imp 12817 12935
imp 12891 12936
imp 12743 12937
all 12938
all 12939
imp 2655 12468
* 51 3755
+ 12942 1
= 12943 3755
imp 12944 89
imp 2664 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 2660 12950
imp 12951 89
imp 12941 12952
imp 12953 89
imp 2655 1328
* 51 127
+ 12956 1
= 12957 2752
imp 12958 89
imp 2664 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 2660 12964
imp 12965 89
imp 12955 12966
imp 12967 89
= 17 3433
imp 1689 12969
= 2784 3755
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 2783 12975
imp 12976 89
imp 1695 12977
imp 12978 89
imp 12970 12979
imp 12980 89
= 5 2886
imp 1689 12982
= 2801 3433
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 2800 12988
imp 12989 89
imp 1695 12990
imp 12991 89
imp 12983 12992
imp 12993 89
imp 12427 3706
imp 12428 3711
imp 12469 12996
imp 12428 3715
imp 12469 12998
imp 12428 3718
imp 12469 13000
imp 12428 3721
imp 12469 13002
imp 13003 89
imp 13001 13004
imp 13005 89
imp 13006 89
imp 12999 13007
imp 13008 89
imp 13009 89
imp 12997 13010
imp 13011 89
imp 13012 89
imp 12995 13013
imp 13014 89
imp 13015 89
imp 12470 13016
imp 13017 89
imp 2824 13018
imp 12994 13019
imp 12981 13020
imp 12968 13021
imp 12891 13022
imp 12954 13023
imp 12743 13024
all 13025
all 13026
all 13027
= 3755 0
imp 2655 13029
* 51 4849
+ 13031 1
= 13032 4849
imp 13033 89
imp 2664 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 2660 13039
imp 13040 89
imp 13030 13041
imp 13042 89
imp 2655 1446
* 51 359
+ 13045 1
= 13046 3755
imp 13047 89
imp 2664 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 2660 13053
imp 13054 89
imp 13044 13055
imp 13056 89
= 12957 1639
imp 13058 89
imp 2664 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 2660 13064
imp 13065 89
imp 12955 13066
imp 13067 89
= 17 3755
imp 1689 13069
= 2784 4849
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 2783 13075
imp 13076 89
imp 1695 13077
imp 13078 89
imp 13070 13079
imp 13080 89
imp 13029 3882
imp 13029 89
imp 13083 3891
imp 13083 3895
imp 13083 3898
imp 13083 3901
imp 13087 89
imp 13086 13088
imp 13089 89
imp 13090 89
imp 13085 13091
imp 13092 89
imp 13093 89
imp 13084 13094
imp 13095 89
imp 13096 89
imp 3886 13097
imp 13098 89
imp 13099 89
imp 13082 13100
imp 13101 89
imp 2824 13102
imp 2812 13103
imp 13081 13104
imp 13068 13105
imp 13057 13106
imp 13043 13107
imp 12743 13108
all 13109
all 13110
all 13111
all 13112
imp 2655 1445
+ 8651 1
= 13115 4917
imp 13116 89
imp 2664 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 2660 13122
imp 13123 89
imp 13114 13124
imp 13125 89
= 13046 4849
imp 13127 89
imp 2664 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 2660 13133
imp 13134 89
imp 13044 13135
imp 13136 89
= 12957 2829
imp 13138 89
imp 2664 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 2660 13144
imp 13145 89
imp 12955 13146
imp 13147 89
imp 13148 4100
imp 13137 13149
imp 13126 13150
imp 12743 13151
all 13152
all 13153
all 13154
all 13155
all 13156
= 2701 453
imp 13158 89
all 13159
imp 13160 89
+ 458 935
= 17 13162
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 13161 13167
imp 13168 89
imp 13169 89
imp 2961 13170
imp 13171 89
imp 13172 89
imp 466 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
= 2737 5925
imp 13182 89
imp 2735 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 2731 13188
imp 13189 89
imp 2727 13190
imp 13191 89
= 2751 4917
imp 13193 89
imp 2735 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 2731 13199
imp 13200 89
imp 2749 13201
imp 13202 89
imp 13203 5039
imp 13192 13204
imp 13181 13205
all 13206
all 13207
all 13208
all 13209
all 13210
all 13211
= 2737 6082
imp 13213 89
imp 2735 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 2731 13219
imp 13220 89
imp 2727 13221
imp 13222 89
= 2751 5925
imp 13224 89
imp 2735 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 2731 13230
imp 13231 89
imp 2749 13232
imp 13233 89
imp 5003 4401
imp 13234 13235
imp 13223 13236
imp 2725 13237
all 13238
all 13239
all 13240
all 13241
all 13242
all 13243
all 13244
spec 13245 0 3613
spec 13212 51 13246
spec 13157 3539 13247
spec 13113 3022 13248
spec 13028 935 13249
spec 12940 902 13250
spec 12877 757 13251
spec 12803 112 13252
spec 520 450 3613
mp 12743 13253 13254
+ 12706 0
= 13256 3539
imp 13257 89
imp 2660 13258
imp 13259 89
imp 12725 12757
= 2665 2899
imp 13262 89
imp 2664 13263
imp 13264 89
= 11944 2886
imp 13266 89
imp 2664 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 2660 13272
imp 13273 89
imp 11943 13274
imp 13275 89
imp 13265 13276
all 13277
= 254 2886
imp 13279 89
imp 253 13280
imp 13281 89
= 280 3433
imp 13283 89
imp 278 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 274 13289
imp 13290 89
imp 270 13291
imp 13292 89
imp 13282 13293
all 13294
all 13295
spec 295 3539 3613
spec 13296 51 13297
spec 13278 3539 13298
spec 13261 0 13299
spec 229 0 3613
mp 2660 3613 13301
+ 12720 0
= 13303 1
+ 1390 1390
+ 902 13305
= 1 4816
= 4816 1
+ 13305 902
+ 1648 1648
+ 13310 935
= 13311 1
+ 902 1390
+ 1390 13313
+ 1648 10137
+ 1648 1
+ 935 13316
= 13315 13317
+ 2752 8
+ 2752 1
+ 5 13320
= 13319 13321
all 13322
spec 34 1390 3613
spec 13323 902 13324
spec 13318 1390 13325
+ 1390 902
+ 1390 13327
+ 1648 1649
= 13329 13316
+ 1 1648
= 13316 13331
spec 15 1390 3613
spec 13332 902 13333
refl 13328
law 13335
subst 13330 13327 13313 13334 13336
+ 13310 1
+ 1648 13316
= 13338 13339
+ 2752 5
+ 13341 1
= 13342 13319
all 13343
spec 23 1390 3613
spec 13344 1390 13345
spec 13340 902 13346
subst 13312 13328 13314 13337 13347
subst 13312 13314 13306 13326 13348
+ 1 935
= 4816 13350
= 3815 1
* 8647 1390
* 8647 1648
= 13354 1
+ 12819 12819
+ 12893 12893
= 13357 1
+ 1390 12819
+ 1648 12893
= 13360 13316
spec 56 1390 3613
refl 13359
law 13363
subst 13361 12819 1390 13362 13364
+ 1 12893
= 13357 13366
refl 13356
law 13368
subst 13367 12819 1390 13362 13369
subst 13358 13359 13305 13365 13370
spec 8671 1390 8678
subst 13355 13356 13305 13371 13372
* 1 1648
= 3815 13374
refl 3538
law 13376
subst 13375 450 8647 8698 13377
subst 13352 13353 13305 13373 13378
refl 3539
law 13380
subst 13351 3538 13305 13379 13381
subst 13308 13309 13306 13349 13382
subst 13307 3539 13306 13383 13381
+ 13306 0
add0 13306
law 13386
= 13303 10868
= 12720 1
* 51 13306
+ 935 13310
* 51 13391
= 13392 1
* 51 902
* 51 13305
+ 13394 13395
* 51 935
* 51 13310
+ 13397 13398
= 13399 1
+ 902 13395
+ 935 13398
= 13402 10137
= 13398 1
* 51 13316
+ 12893 55
= 13405 13406
spec 10841 1390 10842
spec 13407 1390 13408
subst 13404 13356 13305 13371 13409
refl 13401
law 13411
subst 13403 13395 13305 13410 13412
+ 1 13398
= 13399 13414
spec 56 902 3613
refl 13396
law 13417
subst 13415 13394 902 13416 13418
subst 13400 13401 13306 13413 13419
* 51 10137
+ 13397 55
= 13421 13422
spec 10841 902 10842
spec 13423 13305 13424
subst 13393 13396 13306 13420 13425
= 12720 55
refl 12706
law 13428
subst 13427 3539 13306 13383 13429
subst 13389 13390 13306 13426 13430
refl 13256
law 13432
subst 13388 12706 13306 13431 13433
subst 13304 13385 13306 13387 13434
subst 13304 13306 3539 13384 13435
mp 13257 13302 13436
intro 13437
mp 13260 13300 13438
mp 12732 13255 13439
* 51 3022
+ 13441 0
= 13442 3022
imp 13443 89
imp 2660 13444
imp 13445 89
imp 12711 12732
= 2665 4816
imp 13448 89
imp 2664 13449
imp 13450 89
= 11944 2899
imp 13452 89
imp 2664 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 2660 13458
imp 13459 89
imp 11943 13460
imp 13461 89
imp 13451 13462
all 13463
= 254 2899
imp 13465 89
imp 253 13466
imp 13467 89
= 280 2886
imp 13469 89
imp 278 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 274 13475
imp 13476 89
imp 270 13477
imp 13478 89
imp 13468 13479
all 13480
all 13481
spec 295 3022 3613
spec 13482 51 13483
spec 13464 3022 13484
spec 13447 0 13485
= 13256 1
+ 1469 1469
+ 757 13488
= 1 3539
= 3539 1
+ 13488 757
= 13309 1
+ 757 1469
+ 1469 13494
+ 1390 10132
+ 902 12137
= 13496 13497
+ 1648 8
+ 5 13316
= 13499 13500
all 13501
spec 34 1469 3613
spec 13502 757 13503
spec 13498 1469 13504
+ 1469 757
+ 1469 13506
= 13328 12137
+ 1 1390
= 12137 13509
spec 15 1469 3613
spec 13510 757 13511
refl 13507
law 13513
subst 13508 13506 13494 13512 13514
+ 13305 1
+ 1390 12137
= 13516 13517
+ 1648 5
+ 13519 1
= 13520 13499
all 13521
spec 23 1469 3613
spec 13522 1469 13523
spec 13518 757 13524
subst 13493 13507 13495 13515 13525
subst 13493 13495 13489 13505 13526
+ 1 902
= 3539 13528
= 3538 1
* 8647 1469
= 13353 1
+ 12759 12759
= 13356 1
+ 1469 12759
= 13359 12137
spec 56 1469 3613
refl 13535
law 13538
subst 13536 12759 1469 13537 13539
+ 1 12819
= 13356 13541
refl 13533
law 13543
subst 13542 12759 1469 13537 13544
subst 13534 13535 13488 13540 13545
spec 8671 1469 8678
subst 13532 13533 13488 13546 13547
* 1 1390
= 3538 13549
refl 3021
law 13551
subst 13550 450 8647 8698 13552
subst 13530 13531 13488 13548 13553
refl 3022
law 13555
subst 13529 3021 13488 13554 13556
subst 13491 13492 13489 13527 13557
subst 13490 3022 13489 13558 13556
+ 13489 0
add0 13489
law 13561
= 13256 10868
= 12706 1
* 51 13489
= 13390 1
* 51 13488
+ 8653 13567
= 13396 1
+ 757 13567
= 13401 10132
= 13395 1
* 51 12137
+ 12819 55
= 13573 13574
spec 10841 1469 10842
spec 13575 1469 13576
subst 13572 13533 13488 13546 13577
refl 13570
law 13579
subst 13571 13567 13488 13578 13580
+ 1 13395
= 13396 13582
spec 56 757 3613
refl 13568
law 13585
subst 13583 8653 757 13584 13586
subst 13569 13570 13489 13581 13587
* 51 10132
+ 13394 55
= 13589 13590
spec 10841 757 10842
spec 13591 13488 13592
subst 13566 13568 13489 13588 13593
= 12706 55
refl 13441
law 13596
subst 13595 3022 13489 13558 13597
subst 13564 13565 13489 13594 13598
refl 13442
law 13600
subst 13563 13441 13489 13599 13601
subst 13487 13560 13489 13562 13602
subst 13487 13489 3022 13559 13603
mp 13443 13302 13604
intro 13605
mp 13446 13486 13606
mp 12718 13440 13607
+ 13397 0
= 13609 935
imp 13610 89
imp 2660 13611
imp 13612 89
imp 12697 12771
= 2665 1469
imp 13615 89
imp 2664 13616
imp 13617 89
= 11944 1390
imp 13619 89
imp 2664 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 2660 13625
imp 13626 89
imp 11943 13627
imp 13628 89
imp 13618 13629
all 13630
= 254 1390
imp 13632 89
imp 253 13633
imp 13634 89
= 280 1648
imp 13636 89
imp 278 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 274 13642
imp 13643 89
imp 270 13644
imp 13645 89
imp 13635 13646
all 13647
all 13648
spec 295 935 3613
spec 13649 51 13650
spec 13631 935 13651
spec 13614 0 13652
+ 12692 0
= 13654 1
+ 935 0
add0 935
law 13657
= 13654 10868
spec 56 935 3613
refl 13609
law 13661
subst 13659 13397 935 13660 13662
subst 13655 13656 935 13658 13663
mp 13610 13302 13664
intro 13665
mp 13613 13653 13666
mp 12704 13608 13667
= 3539 3539
imp 13669 89
imp 5942 13670
imp 13671 89
+ 3815 1
= 13673 4816
imp 13674 89
imp 1753 13675
imp 13676 89
imp 1689 13307
= 1754 2899
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 1753 13683
imp 13684 89
imp 1695 13685
imp 13686 89
imp 13678 13687
imp 13688 89
imp 13677 13689
= 10677 2899
imp 13691 89
imp 1753 13692
imp 13693 89
= 1 2899
imp 1689 13695
= 1754 2886
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 1753 13701
imp 13702 89
imp 1695 13703
imp 13704 89
imp 13696 13705
imp 13706 89
imp 13694 13707
all 13708
= 1 2886
imp 268 13710
= 314 3433
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 253 13716
imp 13717 89
imp 274 13718
imp 13719 89
imp 13711 13720
imp 13721 89
imp 13282 13722
all 13723
all 13724
spec 329 3539 3613
spec 13725 450 13726
spec 13709 1390 13727
spec 13690 902 13728
= 10179 5
imp 13730 89
all 13731
imp 13732 89
= 5962 6
imp 13734 89
all 13735
imp 13736 89
imp 13733 13737
spec 175 902 3613
spec 13738 51 13739
mp 10141 13740 3613
mp 5942 3613 13741
mp 13669 13742 13381
intro 13743
mp 13672 13729 13744
mp 12690 13668 13745
= 3022 3022
imp 13747 89
imp 5800 13748
imp 13749 89
+ 3538 1
= 13751 3539
imp 13752 89
imp 1753 13753
imp 13754 89
imp 1689 13490
= 1754 4816
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 1753 13761
imp 13762 89
imp 1695 13763
imp 13764 89
imp 13756 13765
imp 13766 89
imp 13755 13767
= 10677 4816
imp 13769 89
imp 1753 13770
imp 13771 89
imp 13772 13689
all 13773
imp 268 13695
= 314 2886
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 253 13780
imp 13781 89
imp 274 13782
imp 13783 89
imp 13775 13784
imp 13785 89
imp 13468 13786
all 13787
all 13788
spec 329 3022 3613
spec 13789 450 13790
spec 13774 1469 13791
spec 13768 757 13792
= 10137 5
imp 13794 89
all 13795
imp 13796 89
= 2701 6
imp 13798 89
all 13799
imp 13800 89
imp 13797 13801
spec 175 757 3613
spec 13802 51 13803
mp 10136 13804 3613
mp 5800 3613 13805
mp 13747 13806 13556
intro 13807
mp 13750 13793 13808
mp 12677 13746 13809
= 13046 1416
imp 13811 89
imp 2664 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 2660 13817
imp 13818 89
imp 13044 13819
imp 13820 89
imp 13618 89
all 13822
imp 13823 89
imp 2660 13824
imp 13825 89
imp 2656 13826
imp 13827 89
imp 13828 2942
spec 2678 935 3613
spec 13829 127 13830
= 9016 1469
imp 13832 89
imp 336 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 223 13838
imp 13839 89
imp 9015 13840
imp 13841 89
spec 11992 359 11993
mp 2985 13843 3613
subst 13842 359 51 13844 3613
mp 13821 13831 13845
subst 9788 127 935 13846 3613
mp 12664 13810 13847
mp 12347 12651 13848
mp 12044 12315 13849
mp 12023 13850 3613
subst 3610 750 1 12000 13851
intro 13852
intro 13853
intro 13854
intro 13855
intro 13856
intro 13857
gen 13858
gen 13859
gen 13860
gen 13861
gen 13862
gen 13863
intro 13864
intro 13865
intro 13866
intro 13867
intro 13868
intro 13869
intro 13870
intro 13871
gen 13872
gen 13873
gen 13874
gen 13875
gen 13876
gen 13877
gen 13878
gen 13879
gen 13880
gen 13881
gen 13882
mp 3063 11880 13883
intro 13884
= 17 2680
imp 1689 13886
= 2784 2684
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 2783 13892
imp 13893 89
imp 1695 13894
imp 13895 89
imp 13887 13896
imp 13897 89
= 5 2684
imp 1689 13899
+ 3208 127
= 2801 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 2800 13906
imp 13907 89
imp 1695 13908
imp 13909 89
imp 13900 13910
imp 13911 89
= 1 2684
imp 1689 13913
= 1754 13901
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 1753 13919
imp 13920 89
imp 1695 13921
imp 13922 89
imp 13914 13923
imp 13924 89
imp 13925 104
imp 13912 13926
= 5 13901
imp 1689 13928
+ 3215 359
= 2801 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 2800 13935
imp 13936 89
imp 1695 13937
imp 13938 89
imp 13929 13939
imp 13940 89
= 1 13901
imp 1689 13942
= 1754 13930
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 1753 13948
imp 13949 89
imp 1695 13950
imp 13951 89
imp 13943 13952
imp 13953 89
imp 13954 104
imp 13941 13955
all 13956
= 5 13930
imp 268 13958
+ 2938 750
= 1051 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 952 13965
imp 13966 89
imp 274 13967
imp 13968 89
imp 13959 13969
imp 13970 89
= 1 13930
imp 268 13972
= 314 13960
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 253 13978
imp 13979 89
imp 274 13980
imp 13981 89
imp 13973 13982
imp 13983 89
imp 13984 104
imp 13971 13985
all 13986
all 13987
spec 1067 2680 3613
spec 13988 450 13989
spec 13957 1 13990
spec 13927 17 13991
mp 2695 13992 3613
= 2680 2680
imp 13994 89
imp 2783 13995
imp 13996 89
= 10682 2684
imp 13998 89
imp 1753 13999
imp 14000 89
imp 14001 13925
= 10677 13901
imp 14003 89
imp 1753 14004
imp 14005 89
imp 14006 13954
all 14007
= 254 13930
imp 14009 89
imp 253 14010
imp 14011 89
imp 14012 13984
all 14013
all 14014
spec 329 2680 3613
spec 14015 450 14016
spec 14008 5 14017
spec 14002 17 14018
imp 848 7558
spec 175 17 3613
spec 14020 51 14021
mp 1953 14022 3613
mp 2783 3613 14023
refl 2680
law 14025
mp 13994 14024 14026
intro 14027
mp 13997 14019 14028
mp 13898 13993 14029
intro 14030
gen 14031
intro 14032
gen 14033
gen 14034
mp 2700 13885 14035
intro 14036
= 11944 17
imp 14038 89
imp 2664 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 2660 14044
imp 14045 89
imp 11943 14046
imp 14047 89
= 11944 112
imp 14049 89
imp 2664 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 2660 14055
imp 14056 89
imp 11943 14057
imp 14058 89
= 2665 112
imp 14060 89
imp 2664 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 2660 14066
imp 14067 89
imp 2656 14068
imp 14069 89
imp 14070 104
imp 14059 14071
= 11944 127
imp 14073 89
imp 2664 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 2660 14079
imp 14080 89
imp 11943 14081
imp 14082 89
= 2665 127
imp 14084 89
imp 2664 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 2660 14090
imp 14091 89
imp 2656 14092
imp 14093 89
imp 14094 104
imp 14083 14095
all 14096
imp 1638 104
imp 2463 14098
all 14099
all 14100
spec 1086 5 3613
spec 14101 51 14102
spec 14097 1 14103
spec 14072 5 14104
mp 2676 14105 3613
+ 452 0
= 14107 5
imp 14108 89
imp 2660 14109
imp 14110 89
imp 2655 268
+ 9916 1
= 14113 112
imp 14114 89
imp 2664 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 2660 14120
imp 14121 89
imp 14112 14122
imp 14123 89
imp 14041 14124
imp 14063 14083
all 14126
imp 3194 2463
all 14128
all 14129
spec 295 5 3613
spec 14130 51 14131
spec 14127 5 14132
spec 14125 0 14133
+ 9914 0
= 14135 1
add0 5
law 14137
= 14135 10868
spec 56 5 3613
refl 14107
law 14141
subst 14139 452 5 14140 14142
subst 14136 10870 5 14138 14143
mp 14108 13302 14144
intro 14145
mp 14111 14134 14146
mp 14048 14106 14147
intro 14148
gen 14149
gen 14150
mp 2679 14037 14151
intro 14152
mp 2630 3613 3613
intro 14154
intro 14155
mp 2632 3613 14156
intro 14157
dne 14158
mp 2627 3613 3613
intro 14160
intro 14161
mp 2629 14159 14162
intro 14163
dne 14164
mp 2605 3613 3613
intro 14166
intro 14167
mp 2626 14165 14168
intro 14169
dne 14170
mp 2593 14171 3613
mp 2594 14172 3613
mp 268 14173 3613
mp 269 14174 3613
intro 14175
intro 14176
mp 2603 3613 14177
mp 2624 3613 3613
intro 14179
intro 14180
mp 2626 14165 14181
intro 14182
dne 14183
mp 2610 3613 3613
intro 14185
intro 14186
mp 2623 14184 14187
intro 14188
dne 14189
mp 2593 14190 3613
mp 2594 14191 3613
mp 268 14192 3613
mp 2606 14193 3613
intro 14194
intro 14195
mp 2608 3613 14196
mp 2621 3613 3613
intro 14198
intro 14199
mp 2623 14184 14200
intro 14201
dne 14202
mp 2614 3613 3613
intro 14204
intro 14205
mp 2620 14203 14206
intro 14207
dne 14208
mp 2593 14209 3613
mp 2594 14210 3613
mp 2540 14211 3613
mp 269 14212 3613
intro 14213
intro 14214
mp 2612 3613 14215
mp 2618 3613 3613
intro 14217
intro 14218
mp 2620 14203 14219
intro 14220
dne 14221
mp 2593 14222 3613
mp 2594 14223 3613
mp 2540 14224 3613
mp 2606 14225 3613
intro 14226
intro 14227
mp 2616 14216 14228
intro 14229
mp 2636 14197 14230
intro 14231
mp 2639 14178 14232
intro 14233
intro 14234
intro 14235
intro 14236
gen 14237
gen 14238
gen 14239
gen 14240
gen 14241
gen 14242
gen 14243
gen 14244
gen 14245
mp 2654 14153 14246
intro 14247
mp 2577 3613 3613
intro 14249
intro 14250
mp 2579 3613 14251
intro 14252
dne 14253
mp 2574 3613 3613
intro 14255
intro 14256
mp 2576 14254 14257
intro 14258
dne 14259
mp 2571 3613 3613
intro 14261
intro 14262
mp 2573 14260 14263
intro 14264
dne 14265
mp 2544 14266 3613
mp 2540 14267 3613
subst 1748 1 127 14268 11645
mp 2556 3613 3613
intro 14270
intro 14271
mp 2558 3613 14272
intro 14273
dne 14274
mp 2553 3613 3613
intro 14276
intro 14277
mp 2555 14275 14278
intro 14279
dne 14280
mp 2550 3613 3613
intro 14282
intro 14283
mp 2552 14281 14284
intro 14285
dne 14286
mp 2544 14287 3613
mp 2540 14288 3613
subst 402 127 1 14269 14289
intro 14290
mp 2540 14291 11707
mp 104 3613 14292
intro 14293
mp 2568 3613 3613
intro 14295
intro 14296
mp 2573 14260 14297
intro 14298
dne 14299
mp 2544 14300 3613
mp 268 14301 3613
subst 1748 1 359 14302 11645
mp 2547 3613 3613
intro 14304
intro 14305
mp 2552 14281 14306
intro 14307
dne 14308
mp 2544 14309 3613
mp 268 14310 3613
subst 402 359 1 14303 14311
mp 104 3613 14312
intro 14313
mp 11609 14294 14314
intro 14315
dne 14316
intro 14317
mp 2544 14318 11757
mp 104 3613 14319
intro 14320
mp 2565 3613 3613
intro 14322
intro 14323
mp 2576 14254 14324
intro 14325
dne 14326
mp 1328 14327 3613
mp 2540 14328 3613
subst 1748 1 750 14329 11645
mp 2543 3613 3613
intro 14331
intro 14332
mp 2555 14275 14333
intro 14334
dne 14335
mp 1328 14336 3613
mp 2540 14337 3613
subst 402 750 1 14330 14338
intro 14339
mp 2540 14340 11707
mp 104 3613 14341
intro 14342
mp 2562 3613 3613
intro 14344
intro 14345
mp 2579 3613 14346
intro 14347
dne 14348
mp 1328 14349 3613
mp 268 14350 3613
subst 1748 1 757 14351 11645
mp 2539 3613 3613
intro 14353
intro 14354
mp 2558 3613 14355
intro 14356
dne 14357
mp 1328 14358 3613
mp 268 14359 3613
subst 402 757 1 14352 14360
mp 104 3613 14361
intro 14362
mp 11609 14343 14363
intro 14364
dne 14365
mp 104 3613 14366
intro 14367
mp 2594 14321 14368
intro 14369
dne 14370
intro 14371
intro 14372
intro 14373
intro 14374
gen 14375
gen 14376
gen 14377
gen 14378
gen 14379
gen 14380
gen 14381
gen 14382
mp 2592 14248 14383
intro 14384
imp 336 2535
all 14386
all 14387
= 7 6
imp 14389 89
all 14390
imp 14391 89
= 7 168
imp 14393 89
all 14394
imp 14395 89
imp 14396 2535
spec 14387 193 3613
spec 14397 1 14398
spec 92 193 3613
mp 14392 14399 14400
gen 14401
intro 14402
all 14397
imp 14387 14404
all 14405
= 7 0
imp 14407 89
all 14408
imp 14409 89
imp 14410 2535
all 14411
ind 14387
spec 181 1 3613
imp 97 186
imp 470 14415
= 380 5
imp 14417 89
all 14418
imp 14419 89
imp 108 14420
imp 2321 14421
all 14422
spec 125 193 3613
spec 14423 0 14424
spec 14416 1 14425
mp 14410 14426 3613
spec 97 1 3613
mp 97 14427 14428
mp 180 14414 14429
intro 14430
dne 14431
intro 14432
gen 14433
mp 14412 14413 14434
imp 1689 191
= 10677 112
imp 14437 89
imp 1753 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 1695 14443
imp 14444 89
imp 14436 14445
imp 14446 89
imp 14447 89
all 14448
imp 3201 89
all 14450
imp 14451 89
spec 309 5 3613
spec 14452 450 14453
= 112 17
imp 6024 89
all 14456
imp 269 2566
= 337 750
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 336 14463
imp 14464 89
imp 301 14465
imp 14466 89
imp 14458 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
spec 352 112 3613
spec 14472 450 14473
= 127 112
= 359 127
= 10712 1
imp 1689 268
= 10621 359
imp 14479 89
imp 1753 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 1695 14485
imp 14486 89
imp 14478 14487
imp 14488 89
imp 1689 1328
= 3612 750
imp 14491 89
imp 1753 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 1695 14497
imp 14498 89
imp 14490 14499
imp 14500 89
imp 9198 14479
imp 14501 14502
imp 1689 269
= 10682 757
imp 14505 89
imp 1753 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 1695 14511
imp 14512 89
imp 14504 14513
imp 14514 89
= 10677 750
imp 9281 14516
imp 14515 14517
all 14518
= 314 902
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 253 14524
imp 14525 89
imp 274 14526
imp 14527 89
imp 2561 14528
imp 14529 89
= 254 757
imp 14530 14531
imp 1838 14532
all 14533
all 14534
spec 425 127 3613
spec 14535 450 14536
spec 14519 17 14537
spec 14503 1 14538
mp 14489 14539 3613
mp 6024 14540 3613
= 2801 10700
= 280 1416
imp 14543 89
imp 278 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 274 14549
imp 14550 89
imp 270 14551
imp 14552 89
imp 14553 1767
imp 1827 14554
imp 1712 14555
imp 3513 14556
imp 1803 14557
all 14558
all 14559
all 14560
all 14561
all 14562
all 14563
all 14564
= 358 750
imp 14566 89
all 14567
imp 14568 89
imp 1455 2535
spec 14570 112 3613
all 14492
imp 14572 89
= 358 3215
imp 14574 89
all 14575
imp 14576 89
= 1589 2938
imp 14578 89
all 14579
imp 14580 89
+ 2938 1
= 14582 5
imp 14583 89
all 14584
imp 14585 89
imp 14586 10690
imp 14581 14587
= 1477 17
imp 14589 89
all 14590
imp 14591 89
= 1477 5
imp 14593 89
all 14594
imp 14595 89
imp 108 14596
imp 14592 14597
all 14598
spec 125 231 3613
spec 14599 3208 14600
spec 14588 359 14601
s 12956
+ 14603 1
= 14604 3215
imp 14605 89
all 14606
imp 14607 89
= 358 14603
imp 14609 89
all 14610
imp 14611 89
s 13045
= 1589 14613
imp 14614 89
all 14615
imp 14616 89
+ 14613 1
= 14618 5
imp 14619 89
all 14620
imp 14621 89
imp 14622 10690
imp 14617 14623
s 9916
spec 14599 14625 14600
spec 14624 3208 14626
= 231 14625
imp 10490 10690
spec 110 231 3613
spec 14629 14625 14630
= 1 14603
= 14603 1
= 14603 193
spec 56 112 3613
refl 14625
law 14636
subst 14634 9916 112 14635 14637
subst 14633 231 10491 10514 14638
subst 14633 10491 10456 10495 14639
subst 14632 14625 10456 14640 14637
subst 10490 10456 14625 14641 10515
mp 14628 14631 14642
mp 14612 14627 14643
= 3612 3215
imp 14645 89
all 14646
imp 14647 89
= 14618 2938
imp 14649 89
all 14650
imp 14651 89
imp 14586 14622
imp 14652 14653
s 8651
+ 14655 1
= 14656 17
imp 14657 89
all 14658
imp 14659 89
= 14656 5
imp 14661 89
all 14662
imp 14663 89
imp 108 14664
imp 14660 14665
all 14666
spec 125 14625 3613
spec 14667 3208 14668
spec 14654 3208 14669
= 128 127
imp 14671 89
all 14672
imp 14673 89
= 14618 1868
imp 14675 89
all 14676
imp 14677 89
imp 10731 14678
imp 2230 14679
imp 2417 14680
s 9914
+ 14682 1
= 14683 1868
imp 14684 89
all 14685
imp 14686 89
imp 108 14687
imp 301 14688
imp 2417 14689
all 14690
= 14683 148
imp 14692 89
all 14693
imp 14694 89
imp 108 14695
imp 301 14696
imp 1949 14697
all 14698
all 14699
spec 442 51 3613
spec 14700 450 14701
spec 14691 112 14702
spec 14681 112 14703
mp 2417 14704 10989
mp 610 14705 11756
spec 92 112 3613
mp 14674 14706 14707
mp 14608 14670 14708
= 3208 3208
= 3215 1
imp 14711 14586
spec 110 3208 3613
spec 14712 3208 14713
refl 3208
law 14715
mp 14710 14714 14716
mp 14648 14709 14717
mp 14608 14644 14718
mp 14577 14602 14719
= 10677 757
imp 14721 89
imp 1753 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 1695 14727
imp 14728 89
imp 14436 14729
imp 14730 89
all 14722
imp 14732 89
imp 14731 14733
= 254 902
imp 14735 89
imp 253 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 301 14741
imp 14742 89
imp 297 14743
imp 14744 89
all 14736
imp 14746 89
imp 14745 14747
all 14748
spec 448 359 3613
spec 14749 450 14750
spec 14734 112 14751
mp 14501 14752 3613
mp 14573 14720 14753
mp 14569 3613 14754
intro 14755
refl 112
law 14757
subst 2569 112 0 3613 14758
= 0 359
imp 14760 89
= 2 750
imp 14762 89
all 14763
imp 14764 89
spec 11696 359 11697
spec 97 359 3613
mp 14765 14766 14767
subst 191 0 359 3613 11702
mp 1445 3613 14769
intro 14770
mp 14761 14768 14771
subst 1455 0 112 14759 14772
mp 14569 3613 14773
intro 14774
mp 2594 14756 14775
intro 14776
dne 14777
mp 14569 14571 14778
spec 3611 17 14779
+ 51 1469
= 169 14781
imp 14782 89
all 14783
imp 14784 89
imp 14785 1410
all 14786
all 14787
+ 51 935
s 14789
* 14790 5
s 14791
= 1415 14792
imp 14793 89
all 14794
imp 14795 89
* 1 14792
+ 14797 902
= 17 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14796 14803
imp 14804 89
imp 14805 89
imp 14788 14806
imp 14807 89
imp 14808 89
imp 466 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
= 1589 14792
imp 14818 89
all 14819
imp 14820 89
+ 14797 359
= 17 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 14821 14827
imp 14828 89
imp 14829 89
imp 14788 14830
imp 14831 89
imp 14832 89
imp 466 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 1768
imp 1712 14842
imp 1688 14843
imp 14817 14844
all 14845
all 14846
all 14847
all 14848
all 14849
all 14850
all 14851
imp 1864 1410
all 14853
all 14854
s 450
+ 14856 1
= 14857 1869
imp 14858 89
all 14859
imp 14860 89
+ 1874 450
= 17 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14861 14867
imp 14868 89
imp 14869 89
imp 14855 14870
imp 14871 89
imp 14872 89
imp 466 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 1689 1446
= 14582 757
imp 14883 89
imp 1753 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 1695 14889
imp 14890 89
imp 14882 14891
imp 14892 89
imp 14516 89
imp 1753 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 1695 14899
imp 14900 89
imp 14436 14901
imp 14902 89
imp 13646 1767
imp 14841 14904
imp 1712 14905
imp 4962 14906
imp 14817 14907
all 14908
all 14909
all 14910
all 14911
all 14912
all 14913
all 14914
imp 14915 3609
imp 14903 14916
imp 14893 14917
imp 14881 14918
= 10682 902
imp 14920 89
imp 1753 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 1695 14926
imp 14927 89
imp 14504 14928
imp 14929 89
= 280 2752
imp 14931 89
imp 278 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 274 14937
imp 14938 89
imp 270 14939
imp 14940 89
imp 14941 1767
imp 14841 14942
imp 1712 14943
imp 5061 14944
imp 14817 14945
all 14946
all 14947
all 14948
all 14949
all 14950
all 14951
all 14952
imp 14953 1850
imp 14731 14954
imp 14930 14955
imp 14881 14956
all 14957
= 1589 1869
imp 14959 89
all 14960
imp 14961 89
+ 1874 359
= 17 14963
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 14962 14968
imp 14969 89
imp 14970 89
imp 14855 14971
imp 14972 89
imp 14973 89
imp 466 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
= 280 935
imp 14983 89
imp 278 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 274 14989
imp 14990 89
imp 270 14991
imp 14992 89
= 1070 902
imp 14994 89
imp 278 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 274 15000
imp 15001 89
imp 1069 15002
imp 15003 89
= 1457 2829
imp 15005 89
imp 1455 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 1451 15011
imp 15012 89
imp 1447 15013
imp 15014 89
= 280 1639
imp 15016 89
imp 278 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 274 15022
imp 15023 89
imp 270 15024
imp 15025 89
imp 15026 1767
imp 14841 15027
imp 1712 15028
imp 15015 15029
imp 14817 15030
all 15031
all 15032
all 15033
all 15034
all 15035
all 15036
all 15037
imp 15038 1850
imp 15004 15039
imp 14993 15040
imp 14982 15041
all 15042
all 15043
= 1070 935
imp 15045 89
imp 278 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 274 15051
imp 15052 89
imp 1069 15053
imp 15054 89
= 1457 2825
imp 15056 89
imp 1455 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 1451 15062
imp 15063 89
imp 1447 15064
imp 15065 89
= 280 2829
imp 15067 89
imp 278 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 274 15073
imp 15074 89
imp 270 15075
imp 15076 89
imp 15077 1767
imp 1736 15078
imp 1712 15079
imp 15066 15080
imp 1677 15081
all 15082
all 15083
all 15084
all 15085
all 15086
all 15087
all 15088
imp 15089 1850
imp 15055 15090
imp 14553 15091
imp 1616 15092
all 15093
all 15094
all 15095
= 280 1469
imp 15097 89
imp 278 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 274 15103
imp 15104 89
imp 270 15105
imp 15106 89
= 1457 2834
imp 15108 89
imp 1455 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 1451 15114
imp 15115 89
imp 1447 15116
imp 15117 89
imp 15118 1770
imp 1677 15119
all 15120
all 15121
all 15122
all 15123
all 15124
all 15125
all 15126
imp 15127 1850
imp 1638 15128
imp 15107 15129
imp 1616 15130
all 15131
all 15132
all 15133
all 15134
spec 1859 359 3613
spec 15135 127 15136
spec 15096 51 15137
spec 15044 450 15138
spec 14958 112 15139
spec 14919 17 15140
spec 1894 450 3613
mp 14881 15141 15142
mp 14501 15143 3613
mp 14489 15144 3613
imp 1827 14904
imp 1712 15146
imp 4962 15147
imp 1803 15148
all 15149
all 15150
all 15151
all 15152
all 15153
all 15154
spec 15155 219 3613
gen 15156
mp 14852 15145 15157
mp 14565 14780 15158
subst 2569 112 17 15159 14758
= 10621 10700
= 13046 359
imp 15162 89
imp 2664 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 2660 15168
imp 15169 89
imp 13044 15170
imp 15171 89
imp 1689 2545
= 2801 750
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 2800 15178
imp 15179 89
imp 1695 15180
imp 15181 89
imp 15173 15182
imp 15183 89
= 13115 750
imp 15185 89
imp 2664 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 2660 15191
imp 15192 89
imp 13114 15193
imp 15194 89
imp 2655 2726
+ 8653 1
= 15197 757
imp 15198 89
imp 2664 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 2660 15204
imp 15205 89
imp 15196 15206
imp 15207 89
= 17 750
imp 1689 15209
= 2784 757
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 2783 15215
imp 15216 89
imp 1695 15217
imp 15218 89
imp 15210 15219
imp 15220 89
imp 9198 402
imp 15195 15222
imp 12743 15223
imp 15221 15224
imp 15208 15225
imp 12743 15226
imp 2655 5990
+ 13394 1
= 15229 902
imp 15230 89
imp 2664 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 2660 15236
imp 15237 89
imp 15228 15238
imp 15239 89
= 112 757
imp 1689 15241
= 1701 902
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 1699 15247
imp 15248 89
imp 1695 15249
imp 15250 89
imp 15242 15251
imp 15252 89
= 11944 757
imp 15254 89
imp 2664 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 2660 15260
imp 15261 89
imp 11943 15262
imp 15263 89
imp 15264 1767
imp 12743 15265
imp 15253 15266
imp 15240 15267
imp 12743 15268
all 15269
imp 2655 5814
+ 13397 1
= 15272 935
imp 15273 89
imp 2664 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 2660 15279
imp 15280 89
imp 15271 15281
imp 15282 89
= 127 902
imp 1689 15284
= 7830 935
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
imp 7829 15290
imp 15291 89
imp 1695 15292
imp 15293 89
imp 15285 15294
imp 15295 89
imp 1765 3610
imp 1838 15297
imp 3020 15298
imp 15296 15299
imp 15283 15300
imp 12743 15301
all 15302
all 15303
imp 14993 1767
imp 3020 15305
imp 12664 15306
imp 12704 15307
imp 12743 15308
all 15309
all 15310
all 15311
= 13046 1469
imp 15313 89
imp 2664 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 2660 15319
imp 15320 89
imp 13044 15321
imp 15322 89
imp 3020 14554
imp 1712 15324
imp 15323 15325
imp 12743 15326
all 15327
all 15328
all 15329
all 15330
imp 15107 1767
imp 3020 15332
imp 1712 15333
imp 3600 15334
imp 2985 15335
all 15336
all 15337
all 15338
all 15339
all 15340
imp 1827 1768
imp 1712 15342
imp 1688 15343
imp 1803 15344
all 15345
all 15346
all 15347
all 15348
all 15349
all 15350
spec 15351 0 3613
spec 15341 51 15352
spec 15331 359 15353
spec 15312 5 15354
spec 15304 51 15355
spec 15270 127 15356
spec 15227 1 15357
mp 12743 15358 13254
+ 13045 0
= 15360 359
imp 15361 89
imp 2660 15362
imp 15363 89
imp 15188 15208
= 2665 757
imp 15366 89
imp 2664 15367
imp 15368 89
= 11944 902
imp 15370 89
imp 2664 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 2660 15376
imp 15377 89
imp 11943 15378
imp 15379 89
imp 15369 15380
all 15381
imp 14738 14993
all 15383
all 15384
spec 295 359 3613
spec 15385 51 15386
spec 15382 359 15387
spec 15365 0 15388
+ 8651 0
= 15390 1
+ 359 0
add0 359
law 15393
= 15390 10868
spec 56 359 3613
refl 15360
law 15397
subst 15395 13045 359 15396 15398
subst 15391 15392 359 15394 15399
mp 15361 13302 15400
intro 15401
mp 15364 15389 15402
mp 15195 15359 15403
mp 15184 15404 3613
mp 12743 15405 13254
+ 12956 0
= 15407 127
imp 15408 89
imp 2660 15409
imp 15410 89
imp 15165 15195
= 2665 750
imp 15413 89
imp 2664 15414
imp 15415 89
imp 15416 15264
all 15417
imp 14531 89
imp 253 15419
imp 15420 89
imp 15421 1838
all 15422
all 15423
spec 295 127 3613
spec 15424 51 15425
spec 15418 127 15426
spec 15412 0 15427
= 15360 1
add0 127
law 15430
= 15360 10868
spec 56 127 3613
refl 15407
law 15434
subst 15432 12956 127 15433 15435
subst 15429 10501 127 15431 15436
mp 15408 13302 15437
intro 15438
mp 15411 15428 15439
mp 15172 15406 15440
mp 6024 15441 3613
refl 5
law 15443
subst 331 5 1 15442 15444
refl 10682
law 15446
subst 15161 1 5 15445 15447
subst 14542 17 112 15160 15448
subst 14477 10682 127 14541 15449
= 1 10712
imp 9281 14491
imp 14893 15452
imp 1689 2560
= 1754 902
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 1753 15459
imp 15460 89
imp 1695 15461
imp 15462 89
imp 15454 15463
imp 15464 89
imp 15465 14721
imp 14930 15466
all 15467
imp 268 2601
= 314 935
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 253 15474
imp 15475 89
imp 274 15476
imp 15477 89
imp 15469 15478
imp 15479 89
imp 15480 14735
imp 14993 15481
all 15482
all 15483
spec 425 359 3613
spec 15484 450 15485
spec 15468 112 15486
spec 15453 5 15487
mp 14501 15488 3613
mp 15184 15489 3613
refl 10700
law 15491
subst 15451 10700 359 15490 15492
subst 9904 10700 127 15450 15493
mp 14476 3613 15494
intro 15495
gen 15496
mp 14457 14474 15497
intro 15498
dne 15499
mp 14475 3613 15500
intro 15501
gen 15502
mp 14457 14474 15503
intro 15504
dne 15505
mp 14455 3613 15506
intro 15507
gen 15508
mp 14449 14454 15509
intro 15510
dne 15511
mp 37 3613 15512
intro 15513
gen 15514
mp 14449 14454 15515
intro 15516
dne 15517
mp 104 3613 15518
intro 15519
spec 2532 1 3613
= 1457 902
imp 15522 89
imp 1455 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 1451 15528
imp 15529 89
imp 1447 15530
imp 15531 89
imp 1827 15305
imp 1712 15533
imp 15532 15534
imp 1803 15535
all 15536
all 15537
all 15538
all 15539
all 15540
all 15541
all 15542
subst 15543 5 0 3613 3613
mp 2530 15521 15544
subst 402 0 1 15545 3613
mp 104 3613 15546
intro 15547
mp 2408 15520 15548
intro 15549
dne 15550
intro 15551
gen 15552
intro 15553
imp 278 2535
spec 15555 1 3613
imp 121 186
imp 952 15557
spec 14423 5 14424
spec 15558 17 15559
mp 336 15560 3613
spec 7582 17 7583
mp 799 15562 3613
mp 625 15561 15563
mp 253 15556 15564
intro 15565
gen 15566
mp 14387 15554 15567
intro 15568
gen 15569
intro 15570
gen 15571
mp 14406 14435 15572
mp 14388 14403 15573
mp 2536 14385 15574
intro 15575
spec 2481 1 3613
= 169 935
imp 15578 89
all 15579
imp 15580 89
imp 15581 1410
all 15582
all 15583
* 3148 5
s 15585
= 380 15586
imp 15587 89
all 15588
imp 15589 89
* 1 15586
+ 15591 112
= 17 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15590 15597
imp 15598 89
imp 15599 89
imp 15584 15600
imp 15601 89
imp 15602 89
imp 466 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
spec 5672 112 5673
imp 2507 89
all 15615
imp 15616 89
spec 309 0 3613
spec 15617 1 15618
imp 1765 89
all 15620
spec 352 1 3613
spec 351 450 15622
= 1754 0
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 1753 15628
imp 15629 89
imp 1695 15630
imp 15631 89
imp 14436 15632
imp 15633 89
imp 15634 191
spec 2495 450 3613
spec 15635 1 15636
= 280 0
imp 15638 89
imp 278 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 274 15644
imp 15645 89
imp 270 15646
imp 15647 89
= 396 0
imp 15649 89
imp 394 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 610 15655
imp 15656 89
imp 5721 15657
imp 15658 89
imp 15659 191
spec 2509 17 3613
spec 15660 5 15661
mp 15648 15662 3613
subst 11942 5 0 15663 3613
mp 15634 15637 15664
= 1477 1419
imp 15666 89
all 15667
imp 15668 89
+ 1424 750
= 17 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
imp 15677 89
imp 1413 15678
imp 15679 89
imp 15680 89
imp 466 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
= 1507 0
imp 15690 89
imp 394 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 610 15696
imp 15697 89
imp 1506 15698
imp 15699 89
= 5 17
imp 1689 15701
= 2801 112
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 2800 15707
imp 15708 89
imp 1695 15709
imp 15710 89
imp 15702 15711
imp 15712 89
= 2737 935
imp 15714 89
imp 2735 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 2731 15720
imp 15721 89
imp 2727 15722
imp 15723 89
imp 9198 104
imp 15724 15725
imp 2725 15726
imp 15713 15727
imp 15700 15728
imp 15689 15729
+ 3148 1
= 15731 3293
imp 15732 89
all 15733
imp 15734 89
+ 3298 757
= 17 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15735 15741
imp 15742 89
imp 15743 89
imp 3291 15744
imp 15745 89
imp 15746 89
imp 466 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 1446 1328
= 7 750
imp 15757 89
all 15758
imp 15759 89
+ 1358 1
= 15761 0
imp 15762 89
imp 15760 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 2230 15768
imp 15769 89
imp 15756 15770
imp 15771 89
= 17 112
imp 1689 15773
= 2784 127
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 2783 15779
imp 15780 89
imp 1695 15781
imp 15782 89
imp 15774 15783
imp 15784 89
= 5962 3293
imp 15786 89
all 15787
imp 15788 89
+ 3298 1416
= 17 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15789 15795
imp 15796 89
imp 15797 89
imp 3291 15798
imp 15799 89
imp 15800 89
imp 466 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
= 9831 1416
imp 15810 89
imp 5999 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 5995 15816
imp 15817 89
imp 9830 15818
imp 15819 89
imp 1765 402
imp 15820 15821
imp 15809 15822
imp 15785 15823
imp 15772 15824
imp 15755 15825
all 15826
= 1415 9987
imp 15828 89
all 15829
imp 15830 89
+ 9992 902
= 17 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15831 15837
imp 15838 89
imp 15839 89
imp 9985 15840
imp 15841 89
imp 15842 89
imp 466 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
= 1589 9987
imp 15852 89
all 15853
imp 15854 89
+ 9992 359
= 17 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15855 15861
imp 15862 89
imp 15863 89
imp 9985 15864
imp 15865 89
imp 15866 89
imp 466 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 15332
imp 1712 15876
imp 2521 15877
imp 15851 15878
all 15879
all 15880
= 2701 10059
imp 15882 89
all 15883
imp 15884 89
+ 10064 935
= 17 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15885 15891
imp 15892 89
imp 15893 89
imp 10057 15894
imp 15895 89
imp 15896 89
imp 466 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
= 2737 0
imp 15906 89
imp 2735 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
imp 2731 15912
imp 15913 89
imp 2727 15914
imp 15915 89
= 112 359
imp 1689 15917
= 1701 750
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 1699 15923
imp 15924 89
imp 1695 15925
imp 15926 89
imp 15918 15927
imp 15928 89
= 1589 10059
imp 15930 89
all 15931
imp 15932 89
+ 10064 359
= 17 15934
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 15933 15939
imp 15940 89
imp 15941 89
imp 10057 15942
imp 15943 89
imp 15944 89
imp 466 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 1768
imp 15929 15954
imp 15916 15955
imp 15905 15956
all 15957
all 15958
all 15959
= 169 2829
imp 15961 89
all 15962
imp 15963 89
imp 15964 1410
all 15965
all 15966
* 6040 5
s 15968
= 5962 15969
imp 15970 89
all 15971
imp 15972 89
* 1 15969
+ 15974 1416
= 17 15975
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 15973 15980
imp 15981 89
imp 15982 89
imp 15967 15983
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
= 6001 0
imp 15995 89
imp 5999 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 5995 16001
imp 16002 89
imp 5991 16003
imp 16004 89
= 1589 15969
imp 16006 89
all 16007
imp 16008 89
+ 15974 359
= 17 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16009 16015
imp 16016 89
imp 16017 89
imp 15967 16018
imp 16019 89
imp 16020 89
imp 466 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 14904
imp 1712 16030
imp 16005 16031
imp 15994 16032
all 16033
all 16034
all 16035
all 16036
= 169 2825
imp 16038 89
all 16039
imp 16040 89
imp 16041 1410
all 16042
all 16043
* 6185 5
s 16045
= 1415 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 902
= 17 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
imp 16059 89
imp 16044 16060
imp 16061 89
imp 16062 89
imp 466 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
= 1589 16046
imp 16072 89
all 16073
imp 16074 89
+ 16051 359
= 17 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 16075 16081
imp 16082 89
imp 16083 89
imp 16044 16084
imp 16085 89
imp 16086 89
imp 466 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 16095 14942
imp 1712 16096
imp 2521 16097
imp 16071 16098
all 16099
all 16100
all 16101
all 16102
all 16103
imp 1827 15027
imp 1712 16105
imp 2521 16106
imp 1803 16107
all 16108
all 16109
all 16110
all 16111
all 16112
all 16113
spec 16114 750 3613
spec 16104 17 16115
spec 16037 5 16116
spec 15960 1 16117
spec 15881 359 16118
spec 15827 127 16119
spec 15730 112 16120
mp 1827 16121 3613
mp 15648 16122 3613
mp 1765 16123 3613
mp 1803 16124 3613
mp 15532 16125 3613
mp 1712 16126 3613
subst 1748 1 112 16127 11645
subst 3610 1 0 15665 16128
mp 1328 3613 16129
intro 16130
gen 16131
mp 15621 15623 16132
intro 16133
dne 16134
mp 268 3613 16135
intro 16136
gen 16137
mp 15616 15619 16138
intro 16139
dne 16140
mp 269 3613 16141
intro 16142
gen 16143
mp 15613 15614 16144
intro 16145
dne 16146
intro 16147
intro 16148
intro 16149
gen 16150
gen 16151
gen 16152
gen 16153
mp 2480 15577 16154
subst 1748 1 0 16155 11645
intro 16156
gen 16157
mp 2533 15576 16158
intro 16159
imp 269 1900
* 17 0
+ 16162 1
= 16163 0
imp 16164 89
imp 253 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 301 16170
imp 16171 89
imp 16161 16172
imp 16173 89
= 1070 0
imp 16175 89
imp 278 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 274 16181
imp 16182 89
imp 1069 16183
imp 16184 89
imp 16185 104
imp 15648 16186
= 147 0
imp 16188 89
imp 394 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 610 16194
imp 16195 89
imp 1329 16196
imp 16197 89
imp 15659 104
imp 16198 16199
all 16200
all 16187
all 16202
spec 1086 0 3613
spec 16203 5 16204
spec 16201 1 16205
spec 16187 0 16206
mp 2507 16207 3613
intro 11702
mp 16161 3613 16209
* 5 0
+ 16211 0
= 16212 0
imp 16213 89
imp 301 16214
imp 16215 89
spec 16168 0 3613
mp 301 3613 3613
+ 16162 0
= 16219 1
+ 0 0
add0 0
law 16222
= 16219 10868
mul0 5
law 16225
refl 16212
law 16227
subst 16224 16211 0 16226 16228
subst 16220 16221 0 16223 16229
mp 16213 16218 16230
intro 16231
mp 16216 16217 16232
intro 16233
intro 16234
mp 16171 16210 16235
intro 16236
mp 16174 16208 16237
intro 16238
gen 16239
gen 16240
mp 2510 16160 16241
intro 16242
+ 70 0
= 16244 0
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 301 16249
imp 16250 89
imp 301 16251
imp 16252 89
imp 16161 16253
imp 16254 89
= 1051 0
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 952 16260
imp 16261 89
imp 274 16262
imp 16263 89
imp 270 16264
imp 16265 89
= 314 0
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 253 16271
imp 16272 89
imp 274 16273
imp 16274 89
imp 1069 16275
imp 16276 89
imp 16277 104
imp 16266 16278
= 169 127
imp 16280 89
all 16281
imp 16282 89
+ 9965 17
= 16284 0
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
imp 16283 16289
imp 16290 89
imp 610 16291
imp 16292 89
imp 1329 16293
imp 16294 89
+ 9965 5
= 16296 0
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 278 16301
imp 16302 89
imp 610 16303
imp 16304 89
imp 5721 16305
imp 16306 89
imp 16307 104
imp 16295 16308
all 16309
all 16279
all 16311
spec 1067 0 3613
spec 16312 5 16313
spec 16310 1 16314
spec 16279 0 16315
mp 2493 16316 3613
spec 16246 0 3613
mp 16213 16318 16230
intro 16319
mp 16248 16218 16320
intro 16321
intro 16322
mp 16252 16210 16323
intro 16324
mp 16255 16317 16325
intro 16326
gen 16327
gen 16328
mp 2496 16243 16329
intro 16330
imp 2452 89
all 16332
imp 16333 89
spec 2168 450 3613
spec 16334 1 16335
spec 5672 1 5673
= 254 359
imp 16338 89
imp 253 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 301 16344
imp 16345 89
imp 297 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
spec 309 17 3613
spec 16351 1 16352
= 0 51
imp 223 11694
spec 189 0 3613
spec 16355 51 16356
mp 2660 16357 13301
= 1477 15586
imp 16359 89
all 16360
imp 16361 89
+ 15591 750
= 17 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16362 16368
imp 16369 89
imp 16370 89
imp 15584 16371
imp 16372 89
imp 16373 89
imp 466 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
= 1507 750
imp 16383 89
imp 394 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
imp 610 16389
imp 16390 89
imp 1506 16391
imp 16392 89
imp 9727 1131
imp 16393 16394
imp 16382 16395
= 169 1416
imp 16397 89
all 16398
imp 16399 89
imp 16400 1410
all 16401
all 16402
* 1414 5
s 16404
= 15731 16405
imp 16406 89
all 16407
imp 16408 89
* 1 16405
+ 16410 757
= 17 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16409 16416
imp 16417 89
imp 16418 89
imp 16403 16419
imp 16420 89
imp 16421 89
imp 466 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 1446 269
* 359 17
+ 16432 1
= 16433 757
imp 16434 89
imp 15760 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 2230 16440
imp 16441 89
imp 16431 16442
imp 16443 89
imp 16444 2464
imp 16430 16445
all 16446
imp 1838 2464
imp 1827 16448
all 16449
all 16450
imp 2412 1328
= 8 750
imp 16453 89
all 16454
imp 16455 89
= 1477 1395
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 16456 16461
imp 16462 89
imp 16463 89
imp 15611 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 2230 16469
imp 2417 16470
imp 16471 89
imp 15756 16472
imp 16473 89
imp 16474 89
imp 16452 16475
imp 16476 89
imp 1445 191
= 8 757
imp 16479 89
all 16480
imp 16481 89
= 15731 1395
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16482 16487
imp 16488 89
imp 16489 89
imp 2431 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 1451 16495
imp 2417 16496
imp 16497 89
imp 16478 16498
imp 16499 89
imp 16500 89
imp 2413 16501
imp 16502 89
imp 14993 2464
imp 1616 16504
all 16505
all 16506
all 16507
imp 16503 16508
imp 2833 16509
spec 2472 127 3613
spec 16510 112 16511
mp 2593 16512 3613
mp 16477 16513 3613
spec 16451 17 16514
spec 16447 5 16515
spec 16396 1 16516
mp 1616 16517 3613
mp 2463 16518 3613
mp 1765 16519 3613
imp 9727 191
imp 16393 16521
imp 16382 16522
imp 16444 2474
imp 16430 16524
all 16525
imp 1838 2474
imp 1827 16527
all 16528
all 16529
imp 14993 2474
imp 1616 16531
all 16532
all 16533
all 16534
spec 16535 112 3613
spec 16530 17 16536
spec 16526 5 16537
spec 16523 1 16538
mp 1616 16539 3613
mp 2463 16540 3613
mp 1765 16541 3613
subst 1748 1 0 16542 11645
subst 2531 1 51 16520 16543
mp 16354 16358 16544
mp 89 3613 16545
intro 16546
gen 16547
mp 15621 15623 16548
intro 16549
dne 16550
mp 89 3613 16551
intro 16552
gen 16553
mp 14451 16353 16554
intro 16555
dne 16556
mp 89 3613 16557
intro 16558
gen 16559
mp 5671 16337 16560
intro 16561
dne 16562
mp 89 3613 16563
intro 16564
gen 16565
mp 16333 16336 16566
intro 16567
dne 16568
intro 16569
dne 16570
intro 16571
gen 16572
mp 2482 16331 16573
intro 16574
spec 2182 1 3613
imp 552 402
imp 121 16577
spec 214 5 3613
spec 16578 51 16579
imp 1906 89
imp 2085 89
imp 16582 2128
spec 1999 51 3613
spec 16583 5 16584
= 1589 359
imp 16586 89
all 16587
imp 16588 89
spec 181 127 3613
+ 9906 1
= 16591 359
imp 16592 89
all 16593
imp 16594 89
= 1589 9906
imp 16596 89
all 16597
imp 16598 89
* 127 450
= 1477 16600
imp 16601 89
all 16602
imp 16603 89
+ 16600 1
= 16605 5
imp 16606 89
all 16607
imp 16608 89
imp 16609 14596
imp 16604 16610
= 15731 17
imp 16612 89
all 16613
imp 16614 89
= 15731 5
imp 16616 89
all 16617
imp 16618 89
imp 108 16619
imp 16615 16620
all 16621
spec 125 357 3613
spec 16622 9905 16623
spec 16611 127 16624
subst 10048 9905 9908 9977 9975
subst 9910 9908 9905 16626 9938
imp 11341 1410
all 16628
all 16629
* 359 450
s 16631
+ 16632 1
= 16633 11347
imp 16634 89
all 16635
imp 16636 89
+ 11352 16631
= 17 16638
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 16637 16643
imp 16644 89
imp 16645 89
imp 16630 16646
imp 16647 89
imp 16648 89
imp 466 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
= 358 357
imp 16658 89
all 16659
imp 16660 89
imp 2412 1446
= 380 16405
imp 16663 89
all 16664
imp 16665 89
+ 16410 112
= 17 16667
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
imp 16666 16672
imp 16673 89
imp 16674 89
imp 16403 16675
imp 16676 89
imp 16677 89
imp 466 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 16490
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 1451 16691
imp 2417 16692
imp 16693 89
imp 1447 16694
imp 16695 89
imp 16696 89
imp 16662 16697
imp 16698 89
= 1589 360
imp 16700 89
all 16701
imp 16702 89
imp 11402 1410
all 16704
all 16705
imp 16706 11446
imp 16707 89
imp 16708 89
imp 466 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 16717 14596
imp 16703 16718
imp 16699 16719
imp 2417 16720
imp 2412 1445
= 380 1480
imp 16723 89
all 16724
imp 16725 89
+ 1485 112
= 17 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16726 16732
imp 16733 89
imp 16734 89
imp 1476 16735
imp 16736 89
imp 16737 89
imp 466 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
= 8 902
imp 16747 89
all 16748
imp 16749 89
= 1415 1395
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16750 16755
imp 16756 89
imp 16757 89
imp 16746 16758
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
imp 2731 16763
imp 2417 16764
imp 16765 89
imp 2727 16766
imp 16767 89
imp 16768 89
imp 16722 16769
imp 16770 89
imp 2431 16619
imp 14592 16772
imp 16771 16773
imp 2417 16774
all 16775
imp 2412 268
imp 5990 268
imp 1588 2281
imp 16779 89
imp 16780 89
imp 466 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
= 8 935
imp 16790 89
all 16791
imp 16792 89
= 2701 1395
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16793 16798
imp 16799 89
imp 16800 89
imp 16789 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 5995 16806
imp 2417 16807
imp 16808 89
imp 16778 16809
imp 16810 89
imp 16811 89
imp 16777 16812
imp 16813 89
= 1415 5
imp 16815 89
all 16816
imp 16817 89
imp 2431 16818
imp 2321 16819
imp 16814 16820
imp 2417 16821
all 16822
all 16823
= 1589 1395
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 2296 16829
imp 16830 89
imp 16831 89
imp 16789 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
imp 610 16837
imp 2417 16838
imp 16839 89
imp 1506 16840
imp 16841 89
imp 16842 89
imp 16777 16843
imp 16844 89
imp 2431 2325
imp 2321 16846
imp 16845 16847
imp 2417 16848
all 16849
all 16850
all 16851
spec 2349 450 3613
spec 16852 127 16853
spec 16824 112 16854
spec 16776 231 16855
spec 16721 9905 16856
mp 2417 16857 10989
mp 16477 16858 3613
spec 92 231 3613
mp 16661 16859 16860
s 9906
+ 16862 1
= 16863 11408
imp 16864 89
all 16865
imp 16866 89
+ 11413 9906
= 17 16868
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 16867 16873
imp 16874 89
imp 16875 89
imp 16706 16876
imp 16877 89
imp 16878 89
imp 466 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 15611 16887
imp 1005 1410
all 16889
all 16890
= 16863 1014
imp 16892 89
all 16893
imp 16894 89
+ 1019 9906
= 17 16896
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 16895 16901
imp 16902 89
imp 16903 89
imp 16891 16904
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
spec 1042 450 3613
spec 16917 112 16918
spec 16888 17 16919
mp 1616 16920 3613
mp 16657 16861 16921
subst 14596 9905 2683 9978 16922
subst 14596 2683 9905 16627 16923
mp 16599 16625 16924
imp 1906 16595
imp 16595 1906
imp 16927 89
imp 16926 16928
= 396 750
imp 16930 89
all 16931
imp 16932 89
imp 552 16933
imp 16933 552
imp 16935 89
imp 16934 16936
imp 16937 89
imp 16393 16938
imp 610 16939
* 359 5
+ 16941 1
= 16942 757
imp 16943 89
all 16944
imp 16945 89
imp 204 16946
imp 16946 204
imp 16948 89
imp 16947 16949
imp 16950 89
imp 16444 16951
imp 2230 16952
all 16953
all 14995
imp 16955 89
imp 204 16956
imp 16956 204
imp 16958 89
imp 16957 16959
imp 16960 89
imp 1838 16961
imp 274 16962
all 16963
all 16964
spec 2384 127 3613
spec 16965 17 16966
spec 16954 5 16967
spec 16940 450 16968
imp 15611 223
spec 9005 112 9007
spec 16970 17 16971
mp 1616 16972 3613
mp 274 16969 16973
mp 2463 16974 3613
mp 16926 3613 3613
intro 16976
intro 16977
mp 16929 16975 16978
intro 16979
dne 16980
mp 1906 16981 3613
mp 16595 16925 16982
mp 16589 16590 16983
intro 16984
mp 16581 16585 16985
mp 1899 16580 16986
+ 9945 1
= 16988 359
imp 16989 89
all 16990
imp 16991 89
imp 301 16992
imp 16992 301
imp 16994 89
imp 16993 16995
spec 16940 51 16968
mp 274 16997 16973
mp 2463 16998 3613
mp 16994 3613 3613
intro 17000
intro 17001
mp 16996 16999 17002
intro 17003
dne 17004
= 113 359
imp 17006 89
all 17007
imp 17008 89
= 16988 112
imp 17010 89
all 17011
imp 17012 89
* 127 51
+ 17014 1
= 17015 127
imp 17016 89
all 17017
imp 17018 89
= 17015 5
imp 17020 89
all 17021
imp 17022 89
imp 848 17023
imp 17019 17024
* 359 51
+ 17026 1
= 17027 17
imp 17028 89
all 17029
imp 17030 89
= 17027 5
imp 17032 89
all 17033
imp 17034 89
imp 108 17035
imp 17031 17036
all 17037
spec 125 9943 3613
spec 17038 17 17039
spec 17025 127 17040
= 9943 17
= 9945 1
imp 17043 17023
spec 110 9943 3613
spec 17044 17 17045
mp 17042 17046 9951
mp 17013 17041 17047
= 2244 359
imp 17049 89
all 17050
imp 17051 89
= 128 750
imp 17053 89
all 17054
imp 17055 89
= 4844 5
imp 17057 89
all 17058
imp 17059 89
imp 17060 848
imp 17056 17061
= 2244 17
imp 17063 89
all 17064
imp 17065 89
imp 108 10731
imp 17066 17067
all 17068
spec 125 17 3613
spec 17069 127 17070
spec 17062 127 17071
imp 15611 16456
imp 17052 17073
imp 16699 17074
imp 1451 17075
= 25 750
imp 17077 89
all 17078
imp 17079 89
imp 2431 16482
imp 17080 17081
imp 16771 17082
imp 2731 17083
all 17084
imp 2431 16750
imp 625 17086
imp 16814 17087
imp 5995 17088
all 17089
all 17090
imp 2431 614
imp 625 17092
imp 16845 17093
imp 610 17094
all 17095
all 17096
all 17097
spec 2406 450 3613
spec 17098 127 17099
spec 17091 112 17100
spec 17085 112 17101
spec 17076 17 17102
= 0 127
imp 17104 89
= 2 359
imp 17106 89
all 17107
imp 17108 89
spec 11696 127 11697
spec 97 127 3613
mp 17109 17110 17111
subst 191 0 127 3613 11702
mp 1446 3613 17113
intro 17114
mp 17105 17112 17115
mp 2230 17103 17116
mp 16477 17117 3613
mp 14674 17118 14707
mp 1616 17119 3613
mp 17009 17072 17120
= 127 127
imp 9827 17060
spec 110 127 3613
spec 17123 127 17124
refl 127
law 17126
mp 17122 17125 17127
mp 17052 17121 17128
mp 17009 17048 17129
mp 16992 17005 17130
mp 301 16987 17131
subst 11942 5 51 17132 3613
mp 2181 16576 17133
intro 17134
intro 17135
intro 17136
gen 17137
gen 17138
gen 17139
intro 17140
intro 17141
gen 17142
gen 17143
mp 2473 16575 17144
intro 17145
imp 2248 89
= 451 750
imp 17148 89
all 17149
imp 17150 89
imp 4848 1328
imp 15581 11476
all 17153
all 17154
imp 17155 15600
imp 17156 89
imp 17157 89
imp 466 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
= 1477 970
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 16456 17171
imp 17172 89
imp 17173 89
imp 17166 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 2230 17179
imp 17151 17180
imp 17181 89
imp 15756 17182
imp 17183 89
imp 17184 89
imp 17152 17185
imp 17186 89
= 113 127
imp 17188 89
all 17189
imp 17190 89
imp 1162 2265
all 17192
all 17193
imp 17194 1197
imp 17195 89
imp 17196 89
imp 466 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 2296
imp 17191 17206
imp 17187 17207
imp 2230 17208
imp 17151 17209
= 451 757
imp 17211 89
all 17212
imp 17213 89
imp 4916 1446
* 5 1390
s 17216
+ 17217 1
= 17218 491
imp 17219 89
all 17220
imp 17221 89
+ 496 17216
= 127 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 17222 17228
imp 17229 89
imp 485 17230
imp 16400 17231
all 17232
all 17233
imp 17234 16675
imp 17235 89
imp 17236 89
imp 466 17237
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
all 17243
imp 17244 89
= 15731 1163
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 16482 17250
imp 17251 89
imp 17252 89
imp 17245 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 1451 17258
imp 17214 17259
imp 17260 89
imp 1447 17261
imp 17262 89
imp 17263 89
imp 17215 17264
imp 17265 89
= 25 359
imp 17267 89
all 17268
imp 17269 89
imp 895 11476
all 17271
all 17272
imp 17273 989
imp 17274 89
imp 17275 89
imp 466 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17284 16456
imp 17270 17285
imp 17266 17286
imp 1451 17287
imp 17214 17288
all 17289
= 451 902
imp 17291 89
all 17292
imp 17293 89
imp 10136 268
imp 2726 268
* 5 1648
s 17297
+ 17298 1
= 17299 491
imp 17300 89
all 17301
imp 17302 89
+ 496 17297
= 127 17304
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 17303 17309
imp 17310 89
imp 485 17311
imp 1585 17312
all 17313
all 17314
imp 17315 2281
imp 17316 89
imp 17317 89
imp 466 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
= 1415 1251
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 16750 17331
imp 17332 89
imp 17333 89
imp 17326 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 2731 17339
imp 17294 17340
imp 17341 89
imp 17296 17342
imp 17343 89
imp 17344 89
imp 17295 17345
imp 17346 89
imp 895 17231
all 17348
all 17349
imp 17350 989
imp 17351 89
imp 17352 89
imp 466 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 16482
imp 625 17362
imp 17347 17363
imp 2731 17364
imp 17294 17365
all 17366
all 17367
= 451 935
imp 17369 89
all 17370
imp 17371 89
imp 10141 268
* 5 2752
s 17374
+ 17375 1
= 17376 491
imp 17377 89
all 17378
imp 17379 89
+ 496 17374
= 127 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 485 17388
imp 1585 17389
all 17390
all 17391
imp 17392 2281
imp 17393 89
imp 17394 89
imp 466 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
= 1589 2250
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 2296 17408
imp 17409 89
imp 17410 89
imp 17403 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 610 17416
imp 17372 17417
imp 17418 89
imp 1506 17419
imp 17420 89
imp 17421 89
imp 17373 17422
imp 17423 89
imp 895 17312
all 17425
all 17426
imp 17427 989
imp 17428 89
imp 17429 89
imp 466 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 614
imp 625 17439
imp 17424 17440
imp 610 17441
imp 17372 17442
all 17443
all 17444
all 17445
spec 2394 127 3613
spec 17446 112 17447
spec 17368 17 17448
spec 17290 5 17449
spec 17210 1 17450
imp 17060 89
imp 17452 15760
spec 355 127 3613
spec 17453 51 17454
mp 17147 17455 3613
mp 2243 17451 17456
mp 610 17457 3613
mp 2317 17458 3613
mp 625 17459 3613
mp 1280 17460 3613
mp 614 3613 17461
intro 17462
imp 470 1266
all 17464
all 17465
imp 17466 1119
imp 17467 89
imp 17468 89
imp 466 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 470 2265
all 17478
all 17479
imp 17480 1119
imp 17481 89
imp 17482 89
imp 466 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 1131
spec 1133 127 3613
spec 17492 1 17493
imp 749 2265
all 17495
all 17496
* 231 5
s 17498
= 358 17499
imp 17500 89
all 17501
imp 17502 89
* 1 17499
+ 17504 127
= 17 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17503 17510
imp 17511 89
imp 17512 89
imp 17497 17513
imp 17514 89
imp 17515 89
imp 466 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
= 25 0
imp 17525 89
all 17526
imp 17527 89
spec 2396 5 3613
imp 4848 191
imp 1446 191
imp 17284 17174
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 2230 17536
imp 17151 17537
imp 17538 89
imp 17531 17539
imp 17540 89
imp 17541 89
imp 17530 17542
imp 17543 89
imp 17544 191
imp 4848 17545
imp 4916 191
= 380 1163
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 552 17552
imp 17553 89
imp 17554 89
imp 17361 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 301 17560
imp 17214 17561
imp 17562 89
imp 297 17563
imp 17564 89
imp 17565 89
imp 17547 17566
imp 17567 89
imp 17568 191
imp 4916 17569
all 17570
spec 2401 127 3613
spec 17571 112 17572
spec 17546 17 17573
mp 2248 17574 3613
mp 2317 17575 3613
subst 121 17 0 17576 3613
mp 17528 17529 17577
subst 17524 5 0 17578 3613
mp 17477 17494 17579
subst 1748 1 51 17580 11645
subst 2296 51 1 17581 3613
mp 614 3613 17582
intro 17583
mp 17147 17463 17584
intro 17585
dne 17586
intro 17587
intro 17588
intro 17589
intro 17590
gen 17591
gen 17592
gen 17593
gen 17594
gen 17595
mp 2407 17146 17596
intro 17597
mp 1954 3613 3613
intro 17599
intro 17600
mp 1989 3613 17601
intro 17602
dne 17603
mp 1953 17604 3613
intro 17605
intro 17606
gen 17607
gen 17608
gen 17609
mp 2402 17598 17610
intro 17611
spec 214 1 3613
spec 213 0 17613
mp 2138 17614 3613
mp 97 17615 14428
intro 17616
gen 17617
mp 2397 17612 17618
intro 17619
imp 17544 17536
imp 2230 17621
imp 17151 17622
imp 17568 17560
imp 301 17624
imp 17214 17625
all 17626
spec 1995 127 3613
spec 17627 112 17628
spec 17623 17 17629
mp 2243 17630 3613
mp 610 17631 3613
mp 2317 17632 3613
= 128 17
imp 17634 89
all 17635
imp 17636 89
imp 108 848
imp 17637 17638
all 17639
spec 125 5 3613
spec 17640 1 17641
spec 123 127 17642
imp 17194 1233
imp 17644 89
imp 17645 89
imp 466 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
= 128 359
imp 17655 89
all 17656
imp 17657 89
imp 1585 11476
all 17659
all 17660
imp 17661 1605
imp 17662 89
imp 17663 89
imp 466 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17166 121
imp 17672 17673
imp 17658 17674
imp 2731 17675
= 2244 750
imp 17677 89
all 17678
imp 17679 89
imp 15581 17231
all 17681
all 17682
= 358 15586
imp 17684 89
all 17685
imp 17686 89
+ 15591 127
= 17 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 17687 17693
imp 17694 89
imp 17695 89
imp 17683 17696
imp 17697 89
imp 17698 89
imp 466 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17245 108
imp 17707 17708
imp 17680 17709
imp 5995 17710
all 17711
= 4844 112
imp 17713 89
all 17714
imp 17715 89
imp 16400 17312
all 17717
all 17718
= 358 16405
imp 17720 89
all 17721
imp 17722 89
+ 16410 127
= 17 17724
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 17723 17729
imp 17730 89
imp 17731 89
imp 17719 17732
imp 17733 89
imp 17734 89
imp 466 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 1162 17312
all 17744
all 17745
imp 17746 1197
imp 17747 89
imp 17748 89
imp 466 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 17757 108
imp 17743 17758
imp 17716 17759
imp 6151 17760
all 17761
all 17762
imp 17392 2207
imp 17764 89
imp 17765 89
imp 466 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 1162 17389
all 17775
all 17776
imp 17777 1197
imp 17778 89
imp 17779 89
imp 466 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17788 108
imp 17774 17789
imp 132 17790
imp 5819 17791
all 17792
all 17793
all 17794
spec 2238 359 3613
spec 17795 17 17796
spec 17763 112 17797
spec 17712 5 17798
spec 17676 1 17799
imp 2085 223
imp 1695 17801
imp 108 223
imp 301 17803
all 17804
spec 125 51 3613
spec 17805 450 17806
spec 17802 359 17807
spec 102 51 3613
mp 1695 17808 17809
mp 17151 17810 3613
mp 1451 17800 17811
mp 17191 17812 3613
mp 17654 17813 3613
mp 2292 17814 3613
mp 108 17643 17815
mp 2296 17816 3613
intro 17817
mp 2300 3613 3613
intro 17819
intro 17820
mp 2302 3613 17821
intro 17822
dne 17823
mp 2300 17818 17824
intro 17825
mp 2296 3613 3613
intro 17827
intro 17828
mp 2302 3613 17829
intro 17830
dne 17831
mp 2296 17826 17832
intro 17833
mp 2303 3613 3613
intro 17835
intro 17836
mp 2305 3613 17837
intro 17838
dne 17839
mp 2303 17834 17840
intro 17841
mp 2292 3613 3613
intro 17843
intro 17844
mp 2305 3613 17845
intro 17846
dne 17847
mp 2292 17842 17848
intro 17849
mp 2306 17850 3613
mp 17270 3613 17851
intro 17852
gen 17853
mp 2308 17633 17854
intro 17855
dne 17856
intro 17857
intro 17858
intro 17859
intro 17860
intro 17861
gen 17862
gen 17863
gen 17864
gen 17865
gen 17866
mp 2395 17620 17867
intro 17868
all 282
imp 17870 89
= 1070 279
imp 17872 89
all 17873
imp 17874 89
= 147 385
imp 17876 89
all 17877
imp 17878 89
= 1507 5
imp 17880 89
all 17881
imp 17882 89
= 147 5
imp 17884 89
all 17885
imp 17886 89
imp 17883 17887
imp 17879 17888
+ 1289 1
= 17890 17
imp 17891 89
all 17892
imp 17893 89
= 17890 5
imp 17895 89
all 17896
imp 17897 89
imp 108 17898
imp 17894 17899
all 17900
spec 125 70 3613
spec 17901 69 17902
spec 17889 112 17903
= 113 112
imp 17905 89
all 17906
imp 17907 89
= 147 395
imp 17909 89
all 17910
imp 17911 89
imp 108 17912
imp 14674 17913
= 16433 16941
imp 17915 89
all 17916
imp 17917 89
imp 108 17918
imp 17052 17919
all 17920
= 9790 148
imp 17922 89
all 17923
imp 17924 89
imp 108 17925
imp 17716 17926
all 17927
all 17928
spec 157 17 3613
spec 17929 17 17930
spec 17921 1 17931
spec 17914 5 17932
spec 92 17 3613
mp 17908 17933 17934
mp 204 17935 3613
mp 17875 17904 17936
imp 400 89
all 17938
imp 17939 89
imp 610 17940
imp 17941 89
imp 5721 17942
imp 17943 89
all 398
imp 17945 89
imp 17944 17946
= 254 750
imp 17948 89
imp 253 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
imp 301 17954
imp 17955 89
imp 297 17956
imp 17957 89
all 17949
imp 17959 89
imp 17958 17960
all 17961
spec 448 112 3613
spec 17962 17 17963
spec 17947 5 17964
mp 291 17965 3613
mp 17871 17937 17966
intro 17967
mp 2375 3613 17968
= 358 127
imp 17970 89
all 17971
imp 17972 89
spec 181 112 3613
= 358 148
imp 17975 89
all 17976
imp 17977 89
= 1589 146
imp 17979 89
all 17980
imp 17981 89
imp 17887 10690
imp 17982 17983
spec 14599 70 14600
spec 17984 112 17985
* 112 168
+ 17987 1
= 17988 148
imp 17989 89
all 17990
imp 17991 89
= 358 17987
imp 17993 89
all 17994
imp 17995 89
* 127 231
= 1589 17997
imp 17998 89
all 17999
imp 18000 89
+ 17997 1
= 18002 5
imp 18003 89
all 18004
imp 18005 89
imp 18006 10690
imp 18001 18007
spec 14599 2363 14600
spec 18008 70 18009
* 127 6
= 1589 18011
imp 18012 89
all 18013
imp 18014 89
imp 17944 18015
imp 610 18016
= 1477 2363
imp 18018 89
all 18019
imp 18020 89
imp 17958 18021
imp 301 18022
all 18023
spec 2371 112 3613
spec 18024 17 18025
spec 18017 5 18026
mp 274 18027 3613
mp 291 18028 3613
mp 17996 18010 18029
= 18002 395
imp 18031 89
all 18032
imp 18033 89
imp 14420 18034
imp 14674 18035
spec 17921 6 17931
spec 18036 1 18037
mp 17908 18038 17934
imp 204 89
spec 355 1 3613
spec 354 5 18041
mp 18040 18042 3613
mp 186 18039 18043
mp 17992 18030 18044
mp 17978 17986 18045
mp 2374 18046 3613
mp 17973 17974 18047
intro 18048
dne 18049
intro 18050
mp 2376 17969 18051
intro 18052
intro 18053
intro 18054
gen 18055
gen 18056
gen 18057
gen 18058
mp 2385 17869 18059
intro 18060
mp 302 3613 3613
intro 18062
intro 18063
mp 304 3613 18064
intro 18065
dne 18066
mp 301 18067 3613
+ 5 279
s 18069
+ 18070 1
= 18071 17987
imp 18072 89
all 18073
imp 18074 89
= 358 18070
imp 18076 89
all 18077
imp 18078 89
+ 17 385
s 18080
= 1589 18081
imp 18082 89
all 18083
imp 18084 89
+ 18081 1
= 18086 5
imp 18087 89
all 18088
imp 18089 89
imp 18090 10690
imp 18085 18091
+ 1 69
s 18093
spec 14599 18094 14600
spec 18092 2363 18095
= 231 18094
spec 14629 18094 14630
= 357 193
= 1 18069
= 18069 8
refl 18093
law 18102
subst 18101 69 2139 11160 18103
subst 18100 18093 11075 18104 18103
subst 11151 11075 18093 18105 11164
= 1 687
subst 18107 254 112 3613 11162
subst 3610 254 18093 18106 18108
refl 231
law 18110
subst 18099 112 18093 18109 18111
mp 18097 18098 18112
mp 18079 18096 18113
+ 112 279
+ 18115 1
= 18116 17987
imp 18117 89
all 18118
imp 18119 89
= 18071 18115
imp 18121 89
all 18122
imp 18123 89
+ 127 385
= 18086 18125
imp 18126 89
all 18127
imp 18128 89
+ 18125 1
= 18130 5
imp 18131 89
all 18132
imp 18133 89
imp 18134 18090
imp 18129 18135
+ 112 1358
s 18137
+ 18138 1
= 18139 17
imp 18140 89
all 18141
imp 18142 89
= 18139 5
imp 18144 89
all 18145
imp 18146 89
imp 108 18147
imp 18143 18148
all 18149
+ 17 69
spec 125 18094 3613
spec 18150 18151 18152
spec 18136 2363 18153
= 280 279
imp 18155 89
all 18156
imp 18157 89
= 18086 11253
imp 18159 89
all 18160
imp 18161 89
imp 17883 18162
imp 16283 18163
+ 112 17
s 18165
+ 18166 1
= 18167 717
imp 18168 89
all 18169
imp 18170 89
imp 108 18171
imp 384 18172
all 18173
spec 2361 1 3613
spec 2360 17 18175
spec 18174 69 18176
spec 18164 69 18177
mp 253 18178 3613
spec 92 69 3613
mp 18158 18179 18180
mp 18124 18154 18181
= 18151 2363
= 18115 1
imp 18184 18134
spec 110 18151 3613
spec 18185 2363 18186
+ 2139 17
= 1 17987
= 17987 1
* 17 8672
+ 51 17
* 112 18192
= 18193 1
+ 17 2139
= 113 10450
spec 15 17 3613
spec 18196 2139 18197
+ 9943 69
+ 9945 279
= 18200 1
= 18115 113
refl 18151
law 18203
subst 18202 69 2139 11160 18204
= 18200 11244
refl 18199
law 18207
subst 18206 9943 17 9951 18208
subst 18201 18151 18195 18205 18209
spec 9963 5 9970
subst 18194 18199 18195 18210 18211
subst 18194 18195 18188 18198 18212
= 17987 313
= 168 1
= 25 42
spec 15 5 3613
spec 18216 51 18217
+ 17 51
= 1 18219
= 18219 1
+ 17 0
s 18222
= 18223 193
refl 10871
law 18225
subst 18224 10870 5 14138 18226
addS 5 0
law 18228
subst 18221 10871 6 18227 18229
refl 10865
law 18231
subst 18220 10865 6 18230 18232
subst 18215 10865 8672 18218 18233
refl 2363
law 18235
subst 18214 6 8672 18234 18236
subst 18190 18191 18188 18213 18237
subst 18189 2363 18188 18238 18236
subst 18184 18195 18188 18198 18205
subst 18184 18188 2363 18239 18240
mp 18183 18187 18241
mp 18120 18182 18242
mp 18075 18114 18243
intro 18244
mp 255 3613 3613
intro 18246
intro 18247
mp 257 3613 18248
intro 18249
dne 18250
mp 255 18245 18251
intro 18252
mp 257 3613 11289
intro 18254
dne 18255
mp 253 18253 18256
intro 18257
mp 258 18258 3613
mp 17996 3613 18259
intro 18260
gen 18261
mp 260 18068 18262
intro 18263
dne 18264
intro 18265
intro 18266
gen 18267
gen 18268
gen 18269
mp 2372 18061 18270
intro 18271
+ 357 17
+ 18273 1
= 18274 135
imp 18275 89
all 18276
imp 18277 89
= 2352 18273
imp 18279 89
all 18280
imp 18281 89
+ 359 112
s 18283
+ 18284 1
+ 360 112
= 18285 18286
imp 18287 89
all 18288
imp 18289 89
+ 18286 1
= 18291 5
imp 18292 89
all 18293
imp 18294 89
= 18285 5
imp 18296 89
all 18297
imp 18298 89
imp 18295 18299
imp 18290 18300
+ 1293 1
= 18302 17
imp 18303 89
all 18304
imp 18305 89
= 18302 5
imp 18307 89
all 18308
imp 18309 89
imp 108 18310
imp 18306 18311
all 18312
+ 231 5
s 135
spec 125 18315 3613
spec 18313 18314 18316
spec 18301 25 18317
= 18315 18314
= 2351 1
imp 18320 18299
spec 110 18315 3613
spec 18321 18314 18322
= 1 18273
s 128
= 358 18325
spec 11 112 3613
spec 18326 5 18327
refl 18314
law 18329
subst 18324 18314 18315 18328 18330
mp 18319 18323 18331
mp 18282 18318 18332
= 1589 127
imp 18334 89
all 18335
imp 18336 89
= 18291 11253
imp 18338 89
all 18339
imp 18340 89
imp 121 18341
imp 18337 18342
= 1477 359
imp 18344 89
all 18345
imp 18346 89
+ 1001 17
+ 18348 1
= 18349 717
imp 18350 89
all 18351
imp 18352 89
imp 108 18353
imp 18347 18354
all 18355
= 15731 112
imp 18357 89
all 18358
imp 18359 89
+ 3148 17
+ 18361 1
= 18362 135
imp 18363 89
all 18364
imp 18365 89
imp 108 18366
imp 18360 18367
all 18368
all 18369
spec 144 231 3613
spec 18370 17 18371
spec 18356 5 18372
spec 18343 1 18373
mp 430 18374 3613
mp 108 18375 3613
mp 18278 18333 18376
intro 18377
intro 18378
gen 18379
gen 18380
gen 18381
gen 18382
mp 2362 18272 18383
intro 18384
imp 614 89
spec 354 112 18041
= 380 112
imp 18388 89
all 18389
imp 18390 89
spec 181 17 3613
imp 121 2325
imp 430 18393
= 1589 17
imp 18395 89
all 18396
imp 18397 89
imp 108 10690
imp 18398 18399
all 18400
spec 125 168 3613
spec 18401 5 18402
spec 18394 17 18403
mp 2321 18404 3613
imp 2296 17191
imp 17205 18406
imp 17187 18407
imp 17151 18408
imp 16456 17270
imp 17284 18410
imp 17266 18411
imp 17214 18412
all 18413
imp 16482 625
imp 17361 18415
imp 17347 18416
imp 17294 18417
all 18418
all 18419
imp 17438 2336
imp 17424 18421
imp 17372 18422
all 18423
all 18424
all 18425
spec 2343 127 3613
spec 18426 112 18427
spec 18420 17 18428
spec 18414 5 18429
spec 18409 1 18430
mp 2243 18431 3613
mp 2317 18432 3613
mp 1280 18433 3613
mp 614 18434 3613
mp 625 18405 18435
mp 18391 18392 18436
intro 18437
mp 18386 18387 18438
intro 18439
intro 18440
intro 18441
intro 18442
gen 18443
gen 18444
gen 18445
gen 18446
gen 18447
mp 2350 18385 18448
intro 18449
imp 2321 89
imp 2325 89
imp 18452 614
spec 1999 17 3613
spec 18453 5 18454
spec 14599 1 14600
spec 18400 112 18456
imp 17205 10690
imp 430 18458
imp 17187 18459
imp 2230 18460
imp 17151 18461
imp 17284 14596
imp 18398 18463
imp 17266 18464
imp 1451 18465
imp 17214 18466
all 18467
imp 17361 16619
imp 2321 18469
imp 17347 18470
imp 2731 18471
imp 17294 18472
all 18473
all 18474
imp 17438 2325
imp 2321 18476
imp 17424 18477
imp 610 18478
imp 17372 18479
all 18480
all 18481
all 18482
spec 2334 127 3613
spec 18483 112 18484
spec 18475 17 18485
spec 18468 5 18486
spec 18462 1 18487
mp 2243 18488 3613
spec 17805 1 17806
spec 17804 112 18490
imp 17205 223
imp 17284 223
all 18493
spec 1388 127 3613
spec 17802 127 17807
mp 1695 18496 17809
mp 2243 18497 3613
mp 2230 18495 18498
spec 18494 5 18499
spec 18492 1 18500
mp 1280 18501 3613
mp 223 18491 18502
mp 614 18503 3613
mp 610 18489 18504
mp 2317 18505 3613
mp 2321 18506 3613
mp 1280 18507 3613
mp 2325 18457 18508
mp 614 18509 3613
mp 17973 17974 18510
intro 18511
mp 18451 18455 18512
intro 18513
intro 18514
intro 18515
intro 18516
gen 18517
gen 18518
gen 18519
gen 18520
gen 18521
mp 2344 18450 18522
intro 18523
= 9016 17
imp 18525 89
all 18526
imp 18527 89
* 17 757
= 1477 18529
imp 18530 89
all 18531
imp 18532 89
+ 18529 1
= 18534 5
imp 18535 89
all 18536
imp 18537 89
imp 18538 14596
imp 18533 18539
* 1 359
spec 16622 18541 16623
spec 18540 5 18542
mp 2300 18543 3613
imp 11341 2265
all 18545
all 18546
= 11569 11347
imp 18548 89
all 18549
imp 18550 89
+ 11352 11567
= 17 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 18551 18557
imp 18558 89
imp 18559 89
imp 18547 18560
imp 18561 89
imp 18562 89
imp 466 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 11402 11476
all 18572
all 18573
* 127 935
s 18575
+ 18576 1
= 18577 11408
imp 18578 89
all 18579
imp 18580 89
+ 11413 18575
= 17 18582
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
imp 18581 18587
imp 18588 89
imp 18589 89
imp 18574 18590
imp 18591 89
imp 18592 89
imp 466 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 17661 2281
imp 18602 89
imp 18603 89
imp 466 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 18538
imp 18601 18613
imp 18337 18614
imp 2731 18615
= 169 1417
imp 18617 89
all 18618
imp 18619 89
imp 18620 17231
all 18621
all 18622
s 1414
* 18624 5
s 18625
= 358 18626
imp 18627 89
all 18628
imp 18629 89
* 1 18626
+ 18631 127
= 17 18632
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 18630 18637
imp 18638 89
imp 18639 89
imp 18623 18640
imp 18641 89
imp 18642 89
imp 466 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 17683 15600
imp 18652 89
imp 18653 89
imp 466 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 108
imp 18651 18663
imp 18347 18664
imp 5995 18665
all 18666
imp 3471 17312
all 18668
all 18669
= 358 3477
imp 18671 89
all 18672
imp 18673 89
+ 3482 127
= 17 18675
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 18674 18680
imp 18681 89
imp 18682 89
imp 18670 18683
imp 18684 89
imp 18685 89
imp 466 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 17758
imp 18360 18695
imp 6151 18696
all 18697
all 18698
spec 17795 231 17796
spec 18699 17 18700
spec 18667 18541 18701
spec 18616 5 18702
mp 1451 18703 17811
mp 430 18704 3613
* 112 935
s 18706
+ 18707 1
= 18708 11408
imp 18709 89
all 18710
imp 18711 89
+ 11413 18706
= 17 18713
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
imp 18712 18718
imp 18719 89
imp 18720 89
imp 18574 18721
imp 18722 89
imp 18723 89
imp 466 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 17166 18732
imp 1005 17231
all 18734
all 18735
* 112 1416
s 18737
+ 18738 1
= 18739 1014
imp 18740 89
all 18741
imp 18742 89
+ 1019 18737
= 17 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
imp 18751 89
imp 18736 18752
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
imp 17361 18763
all 18764
spec 1042 359 3613
spec 18765 112 18766
spec 18733 1 18767
mp 2292 18768 3613
mp 18571 18705 18769
mp 17654 18770 3613
mp 18528 18544 18771
intro 18772
mp 2300 18773 17824
intro 18774
mp 2296 18775 17832
intro 18776
mp 2303 18777 17840
intro 18778
mp 2292 18779 17848
intro 18780
mp 2306 18781 3613
mp 18398 3613 18782
intro 18783
gen 18784
mp 2308 17633 18785
intro 18786
dne 18787
intro 18788
intro 18789
intro 18790
intro 18791
intro 18792
gen 18793
gen 18794
gen 18795
gen 18796
gen 18797
mp 2335 18524 18798
intro 18799
= 313 5
imp 18801 89
all 18802
imp 18803 89
imp 192 121
imp 18804 18805
spec 2190 5 3613
spec 18806 1 18807
= 2244 127
imp 18809 89
all 18810
imp 18811 89
imp 15581 2265
all 18813
all 18814
= 1589 15586
imp 18816 89
all 18817
imp 18818 89
+ 15591 359
= 17 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 18819 18825
imp 18826 89
imp 18827 89
imp 18815 18828
imp 18829 89
imp 18830 89
imp 466 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 2292 18804
imp 18839 18840
imp 18812 18841
= 4844 359
imp 18843 89
all 18844
imp 18845 89
imp 16400 11476
all 18847
all 18848
imp 18849 17732
imp 18850 89
imp 18851 89
imp 466 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 17166 2187
imp 18860 18861
imp 18846 18862
all 18863
= 4912 112
imp 18865 89
all 18866
imp 18867 89
imp 1473 17231
all 18869
all 18870
= 358 1480
imp 18872 89
all 18873
imp 18874 89
+ 1485 127
= 17 18876
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 18875 18881
imp 18882 89
imp 18883 89
imp 18871 18884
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
imp 1162 17231
all 18896
all 18897
imp 18898 1197
imp 18899 89
imp 18900 89
imp 466 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 2187
imp 18895 18910
imp 18868 18911
all 18912
all 18913
imp 17315 2207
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
imp 17757 2187
imp 18925 18926
imp 132 18927
all 18928
all 18929
all 18930
spec 2225 127 3613
spec 18931 112 18932
spec 18914 17 18933
spec 18864 5 18934
spec 18842 1 18935
mp 132 18936 3613
mp 2218 18937 3613
mp 2023 18938 3613
mp 2187 18808 18939
spec 16355 1 16356
imp 2292 223
mp 2230 18495 3613
spec 18494 17 18943
spec 18942 1 18944
mp 2023 18945 3613
mp 223 18941 18946
subst 1748 1 0 3613 11645
mp 2531 18947 18948
intro 18949
mp 192 18940 18950
intro 18951
intro 18952
intro 18953
intro 18954
gen 18955
gen 18956
gen 18957
gen 18958
gen 18959
mp 2239 18800 18960
intro 18961
imp 17284 89
all 18963
imp 17361 89
all 18965
imp 18966 89
spec 1047 359 3613
spec 18967 1 18968
= 9965 112
imp 18970 89
all 18971
imp 18972 89
* 359 1
= 18974 5
imp 18975 89
all 18976
imp 18977 89
imp 17155 18828
imp 18979 89
imp 18980 89
imp 466 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
* 750 112
s 18990
+ 18991 1
= 18992 15586
imp 18993 89
all 18994
imp 18995 89
+ 15591 18990
= 17 18997
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
imp 18996 19002
imp 19003 89
imp 19004 89
imp 17155 19005
imp 19006 89
imp 19007 89
imp 466 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
s 2765
+ 19017 1
= 19018 16405
imp 19019 89
all 19020
imp 19021 89
+ 16410 2765
= 17 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 19022 19028
imp 19029 89
imp 19030 89
imp 17234 19031
imp 19032 89
imp 19033 89
imp 466 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
= 395 1
imp 17245 19043
imp 19042 19044
imp 1473 17312
all 19046
all 19047
imp 19048 18884
imp 19049 89
imp 19050 89
imp 466 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19048 16735
imp 19060 89
imp 19061 89
imp 466 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 19070 104
imp 19059 19071
all 19072
imp 17777 1233
imp 19074 89
imp 19075 89
imp 466 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 17788 104
imp 19084 19085
all 19086
all 19087
spec 1249 750 3613
spec 19088 127 19089
spec 19073 313 19090
spec 19045 17 19091
imp 749 17231
all 19093
all 19094
= 19018 17499
imp 19096 89
all 19097
imp 19098 89
+ 17504 2765
= 17 19100
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
imp 19099 19105
imp 19106 89
imp 19107 89
imp 19095 19108
imp 19109 89
imp 19110 89
imp 466 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
= 169 13506
imp 19120 89
all 19121
imp 19122 89
imp 19123 17231
all 19124
all 19125
s 3067
+ 19127 1
+ 935 359
s 19129
* 19130 5
s 19131
= 19128 19132
imp 19133 89
all 19134
imp 19135 89
* 1 19132
+ 19137 3067
= 17 19138
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
imp 19136 19143
imp 19144 89
imp 19145 89
imp 19126 19146
imp 19147 89
imp 19148 89
imp 466 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 18909 19157
+ 1390 750
= 169 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 17312
all 19164
all 19165
* 902 112
s 19167
+ 19168 1
+ 1416 127
s 19170
* 19171 5
s 19172
= 19169 19173
imp 19174 89
all 19175
imp 19176 89
* 1 19173
+ 19178 19167
= 17 19179
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
imp 19177 19184
imp 19185 89
imp 19186 89
imp 19166 19187
imp 19188 89
imp 19189 89
imp 466 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 17438 19198
all 19199
= 1477 16405
imp 19201 89
all 19202
imp 19203 89
+ 16410 750
= 17 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
imp 19204 19210
imp 19211 89
imp 19212 89
imp 18849 19213
imp 19214 89
imp 19215 89
imp 466 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 18871 16735
imp 19225 89
imp 19226 89
imp 466 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 895 17389
all 19236
all 19237
imp 19238 989
imp 19239 89
imp 19240 89
imp 466 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
+ 1648 750
= 169 19250
imp 19251 89
all 19252
imp 19253 89
imp 19254 17389
all 19255
all 19256
+ 1469 127
s 19258
* 19259 5
s 19260
= 1291 19261
imp 19262 89
all 19263
imp 19264 89
* 1 19261
+ 19266 1289
= 17 19267
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 19265 19272
imp 19273 89
imp 19274 89
imp 19257 19275
imp 19276 89
imp 19277 89
imp 466 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19249 19286
all 19287
all 19288
imp 19235 19289
* 5 1639
s 19291
+ 19292 1
= 19293 491
imp 19294 89
all 19295
imp 19296 89
+ 496 19291
= 127 19298
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
imp 19297 19303
imp 19304 89
imp 485 19305
imp 895 19306
all 19307
all 19308
imp 19309 989
imp 19310 89
imp 19311 89
imp 466 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 1285 19306
all 19321
all 19322
imp 19323 1309
imp 19324 89
imp 19325 89
imp 466 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19320 19334
all 19335
all 19336
imp 17438 19337
all 19338
spec 1326 750 3613
spec 19339 359 19340
spec 19290 112 19341
mp 19224 19342 3613
spec 19200 5 19343
spec 19158 1 19344
mp 17284 19345 3613
subst 19119 717 127 3613 19346
mp 19016 19092 19347
mp 18989 19348 3613
= 313 313
= 9965 395
imp 19351 89
spec 19352 1 3613
refl 313
law 19354
mp 19350 19353 19355
intro 19356
subst 18978 313 17 19349 19357
mp 18973 3613 19358
intro 19359
gen 19360
mp 18964 18969 19361
intro 19362
dne 19363
mp 533 3613 19364
intro 19365
gen 19366
mp 131 3613 19367
intro 19368
dne 19369
intro 19370
intro 19371
intro 19372
gen 19373
gen 19374
gen 19375
gen 19376
gen 19377
mp 2226 18962 19378
intro 19379
all 1342
imp 19381 89
= 113 148
imp 19383 89
all 19384
imp 19385 89
= 128 146
imp 19387 89
all 19388
imp 19389 89
imp 17887 848
imp 19390 19391
spec 17069 70 17070
spec 19392 5 19393
= 128 395
imp 19395 89
all 19396
imp 19397 89
imp 223 19398
spec 547 17 3613
spec 19399 1 19400
spec 11696 1 11697
mp 97 19402 14428
subst 191 0 1 3613 11702
mp 191 3613 19404
intro 19405
mp 11694 19403 19406
mp 223 19401 19407
mp 19386 19394 19408
= 148 1
imp 19410 17887
spec 110 70 3613
spec 19411 5 19412
mp 2184 19413 3613
mp 19382 19409 19414
intro 19415
mul0 17
law 19417
= 148 313
refl 70
law 19420
subst 19419 1 0 3613 19421
subst 19410 16162 0 19418 19422
= 1 148
subst 19424 70 5 3613 19421
subst 402 70 0 19423 19425
mp 269 3613 19426
intro 19427
mp 192 19416 19428
mp 117 3613 19429
intro 19430
gen 19431
mp 2186 3613 19432
intro 19433
dne 19434
intro 19435
intro 19436
gen 19437
gen 19438
mp 2191 19380 19439
intro 19440
= 51 51
imp 1689 19442
+ 1700 51
= 19444 51
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 2417 19449
imp 19450 89
imp 1695 19451
imp 19452 89
imp 19443 19453
imp 19454 89
imp 1689 2606
= 2801 51
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
imp 2800 19461
imp 19462 89
imp 1695 19463
imp 19464 89
imp 19456 19465
imp 19466 89
imp 2181 104
imp 19467 19468
all 19469
imp 268 2606
= 1051 51
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 952 19476
imp 19477 89
imp 274 19478
imp 19479 89
imp 19471 19480
imp 19481 89
imp 268 1131
= 314 51
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
imp 253 19488
imp 19489 89
imp 274 19490
imp 19491 89
imp 19483 19492
imp 19493 89
imp 19494 104
imp 19482 19495
all 19496
all 19497
spec 1067 51 3613
spec 19498 450 19499
spec 19470 1 19500
spec 19469 51 19501
mp 2181 19502 3613
* 450 0
+ 19504 51
= 19505 51
imp 19506 89
imp 2417 19507
imp 19508 89
+ 19504 1
= 19510 51
imp 19511 89
imp 1753 19512
imp 19513 89
imp 19514 2181
= 10677 51
imp 19516 89
imp 1753 19517
imp 19518 89
imp 19519 2181
all 19520
= 254 51
imp 19522 89
imp 253 19523
imp 19524 89
imp 19525 19494
all 19526
all 19527
spec 329 51 3613
spec 19528 450 19529
spec 19521 0 19530
spec 19515 51 19531
= 451 6
imp 19533 89
all 19534
imp 19535 89
imp 223 19536
spec 175 51 3613
spec 19537 51 19538
spec 92 51 3613
mp 2660 19539 19540
mp 2417 3613 19541
= 19505 1
+ 0 51
spec 3 51 3613
= 19505 10862
= 19504 1
* 8647 0
mul0 8647
law 19549
* 1 0
= 19504 19551
refl 19504
law 19553
subst 19552 450 8647 8698 19554
subst 19547 19548 0 19550 19555
refl 19505
law 19557
subst 19546 19504 0 19556 19558
subst 19543 19544 51 19545 19559
mp 19506 19542 19560
intro 19561
mp 19509 19532 19562
mp 19455 19503 19563
intro 19564
gen 19565
mp 2183 19441 19566
intro 19567
imp 1899 89
spec 198 1 3613
mp 192 19570 3613
imp 2008 191
imp 1280 2031
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
imp 274 19577
imp 2004 19578
imp 19579 89
imp 1069 19580
imp 19581 89
imp 19582 89
imp 19572 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 2248 191
= 380 1088
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 552 19594
imp 19595 89
imp 19596 89
imp 11563 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 301 19602
imp 2243 19603
imp 19604 89
imp 297 19605
imp 19606 89
imp 19607 89
imp 19589 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
subst 331 5 193 3613 15444
= 2097 1088
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 2095 19619
imp 19620 89
imp 19621 89
imp 11563 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 2091 19627
imp 2243 19628
imp 19629 89
imp 2087 19630
imp 19631 89
imp 19632 89
imp 19589 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
spec 2123 17 3613
imp 1953 89
imp 848 89
imp 19641 278
spec 355 17 3613
spec 19642 51 19643
mp 19640 19644 3613
mp 1949 19639 19645
spec 19638 1 19646
subst 19613 193 5 19614 19647
mp 19588 3613 19648
intro 19649
gen 19650
mp 196 19571 19651
intro 19652
dne 19653
mp 2167 3613 19654
intro 19655
spec 2165 0 3613
imp 1953 1900
imp 470 1178
all 19659
all 19660
imp 19661 1119
imp 19662 89
imp 19663 89
imp 466 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19672 2063
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 223 19677
imp 1949 19678
imp 19679 89
imp 1902 19680
imp 19681 89
imp 19682 89
imp 19658 19683
imp 19684 89
spec 2160 5 3613
subst 19685 0 1 18948 19686
mp 1942 19657 19687
intro 19688
mp 2167 3613 19689
intro 19690
mp 192 19656 19691
intro 19692
dne 19693
mp 2167 3613 19694
intro 19695
imp 1953 19685
spec 2163 5 3613
spec 19697 1 19698
mp 1899 19699 3613
mp 1942 19657 19700
intro 19701
mp 2167 3613 19702
intro 19703
mp 19569 19696 19704
intro 19705
dne 19706
gen 19707
gen 19708
mp 2169 19568 19709
intro 19710
mp 1901 3613 16209
mp 1902 3613 16209
spec 181 51 3613
imp 121 2085
imp 1949 19715
imp 108 2085
imp 1906 19717
all 19718
spec 125 450 3613
spec 19719 5 19720
spec 19716 51 19721
mp 1906 19722 3613
mp 1899 19723 3613
mp 2412 19714 19724
intro 19725
dne 19726
intro 19727
intro 19728
mp 1936 19713 19729
intro 19730
mp 1939 19712 19731
intro 19732
intro 19733
gen 19734
gen 19735
mp 2164 19711 19736
intro 19737
mp 2129 3613 16209
mp 2130 3613 16209
spec 181 0 3613
= 2 0
imp 19742 89
all 19743
imp 19744 89
imp 97 223
imp 2134 19746
spec 17805 0 17806
spec 19747 0 19748
mp 2134 19749 3613
spec 92 0 3613
mp 19745 19750 19751
mp 2134 19741 19752
intro 19753
dne 19754
intro 19755
intro 19756
mp 2154 19740 19757
intro 19758
mp 2157 19739 19759
intro 19760
gen 19761
mp 2161 19738 19762
intro 19763
s 6
= 19765 0
imp 19766 191
= 219 489
imp 19768 89
all 19769
imp 19770 89
= 8 2096
imp 19772 89
all 19773
imp 19774 89
s 2096
+ 19776 1
= 19777 1969
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19775 19782
imp 19783 89
imp 19784 89
imp 1968 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 19771 19790
imp 1949 19791
imp 19792 89
imp 19767 19793
imp 19794 89
imp 19795 89
imp 1954 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 2121 19801
all 19802
imp 1899 191
= 451 1921
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 2128 19809
imp 19810 89
imp 19811 89
imp 1000 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 2660 19817
imp 1906 19818
imp 19819 89
imp 2656 19820
imp 19821 89
imp 19822 89
imp 19804 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
ind 2121
imp 2655 1900
= 451 2139
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
imp 2128 19835
imp 19836 89
imp 19837 89
imp 1130 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 2660 19843
imp 2085 19844
imp 19845 89
imp 19830 19846
imp 19847 89
imp 19848 89
imp 2129 19849
imp 19850 89
spec 19826 0 3613
spec 1944 1 3613
spec 1943 51 19853
mp 2085 19854 3613
mp 19851 19852 19855
intro 19856
mp 19828 19829 19857
= 489 0
imp 19859 191
= 219 2096
imp 19861 89
all 19862
imp 19863 89
= 8 1012
imp 19865 89
all 19866
imp 19867 89
s 1012
+ 19869 1
= 19870 486
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 19868 19875
imp 19876 89
imp 19877 89
imp 1280 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19864 19883
imp 2004 19884
imp 19885 89
imp 19860 19886
imp 19887 89
imp 19888 89
imp 19572 19889
imp 19890 89
imp 19891 89
all 19892
imp 19893 89
= 219 231
imp 19895 89
all 19896
imp 19897 89
= 168 0
imp 19899 191
= 8 357
imp 19901 89
all 19902
imp 19903 89
+ 1012 1
= 19905 486
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19904 19910
imp 19911 89
imp 19912 89
imp 1280 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 19898 19918
imp 2004 19919
imp 19920 89
imp 19900 19921
imp 19922 89
imp 19923 89
imp 19572 19924
imp 19925 89
imp 19926 19918
imp 19898 19927
imp 2004 19928
imp 19610 19602
imp 301 19930
imp 2243 19931
all 19932
spec 1995 17 3613
spec 19933 6 19934
spec 19929 1 19935
mp 1949 19936 3613
spec 229 5 3613
mp 2091 19937 19938
mp 2118 19939 3613
= 2096 0
imp 19941 191
= 219 1012
imp 19943 89
all 19944
imp 19945 89
= 8 3156
imp 19947 89
all 19948
imp 19949 89
s 3156
+ 19951 1
= 19952 1088
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
imp 19950 19957
imp 19958 89
imp 19959 89
imp 11563 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 19946 19965
imp 2243 19966
imp 19967 89
imp 19942 19968
imp 19969 89
imp 19970 89
imp 19589 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
imp 2008 2086
imp 19859 2086
imp 3152 1266
all 19979
all 19980
imp 19981 3172
imp 19982 89
imp 19983 89
imp 466 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 19878
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 19864 19997
imp 2004 19998
imp 19999 89
imp 19978 20000
imp 20001 89
imp 20002 89
imp 19977 20003
imp 20004 89
spec 19974 6 3613
imp 2248 19899
imp 191 19899
imp 18547 11385
imp 20009 89
imp 20010 89
imp 466 20011
imp 20012 89
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
= 169 1088
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 204 20024
imp 20025 89
imp 20026 89
imp 20019 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 223 20032
imp 2243 20033
imp 20034 89
imp 20008 20035
imp 20036 89
imp 20037 89
imp 20007 20038
imp 20039 89
+ 1969 1
= 20041 2096
imp 20042 89
all 20043
imp 20044 89
* 17 359
+ 20046 1
= 20047 5
imp 20048 89
all 20049
imp 20050 89
= 8 20046
imp 20052 89
all 20053
imp 20054 89
= 1969 1
imp 20055 20056
imp 20051 20057
spec 214 1209 3613
spec 20058 489 20059
= 19870 5
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20065 19868
spec 1999 489 3613
spec 20066 1209 20067
mp 19782 20068 3613
mp 20045 20060 20069
mp 2101 20070 3613
imp 1005 1178
all 20072
all 20073
* 112 750
s 20075
+ 20076 1
= 20077 1014
imp 20078 89
all 20079
imp 20080 89
+ 1019 20075
= 17 20082
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
imp 20081 20087
imp 20088 89
imp 20089 89
imp 20074 20090
imp 20091 89
imp 20092 89
imp 466 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 19992 20040
imp 2243 20102
imp 4848 269
= 169 970
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 204 20109
imp 20110 89
imp 20111 89
imp 11501 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
imp 223 20117
imp 17151 20118
imp 20119 89
imp 2055 20120
imp 20121 89
imp 20122 89
imp 20104 20123
imp 20124 89
imp 11563 20125
imp 17151 20126
all 20127
spec 2080 112 3613
spec 20128 6 20129
spec 20103 1209 20130
mp 2004 20131 3613
= 11524 3158
imp 20133 89
all 20134
imp 20135 89
+ 3163 11522
= 17 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20136 20142
imp 20143 89
imp 20144 89
imp 19981 20145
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
imp 2023 20156
spec 11595 5 11596
spec 20157 1 20158
mp 1968 20159 3613
mp 20101 20132 20160
subst 20040 1209 489 20071 20161
mp 20005 20006 20162
intro 20163
mp 19976 3613 20164
intro 20165
imp 19859 269
imp 2023 19878
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 19864 20172
imp 2004 20173
imp 20174 89
imp 20167 20175
imp 20176 89
imp 20177 89
imp 2009 20178
imp 20179 89
spec 19974 5 3613
imp 19941 268
imp 2292 19960
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 19946 20187
imp 2243 20188
imp 20189 89
imp 20182 20190
imp 20191 89
imp 20192 89
imp 2249 20193
imp 20194 89
imp 19874 20195
imp 19868 20196
imp 2023 20197
imp 19946 20198
imp 2243 20199
= 219 3156
imp 20201 89
all 20202
imp 20203 89
= 1012 0
imp 20205 269
= 8 11345
imp 20207 89
all 20208
imp 20209 89
s 11345
+ 20211 1
= 20212 970
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 20210 20217
imp 20218 89
imp 20219 89
imp 11501 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20204 20225
imp 17151 20226
imp 20227 89
imp 20206 20228
imp 20229 89
imp 20230 89
imp 20104 20231
imp 20232 89
imp 19956 20233
imp 19950 20234
imp 11563 20235
imp 20204 20236
imp 17151 20237
all 20238
= 380 970
imp 20240 89
all 20241
imp 20242 89
imp 4916 269
= 358 1163
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 614 20249
imp 20250 89
imp 20251 89
imp 18909 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 274 20257
imp 17214 20258
imp 20259 89
imp 270 20260
imp 20261 89
imp 20262 89
imp 20244 20263
imp 20264 89
imp 20243 20265
imp 552 20266
imp 17284 20267
imp 274 20268
imp 17214 20269
all 20270
all 20271
spec 2052 112 3613
spec 20272 489 20273
spec 20239 5 20274
spec 20200 1 20275
mp 2004 20276 3613
spec 229 168 3613
mp 19864 20277 20278
mp 1968 20279 3613
= 380 2096
imp 20281 89
all 20282
imp 20283 89
= 25 357
imp 20285 89
all 20286
imp 20287 89
imp 2325 108
imp 20288 20289
spec 125 1 3613
spec 124 168 20291
spec 20290 489 20292
mp 2095 20293 3613
spec 102 168 3613
mp 20284 20294 20295
mp 19775 20280 20296
mp 19781 20297 3613
mp 20180 20181 20298
intro 20299
mp 19976 3613 20300
intro 20301
mp 19782 20166 20302
intro 20303
dne 20304
intro 20305
mp 2101 3613 3613
intro 20307
intro 20308
mp 2103 3613 20309
intro 20310
dne 20311
mp 2101 20306 20312
intro 20313
mp 2095 3613 3613
intro 20315
intro 20316
mp 2103 3613 20317
intro 20318
dne 20319
mp 2095 20314 20320
intro 20321
mp 2104 3613 3613
intro 20323
intro 20324
mp 2106 3613 20325
intro 20326
dne 20327
mp 2104 20322 20328
intro 20329
mp 1968 3613 3613
intro 20331
intro 20332
mp 2106 3613 20333
intro 20334
dne 20335
mp 1968 20330 20336
intro 20337
mp 2107 20338 3613
mp 19976 3613 20339
intro 20340
gen 20341
mp 2109 19940 20342
intro 20343
dne 20344
mp 19894 3613 20345
intro 20346
gen 20347
mp 2120 3613 20348
intro 20349
dne 20350
intro 20351
gen 20352
mp 19803 19858 20353
intro 20354
gen 20355
mp 2124 19764 20356
intro 20357
= 7 1921
imp 20359 89
all 20360
imp 20361 89
imp 2008 268
imp 269 268
= 380 486
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
imp 552 20369
imp 20370 89
imp 20371 89
imp 11521 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 301 20377
imp 2004 20378
imp 20379 89
imp 20364 20380
imp 20381 89
imp 20382 89
imp 20363 20383
imp 20384 89
imp 2059 20385
imp 204 20386
imp 1208 20387
imp 301 20388
imp 2004 20389
imp 2248 269
= 358 1088
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 614 20396
imp 20397 89
imp 20398 89
imp 17205 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
imp 274 20404
imp 2243 20405
imp 20406 89
imp 270 20407
imp 20408 89
imp 20409 89
imp 20391 20410
imp 20411 89
imp 20368 20412
imp 552 20413
imp 1280 20414
imp 274 20415
imp 2243 20416
all 20417
= 358 970
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
imp 614 20423
imp 20424 89
imp 20425 89
imp 11501 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 274 20431
imp 17151 20432
imp 20433 89
imp 270 20434
imp 20435 89
imp 20436 89
imp 20104 20437
imp 20438 89
imp 19593 20439
imp 552 20440
imp 11563 20441
imp 274 20442
imp 17151 20443
all 20444
all 20445
spec 2052 17 3613
spec 20446 1 20447
spec 20418 5 20448
spec 20390 1 20449
mp 1949 20450 3613
imp 1208 223
imp 1280 223
all 20453
spec 1388 17 3613
spec 17802 17 17807
mp 1695 20456 17809
mp 1949 20457 3613
mp 274 20455 20458
spec 20454 5 20459
spec 20452 1 20460
mp 1000 20461 3613
mp 223 20451 20462
mp 1000 20463 3613
spec 92 1 3613
mp 92 20464 20465
+ 453 1
= 20467 1921
imp 20468 89
all 20469
imp 20470 89
= 7 453
imp 20472 89
all 20473
imp 20474 89
= 169 14682
imp 20476 89
all 20477
imp 20478 89
= 14683 5
imp 20480 89
all 20481
imp 20482 89
imp 20483 186
imp 20479 20484
s 55
spec 14423 20486 14424
spec 20485 11262 20487
= 193 20486
imp 10861 186
spec 110 193 3613
spec 20490 20486 20491
= 1 453
= 453 1
= 453 193
refl 20486
law 20496
subst 20495 55 1 10529 20497
subst 20494 193 10862 10883 20498
subst 20494 10862 219 10864 20499
subst 20493 20486 219 20500 20497
subst 10861 219 20486 20501 10884
mp 20489 20492 20502
mp 20475 20488 20503
= 1070 1921
imp 20505 89
all 20506
imp 20507 89
= 20467 148
imp 20509 89
all 20510
imp 20511 89
= 14683 146
imp 20513 89
all 20514
imp 20515 89
imp 17887 20483
imp 20516 20517
+ 14625 1
= 20519 17
imp 20520 89
all 20521
imp 20522 89
= 20519 5
imp 20524 89
all 20525
imp 20526 89
imp 108 20527
imp 20523 20528
all 20529
spec 125 20486 3613
spec 20530 70 20531
spec 20518 11262 20532
= 14683 395
imp 20534 89
all 20535
imp 20536 89
imp 108 20537
imp 301 20538
imp 2004 20539
= 14683 16941
imp 20541 89
all 20542
imp 20543 89
imp 108 20544
imp 301 20545
imp 2243 20546
all 20547
spec 14700 17 14701
spec 20548 1 20549
spec 20540 1 20550
mp 1949 20551 3613
mp 223 20552 20462
mp 92 20553 20465
mp 20512 20533 20554
= 70 11262
spec 19411 11262 19412
spec 11158 1 11159
mp 20556 20557 20558
mp 20508 20555 20559
mp 20471 20504 20560
mp 20362 20466 20561
intro 20562
intro 20563
gen 20564
gen 20565
gen 20566
mp 2081 20358 20567
intro 20568
imp 10731 2085
imp 2243 20570
spec 19719 112 19720
spec 20571 51 20572
mp 2004 20573 3613
mp 2008 20574 3613
mp 2412 19714 20575
intro 20576
dne 20577
intro 20578
mp 2009 3613 20579
= 113 0
imp 20581 89
all 20582
imp 20583 89
imp 848 223
imp 610 20585
spec 17805 17 17806
spec 20586 0 20587
mp 274 20588 3613
imp 1766 848
spec 110 17 3613
spec 20590 0 20591
mp 268 20592 3613
mp 20584 20589 20593
mp 2134 19741 20594
intro 20595
dne 20596
intro 20597
mp 270 3613 20598
spec 2034 1 3613
mp 552 3613 3613
mp 1973 20601 3613
intro 20602
mp 1976 20331 20603
intro 20604
mp 1979 20600 20605
intro 20606
intro 20607
intro 20608
mp 2038 20599 20609
intro 20610
mp 2041 20580 20611
intro 20612
intro 20613
intro 20614
intro 20615
intro 20616
intro 20617
gen 20618
gen 20619
gen 20620
gen 20621
mp 2053 20569 20622
intro 20623
mp 186 3613 18043
intro 20625
dne 20626
intro 20627
gen 20628
gen 20629
mp 2000 20624 20630
intro 20631
mp 1987 3613 3613
intro 20633
intro 20634
mp 1989 3613 20635
intro 20636
dne 20637
mp 1984 3613 3613
intro 20639
intro 20640
mp 1986 20638 20641
intro 20642
dne 20643
mp 1949 20644 3613
mp 301 20645 3613
intro 20646
intro 20647
intro 20648
gen 20649
gen 20650
gen 20651
mp 1996 20632 20652
intro 20653
imp 1106 509
imp 20655 89
imp 20656 89
imp 466 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
= 7 9914
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
imp 223 20670
imp 20671 89
imp 20672 89
imp 20665 20673
imp 20674 89
spec 1932 51 3613
spec 520 5 3613
mp 20665 3613 20677
mp 223 3613 3613
= 1 9914
refl 452
law 20681
subst 20680 452 5 14140 20682
subst 186 5 452 20683 3613
mp 20669 20679 20684
intro 20685
mp 20672 20678 20686
intro 20687
mp 20675 20676 20688
intro 20689
intro 20690
intro 20691
mp 1936 19713 20692
intro 20693
mp 1939 19712 20694
intro 20695
intro 20696
gen 20697
gen 20698
mp 1945 20654 20699
intro 20700
imp 1864 1103
all 20702
all 20703
imp 20704 1883
imp 20705 89
imp 20706 89
imp 466 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
s 11046
+ 20716 1
= 20717 1869
imp 20718 89
all 20719
imp 20720 89
+ 1874 11046
= 17 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20721 20727
imp 20728 89
imp 20729 89
imp 20704 20730
imp 20731 89
imp 20732 89
imp 466 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 1130 20741
spec 1042 1 3613
spec 1041 0 20743
spec 20742 51 20744
spec 520 1 3613
mp 520 20745 20746
subst 20715 55 1 10529 20747
gen 20748
mp 1895 20701 20749
intro 20750
+ 2829 1390
= 169 20752
imp 20753 89
all 20754
imp 20755 89
imp 20756 1410
all 20757
all 20758
+ 2752 1416
s 20760
* 20761 5
s 20762
= 380 20763
imp 20764 89
all 20765
imp 20766 89
* 1 20763
+ 20768 112
= 17 20769
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
imp 20767 20774
imp 20775 89
imp 20776 89
imp 20759 20777
imp 20778 89
imp 20779 89
imp 466 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
+ 1416 750
spec 5672 20791 5673
= 254 1639
imp 20793 89
imp 253 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 301 20799
imp 20800 89
imp 297 20801
imp 20802 89
imp 20803 89
all 20804
imp 5688 89
spec 309 1648 3613
spec 20806 1 20807
+ 3384 1639
= 169 20809
imp 20810 89
all 20811
imp 20812 89
imp 20813 1410
all 20814
all 20815
+ 2825 1648
s 20817
* 20818 5
s 20819
= 380 20820
imp 20821 89
all 20822
imp 20823 89
* 1 20820
+ 20825 112
= 17 20826
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 20824 20831
imp 20832 89
imp 20833 89
imp 20816 20834
imp 20835 89
imp 20836 89
imp 466 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
spec 5672 1649 5673
= 254 2834
imp 20849 89
imp 253 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 301 20855
imp 20856 89
imp 297 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
spec 309 1639 3613
spec 20862 1 20863
= 750 5
imp 1689 20865
= 15731 450
imp 20867 89
all 20868
imp 20869 89
+ 1700 757
= 20871 17
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
imp 20870 20876
imp 20877 89
imp 1695 20878
imp 20879 89
imp 20866 20880
imp 20881 89
= 757 17
imp 1689 20883
= 5801 112
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
imp 5800 20889
imp 20890 89
imp 1695 20891
imp 20892 89
imp 20884 20893
imp 20894 89
= 757 1
imp 9727 20896
imp 20895 20897
spec 9744 750 9774
spec 20898 1 20899
imp 1689 20896
= 5801 5
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 5800 20906
imp 20907 89
imp 1695 20908
imp 20909 89
imp 20901 20910
imp 20911 89
= 280 2834
imp 20913 89
imp 278 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 274 20919
imp 20920 89
imp 270 20921
imp 20922 89
+ 3887 2825
= 169 20924
imp 20925 89
all 20926
imp 20927 89
imp 20928 1410
all 20929
all 20930
s 20809
* 20932 5
s 20933
= 1589 20934
imp 20935 89
all 20936
imp 20937 89
* 1 20934
+ 20939 359
= 17 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20938 20945
imp 20946 89
imp 20947 89
imp 20931 20948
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
= 9147 2752
imp 20960 89
imp 6155 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 6151 20966
imp 20967 89
imp 9145 20968
imp 20969 89
= 6119 16046
imp 20971 89
all 20972
imp 20973 89
+ 16051 1469
= 17 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20974 20980
imp 20981 89
imp 20982 89
imp 16044 20983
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
imp 7927 6348
* 2829 2752
+ 20996 1
= 20997 2834
imp 20998 89
imp 7936 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 7932 21004
imp 21005 89
imp 20995 21006
imp 21007 89
= 7902 6265
imp 21009 89
all 21010
imp 21011 89
+ 6270 2834
= 17 21013
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 21012 21018
imp 21019 89
imp 21020 89
imp 6263 21021
imp 21022 89
imp 21023 89
imp 466 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
= 8049 6393
imp 21033 89
all 21034
imp 21035 89
+ 6398 3384
= 17 21037
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
imp 21036 21042
imp 21043 89
imp 21044 89
imp 6391 21045
imp 21046 89
imp 21047 89
imp 466 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 8074 6475
* 2825 1639
+ 21058 1
= 21059 3384
imp 21060 89
imp 8083 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
imp 8079 21066
imp 21067 89
imp 21057 21068
imp 21069 89
= 5846 5769
imp 21071 89
all 21072
imp 21073 89
+ 5774 1390
= 17 21075
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 21074 21080
imp 21081 89
imp 21082 89
imp 5766 21083
imp 21084 89
imp 21085 89
imp 466 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
= 5825 1639
imp 21095 89
imp 5823 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 5819 21101
imp 21102 89
imp 5815 21103
imp 21104 89
+ 4067 2834
= 169 21106
imp 21107 89
all 21108
imp 21109 89
imp 21110 1410
all 21111
all 21112
+ 3708 2829
s 21114
* 21115 5
s 21116
= 1477 21117
imp 21118 89
all 21119
imp 21120 89
* 1 21117
+ 21122 750
= 17 21123
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 21121 21128
imp 21129 89
imp 21130 89
imp 21113 21131
imp 21132 89
imp 21133 89
imp 466 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
= 396 3384
imp 21143 89
imp 394 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 610 21149
imp 21150 89
imp 5721 21151
imp 21152 89
imp 21153 6025
imp 21142 21154
imp 21105 21155
imp 21094 21156
imp 21070 21157
imp 21056 21158
= 8185 6508
imp 21160 89
all 21161
imp 21162 89
+ 6513 3708
= 17 21164
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
imp 21163 21169
imp 21170 89
imp 21171 89
imp 6506 21172
imp 21173 89
imp 21174 89
imp 466 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 8210 7927
* 2834 2829
+ 21185 1
= 21186 3708
imp 21187 89
imp 8219 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 8215 21193
imp 21194 89
imp 21184 21195
imp 21196 89
= 5883 5964
imp 21198 89
all 21199
imp 21200 89
+ 5969 1648
= 17 21202
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
imp 21201 21207
imp 21208 89
imp 21209 89
imp 5961 21210
imp 21211 89
imp 21212 89
imp 466 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
= 5924 2829
imp 21222 89
imp 5922 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 5918 21228
imp 21229 89
imp 5914 21230
imp 21231 89
+ 4235 3384
= 169 21233
imp 21234 89
all 21235
imp 21236 89
imp 21237 1410
all 21238
all 21239
s 20924
* 21241 5
s 21242
= 358 21243
imp 21244 89
all 21245
imp 21246 89
* 1 21243
+ 21248 127
= 17 21249
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
imp 21247 21254
imp 21255 89
imp 21256 89
imp 21240 21257
imp 21258 89
imp 21259 89
imp 466 21260
imp 21261 89
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
= 254 3708
imp 21269 89
imp 253 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 301 21275
imp 21276 89
imp 297 21277
imp 21278 89
imp 21279 6169
imp 21268 21280
imp 21232 21281
imp 21221 21282
imp 21197 21283
imp 21183 21284
all 21285
= 8312 6611
imp 21287 89
all 21288
imp 21289 89
+ 6616 3887
= 17 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 21290 21296
imp 21297 89
imp 21298 89
imp 6609 21299
imp 21300 89
imp 21301 89
imp 466 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 8337 8074
* 3384 2825
+ 21312 1
= 21313 3887
imp 21314 89
imp 8346 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 8342 21320
imp 21321 89
imp 21311 21322
imp 21323 89
= 6041 6121
imp 21325 89
all 21326
imp 21327 89
+ 6126 2752
= 17 21329
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 21328 21334
imp 21335 89
imp 21336 89
imp 6118 21337
imp 21338 89
imp 21339 89
imp 466 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
imp 21345 89
all 21346
imp 21347 89
imp 6070 268
* 1390 112
+ 21350 1
= 21351 2825
imp 21352 89
imp 6079 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 6075 21358
imp 21359 89
imp 21349 21360
imp 21361 89
+ 4368 3708
= 169 21363
imp 21364 89
all 21365
imp 21366 89
imp 21367 1410
all 21368
all 21369
s 21106
* 21371 5
s 21372
= 358 21373
imp 21374 89
all 21375
imp 21376 89
* 1 21373
+ 21378 127
= 17 21379
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 21377 21384
imp 21385 89
imp 21386 89
imp 21370 21387
imp 21388 89
imp 21389 89
imp 466 21390
imp 21391 89
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
= 254 3887
imp 21399 89
imp 253 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 301 21405
imp 21406 89
imp 297 21407
imp 21408 89
imp 21409 402
imp 21398 21410
imp 21362 21411
imp 21348 21412
imp 21324 21413
imp 21310 21414
all 21415
all 21416
+ 6311 1
= 21418 6724
imp 21419 89
all 21420
imp 21421 89
+ 6729 4067
= 17 21423
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
imp 21422 21428
imp 21429 89
imp 21430 89
imp 6722 21431
imp 21432 89
imp 21433 89
imp 466 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
all 21440
imp 21441 89
= 3384 0
imp 21443 8210
= 219 3708
imp 21445 89
all 21446
imp 21447 89
= 7 3887
imp 21449 89
all 21450
imp 21451 89
* 3708 2834
+ 21453 1
= 21454 4067
imp 21455 89
imp 21452 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 21448 21461
imp 21462 89
imp 21444 21463
imp 21464 89
= 1477 6265
imp 21466 89
all 21467
imp 21468 89
+ 6270 750
= 17 21470
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
imp 21469 21475
imp 21476 89
imp 21477 89
imp 6263 21478
imp 21479 89
imp 21480 89
imp 466 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
= 1507 2834
imp 21490 89
imp 394 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 610 21496
imp 21497 89
imp 1506 21498
imp 21499 89
+ 4474 3887
= 169 21501
imp 21502 89
all 21503
imp 21504 89
imp 21505 1410
all 21506
all 21507
s 21233
* 21509 5
s 21510
= 358 21511
imp 21512 89
all 21513
imp 21514 89
* 1 21511
+ 21516 127
= 17 21517
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
imp 21515 21522
imp 21523 89
imp 21524 89
imp 21508 21525
imp 21526 89
imp 21527 89
imp 466 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 9063 402
imp 21536 21537
imp 21500 21538
imp 21489 21539
imp 21465 21540
imp 21442 21541
all 21542
all 21543
all 21544
+ 6438 1
= 21546 6805
imp 21547 89
all 21548
imp 21549 89
+ 6810 4235
= 17 21551
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
imp 21550 21556
imp 21557 89
imp 21558 89
imp 6803 21559
imp 21560 89
imp 21561 89
imp 466 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
= 3708 0
imp 21571 1446
= 219 3887
imp 21573 89
all 21574
imp 21575 89
= 7 4067
imp 21577 89
all 21578
imp 21579 89
* 3887 359
+ 21581 1
= 21582 4235
imp 21583 89
imp 21580 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
imp 21576 21589
imp 21590 89
imp 21572 21591
imp 21592 89
= 1477 6393
imp 21594 89
all 21595
imp 21596 89
+ 6398 750
= 17 21598
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
imp 21597 21603
imp 21604 89
imp 21605 89
imp 6391 21606
imp 21607 89
imp 21608 89
imp 466 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
+ 4565 4067
= 169 21618
imp 21619 89
all 21620
imp 21621 89
imp 21622 1410
all 21623
all 21624
s 21363
* 21626 5
s 21627
= 358 21628
imp 21629 89
all 21630
imp 21631 89
* 1 21628
+ 21633 127
= 17 21634
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
imp 21632 21639
imp 21640 89
imp 21641 89
imp 21625 21642
imp 21643 89
imp 21644 89
imp 466 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
imp 8930 402
imp 21653 21654
imp 1518 21655
imp 21617 21656
imp 21593 21657
imp 21570 21658
all 21659
all 21660
all 21661
all 21662
= 169 4645
imp 21664 89
all 21665
imp 21666 89
imp 21667 1410
all 21668
all 21669
* 6668 5
s 21671
= 1415 21672
imp 21673 89
all 21674
imp 21675 89
* 1 21672
+ 21677 902
= 17 21678
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
imp 21676 21683
imp 21684 89
imp 21685 89
imp 21670 21686
imp 21687 89
imp 21688 89
imp 466 21689
imp 21690 89
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
= 1457 4368
imp 21698 89
imp 1455 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 1451 21704
imp 21705 89
imp 1447 21706
imp 21707 89
= 1477 6508
imp 21709 89
all 21710
imp 21711 89
+ 6513 750
= 17 21713
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
imp 21712 21718
imp 21719 89
imp 21720 89
imp 6506 21721
imp 21722 89
imp 21723 89
imp 466 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
+ 4645 4235
= 169 21733
imp 21734 89
all 21735
imp 21736 89
imp 21737 1410
all 21738
all 21739
s 21501
* 21741 5
s 21742
= 358 21743
imp 21744 89
all 21745
imp 21746 89
* 1 21743
+ 21748 127
= 17 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 21747 21754
imp 21755 89
imp 21756 89
imp 21740 21757
imp 21758 89
imp 21759 89
imp 466 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
all 21766
imp 21767 89
imp 8956 402
imp 21768 21769
imp 1518 21770
imp 21732 21771
imp 21708 21772
imp 21697 21773
all 21774
all 21775
all 21776
all 21777
all 21778
= 169 4714
imp 21780 89
all 21781
imp 21782 89
imp 21783 1410
all 21784
all 21785
* 6761 5
s 21787
= 1415 21788
imp 21789 89
all 21790
imp 21791 89
* 1 21788
+ 21793 902
= 17 21794
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
imp 21792 21799
imp 21800 89
imp 21801 89
imp 21786 21802
imp 21803 89
imp 21804 89
imp 466 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
= 1457 4474
imp 21814 89
imp 1455 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 1451 21820
imp 21821 89
imp 1447 21822
imp 21823 89
+ 4714 1469
= 169 21825
imp 21826 89
all 21827
imp 21828 89
imp 21829 1410
all 21830
all 21831
+ 4565 935
s 21833
* 21834 5
s 21835
= 358 21836
imp 21837 89
all 21838
imp 21839 89
* 1 21836
+ 21841 127
= 17 21842
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
imp 21840 21847
imp 21848 89
imp 21849 89
imp 21832 21850
imp 21851 89
imp 21852 89
imp 466 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
= 254 4474
imp 21862 89
imp 253 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 301 21868
imp 21869 89
imp 297 21870
imp 21871 89
imp 21872 402
imp 21861 21873
imp 1518 21874
imp 1505 21875
imp 21824 21876
imp 21813 21877
all 21878
all 21879
all 21880
all 21881
all 21882
all 21883
= 1457 4565
imp 21885 89
imp 1455 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 1451 21891
imp 21892 89
imp 1447 21893
imp 21894 89
= 254 4565
imp 21896 89
imp 253 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 301 21902
imp 21903 89
imp 297 21904
imp 21905 89
imp 21906 402
imp 1555 21907
imp 1518 21908
imp 1505 21909
imp 21895 21910
imp 1444 21911
all 21912
all 21913
all 21914
all 21915
all 21916
all 21917
all 21918
spec 1580 2825 3613
spec 21919 2829 21920
spec 21884 1390 21921
spec 21779 1639 21922
spec 21663 1648 21923
spec 21545 902 21924
spec 21417 757 21925
spec 21286 17 21926
spec 21159 5 21927
mp 21032 21928 3613
mp 21008 21929 3613
mp 20994 21930 3613
mp 20970 21931 3613
mp 20959 21932 3613
mp 20923 21933 3613
subst 20912 757 5 21934 3613
mp 20882 20900 21935
mp 1765 21936 3613
refl 750
law 21938
subst 2560 750 1 21937 21939
= 1457 3384
imp 21941 89
imp 1455 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 1451 21947
imp 21948 89
imp 1447 21949
imp 21950 89
= 1415 20934
imp 21952 89
all 21953
imp 21954 89
+ 20939 902
= 17 21956
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
imp 21955 21961
imp 21962 89
imp 21963 89
imp 20931 21964
imp 21965 89
imp 21966 89
imp 466 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
= 2701 21117
imp 21976 89
all 21977
imp 21978 89
+ 21122 935
= 17 21980
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
imp 21979 21985
imp 21986 89
imp 21987 89
imp 21113 21988
imp 21989 89
imp 21990 89
imp 466 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
= 127 359
imp 1689 22000
= 7830 750
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
imp 7829 22006
imp 22007 89
imp 1695 22008
imp 22009 89
imp 22001 22010
imp 22011 89
= 1507 3384
imp 22013 89
imp 394 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 610 22019
imp 22020 89
imp 1506 22021
imp 22022 89
imp 22023 9728
imp 21142 22024
imp 22012 22025
imp 4217 22026
imp 21999 22027
= 5962 21243
imp 22029 89
all 22030
imp 22031 89
+ 21248 1416
= 17 22033
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 22032 22038
imp 22039 89
imp 22040 89
imp 21240 22041
imp 22042 89
imp 22043 89
imp 466 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
all 22050
imp 22051 89
= 9112 3887
imp 22053 89
imp 5999 22054
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
imp 5995 22059
imp 22060 89
imp 9110 22061
imp 22062 89
= 359 750
imp 1689 22064
= 1477 450
imp 22066 89
all 22067
imp 22068 89
+ 1700 750
= 22070 757
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 22069 22075
imp 22076 89
imp 1695 22077
imp 22078 89
imp 22065 22079
imp 22080 89
= 15731 21243
imp 22082 89
all 22083
imp 22084 89
+ 21248 757
= 17 22086
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
imp 22085 22091
imp 22092 89
imp 22093 89
imp 21240 22094
imp 22095 89
imp 22096 89
imp 466 22097
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
= 16433 3708
imp 22106 89
imp 15760 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 2230 22112
imp 22113 89
imp 16431 22114
imp 22115 89
imp 1765 9827
imp 22116 22117
imp 22105 22118
imp 22081 22119
imp 22063 22120
imp 22052 22121
all 22122
= 6119 21373
imp 22124 89
all 22125
imp 22126 89
+ 21378 1469
= 17 22128
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 22127 22133
imp 22134 89
imp 22135 89
imp 21370 22136
imp 22137 89
imp 22138 89
imp 466 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
= 9147 4067
imp 22148 89
imp 6155 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
imp 6151 22154
imp 22155 89
imp 9145 22156
imp 22157 89
= 750 757
imp 1689 22159
= 20871 902
imp 22161 89
all 22162
imp 22163 89
imp 22164 89
imp 20870 22165
imp 22166 89
imp 1695 22167
imp 22168 89
imp 22160 22169
imp 22170 89
= 1589 21373
imp 22172 89
all 22173
imp 22174 89
+ 21378 359
= 17 22176
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
imp 22175 22181
imp 22182 89
imp 22183 89
imp 21370 22184
imp 22185 89
imp 22186 89
imp 466 22187
imp 22188 89
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
= 280 3887
imp 22196 89
imp 278 22197
imp 22198 89
imp 22199 89
all 22200
imp 22201 89
imp 274 22202
imp 22203 89
imp 270 22204
imp 22205 89
imp 1765 9904
imp 22206 22207
imp 22195 22208
imp 22171 22209
imp 22158 22210
imp 22147 22211
all 22212
all 22213
= 5846 21511
imp 22215 89
all 22216
imp 22217 89
+ 21516 1390
= 17 22219
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
imp 22218 22224
imp 22225 89
imp 22226 89
imp 21508 22227
imp 22228 89
imp 22229 89
imp 466 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
= 5825 4235
imp 22239 89
imp 5823 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
imp 5819 22245
imp 22246 89
imp 5815 22247
imp 22248 89
= 112 902
imp 1689 22250
= 1701 935
imp 22252 89
all 22253
imp 22254 89
imp 22255 89
imp 1699 22256
imp 22257 89
imp 1695 22258
imp 22259 89
imp 22251 22260
imp 22261 89
= 1589 21511
imp 22263 89
all 22264
imp 22265 89
+ 21516 359
= 17 22267
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
imp 22266 22272
imp 22273 89
imp 22274 89
imp 21508 22275
imp 22276 89
imp 22277 89
imp 466 22278
imp 22279 89
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 6301 1767
imp 22286 22287
imp 22262 22288
imp 22249 22289
imp 22238 22290
all 22291
all 22292
all 22293
= 5883 21628
imp 22295 89
all 22296
imp 22297 89
+ 21633 1648
= 17 22299
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
imp 22298 22304
imp 22305 89
imp 22306 89
imp 21625 22307
imp 22308 89
imp 22309 89
imp 466 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 5913 1446
* 1469 359
+ 22320 1
= 22321 4368
imp 22322 89
imp 5922 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
imp 5918 22328
imp 22329 89
imp 22319 22330
imp 22331 89
= 1589 21628
imp 22333 89
all 22334
imp 22335 89
+ 21633 359
= 17 22337
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
imp 22336 22342
imp 22343 89
imp 22344 89
imp 21625 22345
imp 22346 89
imp 22347 89
imp 466 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 22356 6430
imp 1712 22357
imp 22332 22358
imp 22318 22359
all 22360
all 22361
all 22362
all 22363
= 1415 21743
imp 22365 89
all 22366
imp 22367 89
+ 21748 902
= 17 22369
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
imp 22368 22374
imp 22375 89
imp 22376 89
imp 21740 22377
imp 22378 89
imp 22379 89
imp 466 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
= 1589 21743
imp 22389 89
all 22390
imp 22391 89
+ 21748 359
= 17 22393
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
imp 22392 22398
imp 22399 89
imp 22400 89
imp 21740 22401
imp 22402 89
imp 22403 89
imp 466 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 22412 6545
imp 1712 22413
imp 21824 22414
imp 22388 22415
all 22416
all 22417
all 22418
all 22419
all 22420
= 1415 21836
imp 22422 89
all 22423
imp 22424 89
+ 21841 902
= 17 22426
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
imp 22425 22431
imp 22432 89
imp 22433 89
imp 21832 22434
imp 22435 89
imp 22436 89
imp 466 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
all 22443
imp 22444 89
= 1589 21836
imp 22446 89
all 22447
imp 22448 89
+ 21841 359
= 17 22450
imp 22451 89
all 22452
imp 22453 89
imp 22454 89
imp 22449 22455
imp 22456 89
imp 22457 89
imp 21832 22458
imp 22459 89
imp 22460 89
imp 466 22461
imp 22462 89
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 6648
imp 1712 22470
imp 21895 22471
imp 22445 22472
all 22473
all 22474
all 22475
all 22476
all 22477
all 22478
spec 22479 1390 3613
spec 22421 359 22480
spec 22364 127 22481
spec 22294 112 22482
spec 22214 17 22483
spec 22123 5 22484
spec 22028 1 22485
mp 21975 22486 3613
mp 21951 22487 3613
mp 1712 22488 3613
mp 20959 22489 3613
mp 20923 22490 3613
mp 1765 22491 3613
subst 3610 1 750 21940 22492
= 935 127
imp 1689 22494
= 6100 359
imp 22496 89
all 22497
imp 22498 89
imp 22499 89
imp 6099 22500
imp 22501 89
imp 1695 22502
imp 22503 89
imp 22495 22504
imp 22505 89
= 1416 359
imp 1689 22507
= 6245 750
imp 22509 89
all 22510
imp 22511 89
imp 22512 89
imp 6244 22513
imp 22514 89
imp 1695 22515
imp 22516 89
imp 22508 22517
imp 22518 89
imp 9198 6302
imp 22519 22520
imp 9281 104
imp 7853 22522
all 22523
= 1051 902
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
imp 952 22529
imp 22530 89
imp 274 22531
imp 22532 89
imp 2538 22533
imp 22534 89
imp 14530 104
imp 22535 22536
all 22537
all 22538
spec 1067 127 3613
spec 22539 450 22540
spec 22524 935 22541
spec 22521 112 22542
imp 1689 6302
= 6245 5
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
imp 6244 22549
imp 22550 89
imp 1695 22551
imp 22552 89
imp 22544 22553
imp 22554 89
= 6081 1639
imp 22556 89
imp 6079 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 6075 22562
imp 22563 89
imp 6071 22564
imp 22565 89
= 6041 16046
imp 22567 89
all 22568
imp 22569 89
+ 16051 2752
= 17 22571
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
imp 22570 22576
imp 22577 89
imp 22578 89
imp 16044 22579
imp 22580 89
imp 22581 89
imp 466 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
= 7966 3384
imp 22591 89
imp 7936 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 7932 22597
imp 22598 89
imp 7964 22599
imp 22600 89
imp 8074 7927
* 2825 2829
+ 22603 1
= 22604 3708
imp 22605 89
imp 8083 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 8079 22611
imp 22612 89
imp 22602 22613
imp 22614 89
= 6186 5769
imp 22616 89
all 22617
imp 22618 89
+ 5774 1639
= 17 22620
imp 22621 89
all 22622
imp 22623 89
imp 22624 89
imp 22619 22625
imp 22626 89
imp 22627 89
imp 5766 22628
imp 22629 89
imp 22630 89
imp 466 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
= 6226 2829
imp 22640 89
imp 6224 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 6220 22646
imp 22647 89
imp 6216 22648
imp 22649 89
= 9815 3708
imp 22651 89
imp 2735 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 2731 22657
imp 22658 89
imp 9814 22659
imp 22660 89
imp 22661 5759
imp 21999 22662
imp 22650 22663
imp 22639 22664
imp 22615 22665
imp 21056 22666
imp 8210 8074
* 2834 2825
+ 22669 1
= 22670 3887
imp 22671 89
imp 8219 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
imp 8215 22677
imp 22678 89
imp 22668 22679
imp 22680 89
= 6319 5964
imp 22682 89
all 22683
imp 22684 89
+ 5969 2829
= 17 22686
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
imp 22685 22691
imp 22692 89
imp 22693 89
imp 5961 22694
imp 22695 89
imp 22696 89
imp 466 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
= 6359 2825
imp 22706 89
imp 6357 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
imp 6353 22712
imp 22713 89
imp 6349 22714
imp 22715 89
= 1390 1
imp 21409 22717
imp 21268 22718
imp 22716 22719
imp 22705 22720
imp 22681 22721
imp 21183 22722
all 22723
imp 8337 8210
* 3384 2834
+ 22726 1
= 22727 4067
imp 22728 89
imp 8346 22729
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 8342 22734
imp 22735 89
imp 22725 22736
imp 22737 89
= 6446 6121
imp 22739 89
all 22740
imp 22741 89
+ 6126 2825
= 17 22743
imp 22744 89
all 22745
imp 22746 89
imp 22747 89
imp 22742 22748
imp 22749 89
imp 22750 89
imp 6118 22751
imp 22752 89
imp 22753 89
imp 466 22754
imp 22755 89
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 6475 268
* 1639 112
+ 22764 1
= 22765 2834
imp 22766 89
imp 6484 22767
imp 22768 89
imp 22769 89
all 22770
imp 22771 89
imp 6480 22772
imp 22773 89
imp 22763 22774
imp 22775 89
imp 21398 21537
imp 22776 22777
imp 22762 22778
imp 22738 22779
imp 21310 22780
all 22781
all 22782
imp 21443 8337
* 3708 3384
+ 22785 1
= 22786 4235
imp 22787 89
imp 21452 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
imp 21448 22793
imp 22794 89
imp 22784 22795
imp 22796 89
imp 21536 21654
imp 22023 22798
imp 21489 22799
imp 22797 22800
imp 21442 22801
all 22802
all 22803
all 22804
= 21582 4368
imp 22806 89
imp 21580 22807
imp 22808 89
imp 22809 89
all 22810
imp 22811 89
imp 21576 22812
imp 22813 89
imp 21572 22814
imp 22815 89
imp 21653 21769
imp 1518 22817
imp 21617 22818
imp 22816 22819
imp 21570 22820
all 22821
all 22822
all 22823
all 22824
imp 21768 21873
imp 1518 22826
imp 21732 22827
imp 21824 22828
imp 21697 22829
all 22830
all 22831
all 22832
all 22833
all 22834
imp 21861 21907
imp 1518 22836
imp 1505 22837
imp 21895 22838
imp 21813 22839
all 22840
all 22841
all 22842
all 22843
all 22844
all 22845
= 1457 4645
imp 22847 89
imp 1455 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 1451 22853
imp 22854 89
imp 1447 22855
imp 22856 89
= 254 4645
imp 22858 89
imp 253 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 301 22864
imp 22865 89
imp 297 22866
imp 22867 89
imp 22868 402
imp 1555 22869
imp 1518 22870
imp 1505 22871
imp 22857 22872
imp 1444 22873
all 22874
all 22875
all 22876
all 22877
all 22878
all 22879
all 22880
spec 1580 2834 3613
spec 22881 2829 22882
spec 22846 1390 22883
spec 22835 1639 22884
spec 22825 2752 22885
spec 22805 1469 22886
spec 22783 1416 22887
spec 22724 359 22888
spec 22667 127 22889
mp 21032 22890 3613
mp 22601 22891 3613
mp 22590 22892 3613
mp 22566 22893 3613
mp 21975 22894 3613
mp 21951 22895 3613
subst 22555 1416 127 22896 3613
mp 22506 22543 22897
mp 1712 22898 3613
subst 6302 112 750 22493 22899
mp 5757 3613 22900
intro 22901
gen 22902
mp 15621 15623 22903
intro 22904
dne 22905
mp 5756 3613 22906
intro 22907
gen 22908
mp 5701 20864 22909
intro 22910
dne 22911
mp 5736 3613 22912
intro 22913
gen 22914
mp 20847 20848 22915
intro 22916
dne 22917
mp 5720 3613 22918
intro 22919
gen 22920
mp 15621 15623 22921
intro 22922
dne 22923
mp 5705 3613 22924
intro 22925
gen 22926
mp 20805 20808 22927
intro 22928
dne 22929
mp 5675 3613 22930
intro 22931
gen 22932
mp 20790 20792 22933
intro 22934
dne 22935
intro 22936
intro 22937
intro 22938
intro 22939
intro 22940
intro 22941
gen 22942
gen 22943
gen 22944
gen 22945
gen 22946
gen 22947
gen 22948
intro 22949
intro 22950
intro 22951
intro 22952
gen 22953
gen 22954
gen 22955
gen 22956
gen 22957
gen 22958
mp 1860 20751 22959
intro 22960
= 11043 935
imp 22962 89
imp 253 22963
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
imp 301 22968
imp 22969 89
imp 20364 22970
imp 22971 89
imp 268 1328
= 11091 1416
imp 22974 89
imp 278 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 274 22980
imp 22981 89
imp 22973 22982
imp 22983 89
= 1070 1416
imp 22985 89
imp 278 22986
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 274 22991
imp 22992 89
imp 1069 22993
imp 22994 89
imp 22995 1766
imp 22984 22996
= 147 1469
imp 22998 89
imp 394 22999
imp 23000 89
imp 23001 89
all 23002
imp 23003 89
imp 610 23004
imp 23005 89
imp 1329 23006
imp 23007 89
= 396 1469
imp 23009 89
imp 394 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
imp 610 23015
imp 23016 89
imp 5721 23017
imp 23018 89
imp 23019 104
imp 23008 23020
all 23021
= 1070 1390
imp 23023 89
imp 278 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 274 23029
imp 23030 89
imp 1069 23031
imp 23032 89
imp 23033 104
imp 1747 23034
all 23035
all 23036
spec 1086 902 3613
spec 23037 5 23038
spec 23022 17 23039
spec 22997 1 23040
imp 191 1328
= 20041 1416
imp 23043 89
imp 336 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 223 23049
imp 23050 89
imp 23042 23051
imp 23052 89
s 9125
+ 23054 1
= 23055 1530
imp 23056 89
all 23057
imp 23058 89
+ 1535 9125
= 17 23060
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 23059 23065
imp 23066 89
imp 23067 89
imp 1526 23068
imp 23069 89
imp 23070 89
imp 466 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
+ 1648 1390
= 169 23080
imp 23081 89
all 23082
imp 23083 89
imp 23084 1410
all 23085
all 23086
+ 1469 1416
s 23088
* 23089 5
s 23090
= 1589 23091
imp 23092 89
all 23093
imp 23094 89
* 1 23091
+ 23096 359
= 17 23097
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 23095 23102
imp 23103 89
imp 23104 89
imp 23087 23105
imp 23106 89
imp 23107 89
imp 466 23108
imp 23109 89
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
all 23114
imp 23115 89
= 380 23091
imp 23117 89
all 23118
imp 23119 89
+ 23096 112
= 17 23121
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
imp 23120 23126
imp 23127 89
imp 23128 89
imp 23087 23129
imp 23130 89
imp 23131 89
imp 466 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
all 23138
imp 23139 89
imp 23140 402
imp 23116 23141
+ 2752 1648
= 169 23143
imp 23144 89
all 23145
imp 23146 89
imp 23147 1410
all 23148
all 23149
s 1519
* 23151 5
s 23152
= 358 23153
imp 23154 89
all 23155
imp 23156 89
* 1 23153
+ 23158 127
= 17 23159
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
imp 23157 23164
imp 23165 89
imp 23166 89
imp 23150 23167
imp 23168 89
imp 23169 89
imp 466 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
= 380 23153
imp 23179 89
all 23180
imp 23181 89
+ 23158 112
= 17 23183
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 23182 23188
imp 23189 89
imp 23190 89
imp 23150 23191
imp 23192 89
imp 23193 89
imp 466 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23202 104
imp 23178 23203
all 23204
imp 8826 1197
imp 23206 89
imp 23207 89
imp 466 23208
imp 23209 89
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23216 104
imp 8837 23217
all 23218
all 23219
+ 757 750
spec 1249 450 3613
spec 23220 23221 23222
spec 23205 5 23223
spec 23142 1289 23224
mp 1555 23225 3613
* 935 112
s 23227
+ 23228 1
= 23229 23091
imp 23230 89
all 23231
imp 23232 89
+ 23096 23227
= 17 23234
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
imp 23233 23239
imp 23240 89
imp 23241 89
imp 23087 23242
imp 23243 89
imp 23244 89
imp 466 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 5667 23253
+ 2752 750
= 169 23255
imp 23256 89
all 23257
imp 23258 89
imp 23259 1410
all 23260
all 23261
* 1416 112
s 23263
+ 23264 1
+ 1390 127
s 23266
* 23267 5
s 23268
= 23265 23269
imp 23270 89
all 23271
imp 23272 89
* 1 23269
+ 23274 23263
= 17 23275
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 23273 23280
imp 23281 89
imp 23282 89
imp 23262 23283
imp 23284 89
imp 23285 89
imp 466 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 2431 23294
all 23295
= 380 3293
imp 23297 89
all 23298
imp 23299 89
+ 3298 112
= 17 23301
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
imp 23300 23306
imp 23307 89
imp 23308 89
imp 3291 23309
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
+ 1639 750
= 169 23321
imp 23322 89
all 23323
imp 23324 89
imp 23325 1410
all 23326
all 23327
+ 1648 127
s 23329
* 23330 5
s 23331
= 1291 23332
imp 23333 89
all 23334
imp 23335 89
* 1 23332
+ 23337 1289
= 17 23338
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
imp 23336 23343
imp 23344 89
imp 23345 89
imp 23328 23346
imp 23347 89
imp 23348 89
imp 466 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
all 23355
imp 23356 89
imp 2431 23357
all 23358
all 23359
imp 23320 23360
imp 1285 1410
all 23362
all 23363
imp 23364 1309
imp 23365 89
imp 23366 89
imp 466 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 2431 23375
all 23376
all 23377
imp 2431 23378
all 23379
spec 1326 450 3613
spec 23380 757 23381
spec 23361 359 23382
mp 1444 23383 3613
spec 23296 750 23384
spec 23254 112 23385
mp 1505 23386 3613
mp 23079 23226 23387
subst 331 5 1289 23388 15444
= 2737 1416
imp 23390 89
imp 2735 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 2731 23396
imp 23397 89
imp 2727 23398
imp 23399 89
= 16942 750
imp 23401 89
imp 15760 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 2230 23407
imp 23408 89
imp 17531 23409
imp 23410 89
* 750 127
= 23412 0
imp 23413 191
= 219 2750
imp 23415 89
all 23416
imp 23417 89
= 7 9125
imp 23419 89
all 23420
imp 23421 89
* 2750 5
+ 23423 1
= 23424 1416
imp 23425 89
imp 23422 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23418 23431
imp 23432 89
imp 23414 23433
imp 23434 89
imp 23411 23435
imp 23400 23436
imp 2230 23437
imp 2731 23438
= 9831 1469
imp 23440 89
imp 5999 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
imp 5995 23446
imp 23447 89
imp 9830 23448
imp 23449 89
* 750 5
+ 23451 1
= 23452 17
imp 23453 89
imp 1455 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 1451 23459
imp 23460 89
imp 16478 23461
imp 23462 89
= 2750 0
imp 23464 191
= 219 9125
imp 23466 89
all 23467
imp 23468 89
= 7 9160
imp 23470 89
all 23471
imp 23472 89
* 9125 5
+ 23474 1
= 23475 1469
imp 23476 89
imp 23473 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23469 23482
imp 23483 89
imp 23465 23484
imp 23485 89
imp 23463 23486
imp 23450 23487
imp 1451 23488
imp 5995 23489
all 23490
= 6157 1390
imp 23492 89
imp 6155 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 6151 23498
imp 23499 89
imp 6147 23500
imp 23501 89
= 3064 0
imp 23503 191
= 219 23227
imp 23505 89
all 23506
imp 23507 89
* 1416 127
= 7 23509
imp 23510 89
all 23511
imp 23512 89
* 23227 5
+ 23514 1
= 23515 1390
imp 23516 89
imp 23513 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 23508 23522
imp 23523 89
imp 23504 23524
imp 23525 89
imp 1351 23526
imp 23502 23527
imp 274 23528
imp 6151 23529
all 23530
all 23531
= 147 1648
imp 23533 89
imp 394 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 610 23539
imp 23540 89
imp 1329 23541
imp 23542 89
= 1364 1648
imp 23544 89
imp 1362 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 1357 23550
imp 23551 89
imp 1353 23552
imp 23553 89
imp 1351 23554
imp 23543 23555
imp 274 23556
imp 610 23557
all 23558
all 23559
all 23560
spec 1383 902 3613
spec 23561 359 23562
spec 23532 112 23563
spec 23491 127 23564
spec 23439 17 23565
imp 23320 223
spec 9005 757 9007
spec 23567 359 23568
mp 1444 23569 3613
mp 1451 23566 23570
imp 5667 223
spec 9005 750 9007
spec 23572 112 23573
mp 1505 23574 3613
mp 610 23571 23575
mp 1468 23576 3613
mp 1518 23577 3613
subst 23053 1289 5 23389 23578
mp 22972 23041 23579
mp 1566 23580 3613
intro 23581
intro 23582
intro 23583
intro 23584
intro 23585
intro 23586
gen 23587
gen 23588
gen 23589
gen 23590
gen 23591
gen 23592
gen 23593
gen 23594
gen 23595
mp 1581 22961 23596
intro 23597
imp 1158 223
all 23599
imp 1386 23600
all 23601
imp 1130 223
all 23603
ind 1386
imp 1920 1131
spec 1133 5 3613
spec 23606 1 23607
mp 1130 23608 3613
subst 1748 1 51 23609 11645
subst 223 51 1 23610 19540
intro 23611
gen 23612
mp 23604 23605 23613
* 1 127
= 5 23615
imp 23616 89
imp 11521 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
imp 3183 23622
imp 1005 1266
all 23624
all 23625
imp 23626 1147
imp 23627 89
imp 23628 89
imp 466 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
= 5 18541
imp 23638 89
imp 17205 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
imp 23637 23644
all 23645
spec 1219 17 3613
spec 23646 5 23647
spec 23623 1 23648
mp 1158 23649 3613
mp 1210 3613 3613
intro 23651
intro 23652
mp 1212 3613 23653
intro 23654
dne 23655
subst 331 5 1209 23656 15444
spec 528 1 3613
spec 527 112 23658
imp 11521 223
spec 23660 1 3613
mp 1208 3613 3613
intro 23662
intro 23663
mp 1212 3613 23664
intro 23665
dne 23666
mp 1208 23661 23667
mp 223 23659 23668
mp 610 23669 3613
subst 223 1209 5 23657 23670
mp 301 3613 23671
intro 23672
gen 23673
mp 1215 23650 23674
intro 23675
dne 23676
intro 23677
gen 23678
intro 23679
gen 23680
mp 23602 23614 23681
intro 23682
gen 23683
mp 1389 23598 23684
intro 23685
mp 1337 3613 3613
intro 23687
intro 23688
mp 1339 3613 23689
intro 23690
dne 23691
mp 610 23692 3613
= 385 0
imp 23694 269
= 219 1358
imp 23696 89
all 23697
imp 23698 89
= 7 1456
imp 23700 89
all 23701
imp 23702 89
* 1358 17
+ 23704 1
= 23705 750
imp 23706 89
imp 23703 23707
imp 23708 89
imp 23709 89
all 23710
imp 23711 89
imp 23699 23712
imp 23713 89
imp 23695 23714
imp 23715 89
= 147 112
imp 23717 89
imp 394 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 610 23723
imp 23724 89
imp 1329 23725
mp 23724 3613 3613
intro 23727
intro 23728
mp 23726 3613 23729
intro 23730
dne 23731
mp 610 23732 3613
= 1358 0
imp 23734 268
= 219 1456
imp 23736 89
all 23737
imp 23738 89
= 7 2736
imp 23740 89
all 23741
imp 23742 89
* 1456 112
+ 23744 1
= 23745 757
imp 23746 89
imp 23743 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
imp 23739 23752
imp 23753 89
imp 23735 23754
imp 23755 89
+ 23451 17
s 23757
+ 23758 1
= 23759 1456
imp 23760 89
all 23761
imp 23762 89
+ 18974 5
+ 23704 23764
= 23765 750
imp 23766 89
imp 23763 23767
imp 23768 89
= 1456 0
imp 23770 1328
= 219 2736
imp 23772 89
all 23773
imp 23774 89
= 7 9111
imp 23776 89
all 23777
imp 23778 89
* 2736 127
+ 23780 1
= 23781 902
imp 23782 89
imp 23779 23783
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 23775 23788
imp 23789 89
imp 23771 23790
imp 23791 89
imp 23749 23792
* 2736 5
+ 23794 1
= 23795 902
imp 23796 89
imp 23779 23797
imp 23798 89
= 2736 0
imp 23800 269
= 219 9111
imp 23802 89
all 23803
imp 23804 89
= 7 9146
imp 23806 89
all 23807
imp 23808 89
* 9111 17
+ 23810 1
= 23811 935
imp 23812 89
imp 23809 23813
imp 23814 89
imp 23815 89
all 23816
imp 23817 89
imp 23805 23818
imp 23819 89
imp 23801 23820
imp 23821 89
imp 23799 23822
all 23823
imp 1559 14553
all 23825
all 23826
spec 295 750 3613
spec 23827 1358 23828
spec 23824 17 23829
spec 23793 23764 23830
* 750 6
+ 23832 1
= 23833 1456
imp 23834 89
all 23835
imp 23836 89
= 23759 23832
imp 23838 89
all 23839
imp 23840 89
* 757 17
+ 23842 112
s 23843
+ 23844 1
* 757 168
= 23845 23846
imp 23847 89
all 23848
imp 23849 89
+ 23846 1
= 23851 5
imp 23852 89
all 23853
imp 23854 89
= 23845 5
imp 23856 89
all 23857
imp 23858 89
imp 23855 23859
imp 23850 23860
+ 19167 127
s 23862
+ 23863 1
= 23864 17
imp 23865 89
all 23866
imp 23867 89
= 23864 5
imp 23869 89
all 23870
imp 23871 89
imp 108 23872
imp 23868 23873
all 23874
* 359 193
s 23764
spec 125 23877 3613
spec 23875 23876 23878
spec 23861 1358 23879
+ 23451 168
+ 23881 1
= 23882 23832
imp 23883 89
all 23884
imp 23885 89
= 23759 23881
imp 23887 89
all 23888
imp 23889 89
+ 23842 231
= 23845 23891
imp 23892 89
all 23893
imp 23894 89
+ 23891 1
= 23896 5
imp 23897 89
all 23898
imp 23899 89
imp 23900 23859
imp 23895 23901
+ 18974 6
spec 23875 23903 23878
spec 23902 23876 23904
= 23877 23903
= 23758 1
imp 23907 23859
spec 110 23877 3613
spec 23908 23903 23909
+ 18541 5
+ 51 23911
= 1 23881
= 23881 1
+ 18541 8672
+ 1088 219
+ 51 9016
= 23916 23917
+ 18529 8
+ 5 18534
= 23919 23920
all 23921
spec 34 18541 3613
spec 23922 51 23923
spec 23918 5 23924
+ 18541 6
+ 1088 168
= 23927 9016
refl 23926
law 23929
subst 23928 6 8672 18234 23930
+ 1 168
= 23881 23932
* 750 1
* 1 750
= 23934 23935
spec 66 359 3613
spec 23936 1 23937
refl 23903
law 23939
subst 23933 18974 18541 23938 23940
subst 23914 23926 23915 23931 23941
subst 23914 23915 23912 23925 23942
subst 23913 23903 23912 23943 23940
+ 23911 51
+ 1088 17
+ 23946 51
= 23947 1
+ 18541 10865
+ 1088 18219
= 23950 9016
refl 23949
law 23952
subst 23951 10865 8672 18218 23953
+ 23946 1
+ 1088 25
= 23955 23956
+ 18529 5
+ 23958 1
= 23959 23919
all 23960
spec 23 18541 3613
spec 23961 5 23962
spec 23957 51 23963
subst 23948 23949 23915 23954 23964
subst 23948 23915 23912 23925 23965
s 23911
= 1 23947
+ 23911 0
s 23969
+ 23946 0
s 23971
= 23972 193
add0 23911
law 23974
refl 23970
law 23976
subst 23973 23969 23911 23975 23977
addS 23911 0
law 23979
subst 23948 23970 23967 23978 23980
refl 23945
law 23982
subst 23968 23945 23967 23981 23983
= 23758 193
= 23757 42
refl 23764
law 23987
subst 23986 18974 18541 23938 23988
refl 23877
law 23990
subst 23985 23764 23911 23989 23991
subst 23907 23967 23945 23984 23992
subst 23907 23945 23912 23966 23993
subst 23907 23912 23903 23944 23994
mp 23906 23910 23995
mp 23890 23905 23996
+ 23451 750
+ 23998 1
= 23999 23832
imp 24000 89
all 24001
imp 24002 89
= 23882 23998
imp 24004 89
all 24005
imp 24006 89
+ 23842 757
= 23896 24008
imp 24009 89
all 24010
imp 24011 89
+ 24008 1
= 24013 5
imp 24014 89
all 24015
imp 24016 89
imp 24017 23900
imp 24012 24018
+ 19167 357
+ 24020 1
= 24021 17
imp 24022 89
all 24023
imp 24024 89
= 24021 5
imp 24026 89
all 24027
imp 24028 89
imp 108 24029
imp 24025 24030
all 24031
+ 18974 359
spec 125 23903 3613
spec 24032 24033 24034
spec 24019 23876 24035
= 23452 23451
imp 24037 89
all 24038
imp 24039 89
+ 23842 1
= 24041 23842
imp 24042 89
all 24043
imp 24044 89
+ 23842 5
= 23896 24046
imp 24047 89
all 24048
imp 24049 89
imp 14420 24050
imp 24045 24051
+ 19167 1
= 24053 19167
imp 24054 89
all 24055
imp 24056 89
+ 19167 17
+ 24058 1
+ 19167 5
= 24059 24060
imp 24061 89
all 24062
imp 24063 89
imp 108 24064
imp 24057 24065
all 24066
* 935 127
+ 24068 1
= 24069 112
imp 24070 89
all 24071
imp 24072 89
+ 24068 17
+ 24074 1
= 24075 135
imp 24076 89
all 24077
imp 24078 89
imp 108 24079
imp 24073 24080
all 24081
all 24082
spec 144 18974 3613
spec 24083 18974 24084
spec 24067 6 24085
spec 24052 359 24086
spec 92 18974 3613
mp 24040 24087 24088
mp 895 24089 3613
mp 24007 24036 24090
= 24033 23876
= 23998 1
imp 24093 24017
spec 110 24033 3613
spec 24094 23876 24095
+ 18541 359
= 1 23832
= 23832 1
* 359 219
* 750 8672
= 24101 1
+ 359 18541
+ 1 750
= 4844 24104
spec 15 359 3613
spec 24105 18541 24106
+ 17026 18974
+ 8707 23451
= 24109 1
+ 359 18974
+ 750 23451
= 24112 4844
refl 24111
law 24114
subst 24113 18974 18541 23938 24115
+ 1 23451
= 24109 24117
spec 53 359 3613
refl 24108
law 24120
subst 24118 17026 359 24119 24121
subst 24110 24111 24103 24116 24122
* 750 219
+ 8707 23934
= 24124 24125
* 757 8
+ 2595 8726
= 24127 24128
all 24129
spec 74 359 3613
spec 24130 51 24131
spec 24126 1 24132
subst 24102 24108 24103 24123 24133
subst 24102 24103 24097 24107 24134
= 23832 23934
refl 23876
law 24137
subst 24136 193 219 10884 24138
subst 24099 24100 24097 24135 24139
subst 24098 23876 24097 24140 24138
= 23998 24104
refl 24033
law 24143
subst 24142 18974 18541 23938 24144
subst 24093 24097 23876 24141 24145
mp 24092 24096 24146
mp 24003 24091 24147
mp 23886 23997 24148
mp 23841 23880 24149
= 4844 750
imp 24151 89
all 24152
imp 24153 89
= 4912 757
imp 24155 89
all 24156
imp 24157 89
= 23851 2595
imp 24159 89
all 24160
imp 24161 89
imp 186 24162
imp 24158 24163
= 10132 902
imp 24165 89
all 24166
imp 24167 89
= 9831 8730
imp 24169 89
all 24170
imp 24171 89
imp 108 24172
imp 24168 24173
all 24174
= 10137 112
imp 24176 89
all 24177
imp 24178 89
= 6157 148
imp 24180 89
all 24181
imp 24182 89
imp 108 24183
imp 24179 24184
all 24185
all 24186
spec 157 359 3613
spec 24187 359 24188
spec 24175 193 24189
spec 24164 127 24190
spec 92 359 3613
mp 24154 24191 24192
mp 394 24193 3613
mp 23837 24150 24194
mp 23763 3613 24195
+ 23744 23757
= 24197 1
* 359 147
+ 24199 5
+ 1289 5
* 750 24201
+ 24202 17
= 24203 1
+ 23934 17
= 24203 24205
refl 24200
law 24207
subst 24206 147 112 3613 24208
subst 24204 24201 750 3613 24209
* 127 359
* 17 24211
+ 5 24212
+ 18541 24213
= 1 24203
+ 18541 24212
+ 24216 5
* 359 750
* 112 24218
+ 1088 24219
+ 24220 17
= 24221 1
+ 24212 5
+ 18541 24223
+ 24219 17
+ 1088 24225
= 24226 9016
+ 24219 1
+ 1 24219
= 24228 24229
spec 15 24212 3613
spec 24230 5 24231
refl 24224
law 24233
subst 24227 24223 24213 24232 24234
+ 24220 1
+ 1088 24228
= 24236 24237
spec 23961 24212 23962
spec 24238 5 24239
subst 24222 24224 24214 24235 24240
= 24203 42
= 24202 1
* 17 127
+ 1 24244
* 359 24245
+ 5 1009
* 750 24247
= 24248 1
* 359 24244
+ 18974 24250
* 750 1009
+ 23451 24252
= 24253 1
+ 18541 24250
+ 1088 24252
= 24256 9016
= 24252 1
* 17 1358
* 112 1456
= 24260 313
spec 23936 127 23937
refl 24259
law 24263
subst 24261 1358 24211 24262 24264
* 20046 127
* 20075 1
* 112 23934
= 24267 24268
* 395 1
* 127 59
= 24270 24271
all 24272
spec 86 17 3613
spec 24273 359 24274
spec 24269 127 24275
* 16432 127
* 18990 359
= 24278 18541
spec 23936 17 23937
refl 24277
law 24281
subst 24279 16432 20046 24280 24282
= 1 24278
* 18990 1
* 750 313
= 24285 24286
* 2595 1
* 757 59
= 24288 24289
all 24290
spec 86 359 3613
spec 24291 17 24292
spec 24287 127 24293
subst 24284 24277 24250 24294 24282
subst 24258 24277 24266 24283 24295
subst 24258 24266 24259 24276 24296
subst 24258 24259 24212 24265 24297
refl 24255
law 24299
subst 24257 24250 24212 24298 24300
+ 1 24252
= 24253 24302
refl 24251
law 24304
subst 24303 18974 18541 23938 24305
subst 24254 24255 24216 24301 24306
* 750 8
+ 23451 23934
= 24308 24309
spec 24130 1 24131
spec 24310 24244 24311
subst 24249 24251 24216 24307 24312
= 24202 23934
= 24201 1
+ 24244 1
+ 1009 1
+ 1 1009
= 24317 24318
spec 15 24244 3613
spec 24319 1 24320
= 24201 13
= 18974 18541
spec 66 127 3613
spec 24323 17 24324
refl 147
law 24326
subst 24322 146 24244 24325 24327
subst 24315 24316 24245 24321 24328
refl 24199
law 24330
subst 24314 147 24245 24329 24331
subst 24243 24246 24216 24313 24332
subst 24242 24199 24216 24333 24208
subst 24204 24217 24214 24241 24334
subst 24215 24200 24214 24335 24208
+ 24212 23911
+ 24219 23946
= 24338 1
+ 24219 9016
= 24340 24237
* 750 757
* 127 24342
+ 24343 8
+ 24343 1
+ 5 24345
= 24344 24346
all 24347
spec 34 24212 3613
spec 24348 18541 24349
spec 24341 5 24350
subst 24339 24224 24214 24235 24351
+ 24212 23764
+ 24219 23757
= 24354 24228
refl 24353
law 24356
subst 24355 23764 23911 23989 24357
+ 1 23757
= 24197 24359
= 23744 1
* 24211 17
* 24218 112
= 24363 1
* 127 20046
* 359 20075
= 24366 1
* 24244 359
* 1009 1
* 112 18974
= 24369 24370
spec 24273 127 24274
spec 24371 359 24372
* 146 359
* 1289 750
= 24375 23935
refl 24374
law 24377
subst 24376 146 24244 24325 24378
= 1 24375
* 1289 1
* 359 313
= 24381 24382
* 23451 1
* 750 59
= 24384 24385
all 24386
spec 86 127 3613
spec 24387 17 24388
spec 24383 359 24389
subst 24380 24374 24365 24390 24378
subst 24367 24374 24368 24379 24391
subst 24367 24368 24212 24373 24392
* 127 16432
* 359 18990
= 24395 18974
refl 24394
law 24397
subst 24396 16432 20046 24280 24398
* 24218 1
* 359 23934
= 24400 24401
spec 24387 359 24388
spec 24402 17 24403
subst 24364 24394 24365 24399 24404
subst 24364 24365 24212 24393 24405
= 23744 1209
refl 23704
law 24408
subst 24407 1358 24211 24262 24409
subst 24361 24362 24212 24406 24410
refl 23765
law 24412
subst 24360 23704 24212 24411 24413
subst 24198 24353 24337 24358 24414
subst 24198 24337 24214 24352 24415
subst 24198 24214 24200 24336 24416
subst 24198 24200 750 24210 24417
mp 23766 24196 24418
intro 24419
mp 23769 23831 24420
intro 24421
mp 23717 3613 3613
intro 24423
intro 24424
mp 23719 3613 24425
intro 24426
dne 24427
mp 23717 24422 24428
intro 24429
mp 394 3613 3613
intro 24431
intro 24432
mp 23719 3613 24433
intro 24434
dne 24435
mp 394 24430 24436
intro 24437
mp 23720 24438 3613
mp 23756 3613 24439
intro 24440
gen 24441
mp 23722 23733 24442
intro 24443
dne 24444
intro 24445
mp 1330 3613 3613
intro 24447
intro 24448
mp 1332 3613 24449
intro 24450
dne 24451
mp 1330 24446 24452
intro 24453
mp 1332 3613 24433
intro 24455
dne 24456
mp 394 24454 24457
intro 24458
mp 1333 24459 3613
mp 23716 3613 24460
intro 24461
gen 24462
mp 1335 23693 24463
intro 24464
dne 24465
intro 24466
intro 24467
intro 24468
intro 24469
gen 24470
gen 24471
gen 24472
gen 24473
gen 24474
mp 1384 23686 24475
intro 24476
+ 902 1001
= 169 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 1266
all 24483
all 24484
+ 750 357
s 24486
* 24487 5
s 24488
= 1291 24489
imp 24490 89
all 24491
imp 24492 89
* 1 24489
+ 24494 1289
= 17 24495
imp 24496 89
all 24497
imp 24498 89
imp 24499 89
imp 24493 24500
imp 24501 89
imp 24502 89
imp 24485 24503
imp 24504 89
imp 24505 89
imp 466 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 23637 24514
all 24515
imp 1322 24516
all 24517
+ 757 0
= 169 24519
imp 24520 89
all 24521
imp 24522 89
imp 24523 1178
all 24524
all 24525
s 385
+ 24527 1
s 15392
* 24529 5
s 24530
= 24528 24531
imp 24532 89
all 24533
imp 24534 89
* 1 24531
+ 24536 385
= 17 24537
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
imp 24535 24542
imp 24543 89
imp 24544 89
imp 24526 24545
imp 24546 89
imp 24547 89
imp 466 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24553 89
all 24554
imp 24555 89
imp 19672 24556
all 24557
ind 1322
+ 902 0
= 169 24560
imp 24561 89
all 24562
imp 24563 89
imp 24564 1266
all 24565
all 24566
+ 750 0
s 24568
* 24569 5
s 24570
= 380 24571
imp 24572 89
all 24573
imp 24574 89
* 1 24571
+ 24576 112
= 17 24577
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
imp 24575 24582
imp 24583 89
imp 24584 89
imp 24567 24585
imp 24586 89
imp 24587 89
imp 466 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
= 1 69
= 70 17
imp 17477 1131
spec 1133 112 3613
spec 24599 1 24600
mp 19672 24601 3613
subst 1748 1 51 24602 11645
spec 53 5 3613
subst 24598 51 1 24603 24604
refl 59
law 24606
subst 24597 59 5 24605 24607
imp 749 1266
all 24609
all 24610
= 1589 17499
imp 24612 89
all 24613
imp 24614 89
+ 17504 359
= 17 24616
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
imp 24615 24621
imp 24622 89
imp 24623 89
imp 24611 24624
imp 24625 89
imp 24626 89
imp 466 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
imp 24632 89
all 24633
imp 24634 89
= 1 10499
add0 17
law 24637
refl 18222
law 24639
subst 24636 18222 17 24638 24640
subst 24635 17 18222 24641 3613
subst 24596 5 59 24608 24642
intro 24643
gen 24644
mp 24558 24559 24645
imp 3152 2265
all 24647
all 24648
imp 24649 3172
imp 24650 89
imp 24651 89
imp 466 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
= 5 23935
imp 24661 89
imp 18612 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 24660 24667
imp 1005 11476
all 24669
all 24670
imp 24671 1147
imp 24672 89
imp 24673 89
imp 466 24674
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
= 5 8681
imp 24683 89
imp 18909 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 24682 24689
all 24690
spec 1219 127 3613
spec 24691 5 24692
spec 24668 1 24693
mp 23637 24694 3613
+ 935 3148
= 169 24696
imp 24697 89
all 24698
imp 24699 89
imp 24700 2265
all 24701
all 24702
s 23412
+ 24704 1
+ 757 360
s 24706
* 24707 5
s 24708
= 24705 24709
imp 24710 89
all 24711
imp 24712 89
* 1 24709
+ 24714 23412
= 17 24715
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
imp 24713 24720
imp 24721 89
imp 24722 89
imp 24703 24723
imp 24724 89
imp 24725 89
imp 466 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24731 89
all 24732
imp 24733 89
+ 1416 1414
= 169 24735
imp 24736 89
all 24737
imp 24738 89
imp 24739 11476
all 24740
all 24741
s 24478
* 24743 5
s 24744
= 380 24745
imp 24746 89
all 24747
imp 24748 89
* 1 24745
+ 24750 112
= 17 24751
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
imp 24749 24756
imp 24757 89
imp 24758 89
imp 24742 24759
imp 24760 89
imp 24761 89
imp 466 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
all 24768
imp 24769 89
* 313 359
* 395 750
= 24772 1
* 112 18541
* 127 1088
= 24775 9965
subst 331 5 18541 3613 15444
refl 24774
law 24778
subst 24776 18541 5 24777 24779
* 1 1009
= 1 24775
= 24775 1
* 1209 359
* 1969 1
* 5 9965
= 24785 24786
spec 86 1 3613
spec 85 112 24788
spec 24787 359 24789
= 24772 23935
= 9965 23615
spec 66 112 3613
spec 24792 1 24793
refl 24771
law 24795
subst 24791 313 1209 24794 24796
= 1 24772
* 16941 1
* 359 59
= 24799 24800
all 24801
spec 86 112 3613
spec 24802 1 24803
spec 24272 359 24804
subst 24798 24771 24774 24805 24796
subst 24783 24771 24784 24797 24806
subst 24783 24784 24781 24790 24807
subst 24782 24774 24781 24808 24779
subst 24773 24784 24781 24790 24797
subst 24773 24781 24774 24809 24810
subst 24773 24774 148 24780 24811
imp 749 11476
all 24813
all 24814
* 2765 935
s 24816
+ 24817 1
= 24818 17499
imp 24819 89
all 24820
imp 24821 89
+ 17504 24816
= 17 24823
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 24822 24828
imp 24829 89
imp 24830 89
imp 24815 24831
imp 24832 89
imp 24833 89
imp 466 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
+ 127 168
= 18284 1
+ 17 127
+ 51 24845
+ 359 231
= 1 24847
= 24847 1
+ 127 18192
+ 359 10456
= 24851 1
+ 51 133
+ 51 18283
= 24854 219
+ 1 359
= 2244 24856
spec 15 127 3613
spec 24857 17 24858
refl 24853
law 24860
subst 24855 133 24845 24859 24861
+ 359 219
+ 51 2244
= 24863 24864
+ 750 8
+ 5 4844
= 24866 24867
all 24868
spec 34 127 3613
spec 24869 51 24870
spec 24865 17 24871
subst 24852 24853 24846 24862 24872
= 24847 2244
= 231 1
spec 18196 51 18197
= 1 10491
= 10491 1
= 10500 193
refl 18223
law 24880
subst 24879 18222 17 24638 24881
addS 17 0
law 24883
subst 24878 18223 168 24882 24884
refl 18219
law 24886
subst 24877 18219 168 24885 24887
subst 24875 18219 18192 24876 24888
refl 24843
law 24890
subst 24874 168 18192 24889 24891
subst 24849 24850 24846 24873 24892
subst 24848 24843 24846 24893 24891
+ 24845 51
+ 112 359
+ 24896 51
= 24897 1
+ 17 10459
+ 112 219
+ 51 113
= 24900 24901
+ 127 8
= 24903 10570
all 24904
spec 34 17 3613
spec 24905 51 24906
spec 24902 127 24907
+ 17 10496
+ 359 51
+ 112 24910
= 24911 113
spec 24857 51 24858
refl 24909
law 24914
subst 24912 10496 10459 24913 24915
+ 24896 1
+ 112 2244
= 24917 24918
+ 11253 1
= 24920 24903
all 24921
spec 23 17 3613
spec 24922 127 24923
spec 24919 51 24924
subst 24898 24909 24899 24916 24925
subst 24898 24899 24846 24908 24926
s 24845
= 1 24897
+ 24845 0
s 24930
+ 24896 0
s 24932
= 24933 193
add0 24845
law 24935
refl 24931
law 24937
subst 24934 24930 24845 24936 24938
addS 24845 0
law 24940
subst 24898 24931 24928 24939 24941
refl 24895
law 24943
subst 24929 24895 24928 24942 24944
= 18284 193
refl 2351
law 24947
subst 24946 133 24845 24859 24948
subst 24844 24928 24895 24945 24949
subst 24844 24895 24846 24927 24950
subst 24844 24846 24843 24894 24951
+ 935 757
= 169 24953
imp 24954 89
all 24955
imp 24956 89
imp 24957 2265
all 24958
all 24959
+ 757 359
s 24961
* 24962 5
s 24963
= 18992 24964
imp 24965 89
all 24966
imp 24967 89
* 1 24964
+ 24969 18990
= 17 24970
imp 24971 89
all 24972
imp 24973 89
imp 24974 89
imp 24968 24975
imp 24976 89
imp 24977 89
imp 24960 24978
imp 24979 89
imp 24980 89
imp 466 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
all 24987
imp 24988 89
+ 1416 902
= 169 24990
imp 24991 89
all 24992
imp 24993 89
imp 24994 11476
all 24995
all 24996
s 1281
* 24998 5
s 24999
= 380 25000
imp 25001 89
all 25002
imp 25003 89
* 1 25000
+ 25005 112
= 17 25006
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
imp 25004 25011
imp 25012 89
imp 25013 89
imp 24997 25014
imp 25015 89
imp 25016 89
imp 466 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
s 24990
= 169 25026
imp 25027 89
all 25028
imp 25029 89
imp 25030 11476
all 25031
all 25032
s 24998
* 25034 5
s 25035
= 18708 25036
imp 25037 89
all 25038
imp 25039 89
* 1 25036
+ 25041 18706
= 17 25042
imp 25043 89
all 25044
imp 25045 89
imp 25046 89
imp 25040 25047
imp 25048 89
imp 25049 89
imp 25033 25050
imp 25051 89
imp 25052 89
imp 466 25053
imp 25054 89
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
imp 25025 25061
spec 18765 133 18766
spec 25062 313 25063
= 19128 25000
imp 25065 89
all 25066
imp 25067 89
+ 25005 3067
= 17 25069
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 25068 25074
imp 25075 89
imp 25076 89
imp 24997 25077
imp 25078 89
imp 25079 89
imp 466 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
imp 18612 25088
spec 25089 1 3613
mp 17205 25090 3613
mp 24989 25064 25091
subst 24842 2351 24843 24952 25092
subst 24770 24771 148 24812 25093
intro 25094
mp 23638 3613 3613
intro 25096
intro 25097
mp 23640 3613 25098
intro 25099
dne 25100
mp 23638 25095 25101
intro 25102
mp 17205 3613 3613
intro 25104
intro 25105
mp 23640 3613 25106
intro 25107
dne 25108
mp 17205 25103 25109
intro 25110
mp 23641 25111 3613
mp 24734 3613 25112
intro 25113
gen 25114
mp 23643 24695 25115
intro 25116
dne 25117
intro 25118
gen 25119
intro 25120
gen 25121
mp 24518 24646 25122
intro 25123
gen 25124
gen 25125
gen 25126
mp 1327 24477 25127
intro 25128
= 358 3158
imp 25130 89
all 25131
imp 25132 89
+ 3163 127
= 17 25134
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 25133 25139
imp 25140 89
imp 25141 89
imp 3155 25142
imp 25143 89
imp 25144 89
imp 466 25145
imp 25146 89
imp 25147 89
all 25148
imp 25149 89
imp 25150 89
all 25151
imp 25152 89
imp 3183 104
imp 25153 25154
all 25155
all 25156
imp 1248 25157
all 25158
= 358 453
imp 25160 89
all 25161
imp 25162 89
+ 458 127
= 17 25164
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
imp 25163 25169
imp 25170 89
imp 25171 89
imp 1909 25172
imp 25173 89
imp 25174 89
imp 466 25175
imp 25176 89
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
all 25181
imp 25182 89
imp 1920 104
imp 25183 25184
all 25185
all 25186
ind 1248
imp 19672 1131
spec 1133 17 3613
spec 25189 1 25190
mp 1920 25191 3613
subst 1748 1 51 25192 11645
spec 25189 5 25190
mp 25183 25194 3613
subst 402 51 1 25193 25195
intro 25196
intro 25197
gen 25198
gen 25199
mp 25187 25188 25200
= 17 23615
imp 25202 89
imp 11521 25203
imp 25204 89
imp 25205 89
all 25206
imp 18815 15600
imp 25208 89
imp 25209 89
imp 466 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 25215 89
all 25216
imp 25217 89
imp 25218 23639
imp 25219 89
imp 25220 89
all 25221
imp 25222 89
imp 11396 25223
imp 11566 1147
imp 25225 89
imp 25226 89
imp 466 25227
imp 25228 89
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 11501 24662
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
imp 25235 25240
all 25241
spec 1219 112 3613
spec 25242 17 25243
spec 25224 5 25244
mp 25153 25245 3613
= 17 18541
imp 25247 89
imp 25218 25248
imp 25249 89
imp 25250 89
all 25251
imp 18849 16675
imp 25253 89
imp 25254 89
imp 466 25255
imp 25256 89
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
all 25261
imp 25262 89
imp 25263 24662
imp 25264 89
imp 25265 89
all 25266
imp 25267 89
imp 11457 25268
spec 24691 112 24692
spec 25269 5 25270
mp 11372 25271 3613
* 17 750
= 25273 1
mp 25247 3613 3613
intro 25275
intro 25276
mp 25249 3613 25277
intro 25278
dne 25279
refl 17
law 25281
subst 311 17 18541 25280 25282
= 25273 23935
imp 18815 17696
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
= 1589 16405
imp 25296 89
all 25297
imp 25298 89
+ 16410 359
= 17 25300
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
imp 25299 25305
imp 25306 89
imp 25307 89
imp 18849 25308
imp 25309 89
imp 25310 89
imp 466 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 25263 402
imp 25319 25320
imp 19235 104
imp 18895 25322
all 25323
spec 25324 5 3613
spec 25321 1 25325
= 112 486
imp 25327 89
imp 25295 25328
mp 25295 3613 3613
intro 25330
intro 25331
mp 25329 3613 25332
intro 25333
dne 25334
mp 25295 25326 25335
mp 25218 3613 3613
intro 25337
intro 25338
mp 25249 3613 25339
intro 25340
dne 25341
mp 25218 25336 25342
refl 486
law 25344
subst 25284 5 1 25343 25345
subst 25274 18541 17 25283 25346
mp 25327 3613 3613
intro 25348
intro 25349
mp 25329 3613 25350
intro 25351
dne 25352
subst 3610 486 17 25347 25353
mp 14455 3613 25354
intro 25355
gen 25356
mp 25252 25272 25357
intro 25358
dne 25359
mp 37 3613 25360
intro 25361
gen 25362
mp 25207 25246 25363
intro 25364
dne 25365
intro 25366
intro 25367
gen 25368
gen 25369
intro 25370
gen 25371
mp 25159 25201 25372
gen 25373
mp 1250 25129 25374
intro 25375
imp 25207 89
= 112 18541
imp 25378 89
imp 25218 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
* 360 17
s 25385
= 7 25386
imp 25387 89
all 25388
imp 25389 89
* 1 25386
+ 25391 5
= 112 25392
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
imp 25390 25397
imp 25398 89
imp 25399 89
all 25400
= 359 478
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 476 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
all 25411
spec 589 5 3613
spec 25412 1 25413
spec 587 112 25414
= 127 23935
imp 25416 89
imp 25263 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
spec 25420 1 3613
= 127 459
imp 25424 89
all 25425
imp 25426 89
imp 25427 89
imp 457 25428
imp 25429 89
= 750 478
imp 25431 89
all 25432
imp 25433 89
imp 25434 89
imp 476 25435
imp 25436 89
= 750 1258
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
imp 1257 25442
imp 25443 89
imp 25437 25444
imp 1585 25445
all 25446
all 25447
= 169 1591
imp 25449 89
all 25450
imp 25451 89
+ 1596 17
= 127 25453
imp 25454 89
all 25455
imp 25456 89
imp 25457 89
imp 25452 25458
imp 25459 89
imp 25460 89
imp 25448 25461
imp 25462 89
imp 25463 89
imp 25430 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
spec 25216 17 3613
= 451 14682
imp 25471 89
all 25472
imp 25473 89
* 1 14682
+ 25475 51
= 112 25476
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
imp 25474 25481
imp 25482 89
* 489 127
s 25484
= 1165 25485
imp 25486 89
all 25487
imp 25488 89
* 1 25485
+ 25490 1163
= 359 25491
imp 25492 89
all 25493
imp 25494 89
imp 25495 89
imp 25489 25496
imp 25497 89
imp 959 25498
imp 1162 25499
all 25500
all 25501
imp 25502 25400
imp 25503 89
imp 25504 89
imp 25483 25505
imp 25506 89
spec 25467 5 3613
mp 25483 3613 3613
= 380 1414
imp 25510 89
all 25511
imp 25512 89
= 7 630
imp 25514 89
all 25515
imp 25516 89
* 1 630
+ 25518 5
= 750 25519
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
imp 25517 25524
imp 25525 89
* 2096 359
s 25527
= 1253 25528
imp 25529 89
all 25530
imp 25531 89
* 1 25528
+ 25533 1251
= 750 25534
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
imp 25532 25539
imp 25540 89
imp 25526 25541
imp 25513 25542
* 489 750
s 25544
= 2252 25545
imp 25546 89
all 25547
imp 25548 89
* 1 25545
+ 25550 2250
= 757 25551
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
imp 25549 25556
imp 25557 89
imp 766 25558
imp 11402 25559
all 25560
spec 25561 5 3613
spec 25543 1 25562
= 4912 3148
imp 25564 89
all 25565
imp 25566 89
= 380 902
imp 25568 89
all 25569
imp 25570 89
= 10132 5
imp 25572 89
all 25573
imp 25574 89
imp 25575 14420
imp 25571 25576
= 358 17
imp 25578 89
all 25579
imp 25580 89
imp 108 2325
imp 25581 25582
all 25583
spec 125 6 3613
spec 25584 750 25585
spec 25577 1001 25586
mp 1162 25587 3613
spec 102 750 3613
mp 25567 25588 25589
mp 3152 25563 25590
mp 959 25591 3613
intro 25592
intro 25593
gen 25594
gen 25595
mp 25502 3613 25596
mp 25399 25597 3613
intro 25598
mp 25504 25509 25599
intro 25600
mp 25507 25508 25601
intro 25602
mp 25469 25470 25603
intro 25604
mp 25218 3613 25605
* 3156 17
s 25607
= 1090 25608
imp 25609 89
all 25610
imp 25611 89
* 1 25608
+ 25613 1088
= 112 25614
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
imp 25612 25619
imp 25620 89
= 358 25608
imp 25622 89
all 25623
imp 25624 89
+ 25613 127
= 112 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 25625 25631
imp 25632 89
* 11345 112
s 25634
= 1589 25635
imp 25636 89
all 25637
imp 25638 89
* 1 25635
+ 25640 359
= 127 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
imp 25639 25646
imp 25647 89
= 7 25635
imp 25649 89
all 25650
imp 25651 89
+ 25640 5
= 127 25653
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
imp 25652 25658
imp 25659 89
imp 25660 3610
imp 25648 25661
* 11406 127
s 25663
= 169 25664
imp 25665 89
all 25666
imp 25667 89
* 1 25664
+ 25669 17
= 359 25670
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
imp 25668 25675
imp 25676 89
= 7 25664
imp 25678 89
all 25679
imp 25680 89
+ 25669 5
= 359 25682
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 25681 25687
imp 25688 89
imp 25689 104
imp 25677 25690
all 25691
= 169 630
imp 25693 89
all 25694
imp 25695 89
+ 25518 17
= 750 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
imp 25696 25702
imp 25703 89
imp 25526 104
imp 25704 25705
all 25706
all 25707
= 757 704
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
imp 702 25713
imp 25714 89
= 757 830
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
imp 829 25720
imp 25721 89
imp 25722 104
imp 25715 25723
all 25724
all 25725
all 25726
spec 843 17 3613
spec 25727 5 25728
spec 25708 357 25729
spec 25692 112 25730
spec 25662 18541 25731
mp 25633 25732 3613
= 1477 1001
imp 25734 89
all 25735
imp 25736 89
* 1001 112
s 25738
= 7 25739
imp 25740 89
all 25741
imp 25742 89
* 1 25739
+ 25744 5
= 127 25745
imp 25746 89
all 25747
imp 25748 89
imp 25749 89
imp 25743 25750
imp 25751 89
= 972 25635
imp 25753 89
all 25754
imp 25755 89
+ 25640 970
= 127 25757
imp 25758 89
all 25759
imp 25760 89
imp 25761 89
imp 25756 25762
imp 25763 89
imp 25752 25764
imp 25737 25765
imp 3152 25499
all 25767
spec 25768 127 3613
spec 25766 1 25769
spec 92 357 3613
mp 16703 25770 25771
mp 25399 25772 3613
mp 25621 25733 25773
mp 25378 25606 25774
intro 25775
mp 25381 25423 25776
intro 25777
mp 25422 3613 25778
intro 25779
gen 25780
mp 25401 25415 25781
intro 25782
dne 25783
intro 25784
mp 1146 3613 3613
intro 25786
intro 25787
mp 1148 3613 25788
intro 25789
dne 25790
mp 1146 25785 25791
intro 25792
mp 1008 3613 3613
intro 25794
intro 25795
mp 1148 3613 25796
intro 25797
dne 25798
mp 1008 25793 25799
intro 25800
mp 1149 3613 3613
intro 25802
intro 25803
mp 1151 3613 25804
intro 25805
dne 25806
mp 1149 25801 25807
intro 25808
mp 466 3613 3613
intro 25810
intro 25811
mp 1151 3613 25812
intro 25813
dne 25814
mp 466 25809 25815
intro 25816
mp 1152 25817 3613
mp 25384 3613 25818
intro 25819
gen 25820
mp 1154 3613 25821
intro 25822
dne 25823
mp 25377 3613 25824
intro 25825
gen 25826
mp 1157 3613 25827
intro 25828
dne 25829
intro 25830
gen 25831
gen 25832
gen 25833
mp 1220 25376 25834
intro 25835
= 358 14682
imp 25837 89
all 25838
imp 25839 89
+ 25475 127
= 112 25841
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 25840 25846
imp 25847 89
= 7 14682
imp 25849 89
all 25850
imp 25851 89
+ 25475 5
= 112 25853
imp 25854 89
all 25855
imp 25856 89
imp 25857 89
imp 25852 25858
imp 25859 89
imp 25860 1766
imp 25848 25861
= 169 14625
imp 25863 89
all 25864
imp 25865 89
* 1 14625
+ 25867 17
= 127 25868
imp 25869 89
all 25870
imp 25871 89
imp 25872 89
imp 25866 25873
imp 25874 89
= 7 14625
imp 25876 89
all 25877
imp 25878 89
+ 25867 5
= 127 25880
imp 25881 89
all 25882
imp 25883 89
imp 25884 89
imp 25879 25885
imp 25886 89
imp 25887 104
imp 25875 25888
all 25889
= 750 704
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
imp 702 25895
imp 25896 89
= 750 830
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 829 25902
imp 25903 89
imp 25904 104
imp 25897 25905
all 25906
all 25907
all 25908
spec 843 5 3613
spec 25909 1 25910
spec 841 0 25911
spec 25890 17 25912
spec 25862 51 25913
mp 1118 25914 3613
mp 466 25915 3613
intro 25916
mp 1118 3613 3613
intro 25918
intro 25919
mp 1120 3613 25920
intro 25921
dne 25922
mp 1118 25917 25923
intro 25924
mp 1106 3613 3613
intro 25926
intro 25927
mp 1120 3613 25928
intro 25929
dne 25930
mp 1106 25925 25931
intro 25932
mp 1121 3613 3613
intro 25934
intro 25935
mp 1123 3613 25936
intro 25937
dne 25938
mp 1121 25933 25939
intro 25940
mp 1123 3613 25812
intro 25942
dne 25943
mp 466 25941 25944
intro 25945
mp 1124 25946 3613
mp 2540 3613 25947
intro 25948
gen 25949
mp 1126 3613 25950
intro 25951
dne 25952
mp 2606 3613 25953
intro 25954
gen 25955
mp 1129 3613 25956
intro 25957
dne 25958
intro 25959
gen 25960
gen 25961
mp 1134 25836 25962
intro 25963
mp 288 3613 3613
intro 25965
intro 25966
mp 290 3613 25967
intro 25968
dne 25969
mp 274 25970 11706
mp 610 23692 11756
imp 14455 187
+ 385 5
= 25974 359
imp 25975 89
imp 749 25976
imp 25977 89
= 380 750
imp 25979 89
all 25980
imp 25981 89
+ 1358 17
= 25983 750
imp 25984 89
imp 25982 25985
imp 25986 89
= 17890 750
imp 25988 89
imp 15760 25989
imp 25990 89
imp 14475 403
imp 25992 89
imp 25991 25993
imp 25987 25994
= 358 757
imp 25996 89
all 25997
imp 25998 89
+ 1456 112
= 26000 757
imp 26001 89
imp 25999 26002
imp 26003 89
= 23452 757
imp 26005 89
imp 1455 26006
imp 26007 89
= 359 5
imp 1766 89
imp 26009 26010
imp 26011 89
imp 26008 26012
imp 26004 26013
all 26014
+ 2736 17
= 26016 902
imp 26017 89
imp 25571 26018
imp 26019 89
= 9815 902
imp 26021 89
imp 2735 26022
imp 26023 89
imp 20865 403
imp 26025 89
imp 26024 26026
imp 26020 26027
all 26028
all 26029
= 380 935
imp 26031 89
all 26032
imp 26033 89
= 24058 935
imp 26035 89
imp 26034 26036
imp 26037 89
= 8877 935
imp 26039 89
imp 5999 26040
imp 26041 89
imp 26042 405
imp 26038 26043
all 26044
all 26045
all 26046
= 386 1416
imp 26048 89
imp 384 26049
imp 26050 89
= 396 1416
imp 26052 89
imp 394 26053
imp 26054 89
imp 26055 405
imp 26051 26056
all 26057
all 26058
all 26059
all 26060
spec 412 359 3613
spec 26061 127 26062
spec 26047 112 26063
spec 26030 5 26064
spec 26015 17 26065
spec 25995 1 26066
mp 25978 26067 3613
mp 1333 26068 3613
mp 14455 3613 3613
intro 26070
intro 26071
mp 25973 26069 26072
intro 26073
dne 26074
intro 26075
mp 1330 26076 24452
intro 26077
mp 394 26078 24457
intro 26079
mp 1333 26080 3613
mp 14455 3613 26081
intro 26082
gen 26083
mp 1335 25972 26084
intro 26085
dne 26086
intro 26087
mp 281 3613 3613
intro 26089
intro 26090
mp 283 3613 26091
intro 26092
dne 26093
mp 281 26088 26094
intro 26095
mp 278 3613 3613
intro 26097
intro 26098
mp 283 3613 26099
intro 26100
dne 26101
mp 278 26096 26102
intro 26103
mp 284 26104 3613
mp 37 3613 26105
intro 26106
gen 26107
mp 286 25971 26108
intro 26109
dne 26110
mp 104 3613 26111
intro 26112
mp 1069 3613 3613
intro 26114
intro 26115
mp 1080 3613 26116
intro 26117
dne 26118
mp 268 26119 3613
subst 1748 1 0 26120 11645
mp 270 3613 3613
intro 26122
intro 26123
mp 290 3613 26124
intro 26125
dne 26126
mp 268 26127 3613
subst 402 0 1 26121 26128
mp 104 3613 26129
intro 26130
mp 11609 26113 26131
intro 26132
dne 26133
intro 26134
intro 26135
gen 26136
gen 26137
gen 26138
gen 26139
mp 1087 25964 26140
intro 26141
= 380 127
imp 26143 89
all 26144
imp 26145 89
imp 26146 1053
imp 26147 89
= 16284 359
imp 26149 89
all 26150
imp 26151 89
imp 26152 89
imp 16283 26153
imp 26154 89
imp 384 26150
imp 26156 89
imp 14455 89
imp 104 26158
= 358 359
imp 26160 89
all 26161
imp 26162 89
+ 395 112
= 26164 359
imp 26165 89
imp 26163 26166
imp 26167 89
= 1589 750
imp 26169 89
all 26170
imp 26171 89
+ 16432 127
= 26173 750
imp 26174 89
imp 26172 26175
imp 26176 89
imp 3610 89
imp 37 26178
imp 26179 89
imp 23404 26180
imp 26177 26181
= 1477 757
imp 26183 89
all 26184
imp 26185 89
+ 18990 359
= 26187 757
imp 26188 89
imp 26186 26189
imp 26190 89
imp 9827 89
imp 401 26192
imp 26193 89
imp 26008 26194
imp 26191 26195
all 26196
+ 2765 17
= 26198 902
imp 26199 89
imp 25571 26200
imp 26201 89
imp 5675 403
imp 26203 89
imp 26024 26204
imp 26202 26205
all 26206
all 26207
spec 26047 5 26063
spec 26208 112 26209
spec 26197 1 26210
spec 26182 17 26211
mp 26168 26212 3613
mp 26157 26213 3613
mp 26159 26214 26072
intro 26215
dne 26216
intro 26217
mp 384 3613 3613
mp 26149 26219 3613
intro 26220
mp 26157 26218 26221
mp 14455 3613 26222
intro 26223
gen 26224
mp 26151 3613 26225
intro 26226
dne 26227
intro 26228
mp 26152 3613 3613
intro 26230
intro 26231
mp 26154 3613 26232
intro 26233
dne 26234
mp 26152 26229 26235
intro 26236
mp 16283 3613 3613
intro 26238
intro 26239
mp 26154 3613 26240
intro 26241
dne 26242
mp 16283 26237 26243
intro 26244
imp 1328 2548
imp 610 26155
imp 26247 89
imp 26246 26248
mp 26247 3613 3613
intro 26250
intro 26251
mp 26249 3613 26252
intro 26253
dne 26254
mp 610 26255 11756
mp 26155 26245 26256
intro 26257
mp 26146 3613 3613
mp 1052 26259 3613
intro 26260
mp 26148 26258 26261
mp 37 3613 26262
intro 26263
gen 26264
mp 1054 3613 26265
intro 26266
dne 26267
intro 26268
mp 1055 3613 3613
intro 26270
intro 26271
mp 1057 3613 26272
intro 26273
dne 26274
mp 1055 26269 26275
intro 26276
mp 952 3613 3613
intro 26278
intro 26279
mp 1057 3613 26280
intro 26281
dne 26282
mp 952 26277 26283
intro 26284
mp 1059 3613 3613
intro 26286
intro 26287
mp 1061 3613 26288
intro 26289
dne 26290
mp 274 26291 11706
mp 1058 26285 26292
mp 104 3613 26293
intro 26294
mp 312 3613 3613
intro 26296
intro 26297
mp 324 3613 26298
intro 26299
dne 26300
mp 268 26301 3613
subst 1748 1 112 26302 11645
mp 1050 3613 3613
intro 26304
intro 26305
mp 1061 3613 26306
intro 26307
dne 26308
mp 268 26309 3613
subst 402 112 1 26303 26310
mp 104 3613 26311
intro 26312
mp 11609 26295 26313
intro 26314
dne 26315
intro 26316
intro 26317
gen 26318
gen 26319
gen 26320
gen 26321
mp 1068 26142 26322
intro 26323
imp 1158 89
all 26325
imp 26326 89
imp 1046 26327
all 26328
imp 1130 89
all 26330
imp 26331 89
ind 1046
spec 26330 51 3613
mp 520 26334 20746
intro 26335
mp 26332 26333 26336
imp 3183 89
all 26338
imp 26339 89
spec 26338 11262 3613
= 20077 3158
imp 26342 89
all 26343
imp 26344 89
+ 3163 20075
= 17 26346
imp 26347 89
all 26348
imp 26349 89
imp 26350 89
imp 26345 26351
imp 26352 89
imp 26353 89
imp 3155 26354
imp 26355 89
imp 26356 89
imp 466 26357
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
all 26363
imp 26364 89
imp 1208 26365
= 11524 1014
imp 26367 89
all 26368
imp 26369 89
+ 1019 11522
= 17 26371
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
imp 26370 26376
imp 26377 89
imp 26378 89
imp 23626 26379
imp 26380 89
imp 26381 89
imp 466 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
imp 26387 89
all 26388
imp 26389 89
imp 1280 26390
all 26391
spec 1042 17 3613
spec 26392 5 26393
spec 26366 1 26394
mp 1000 26395 3613
mp 1039 26341 26396
intro 26397
mp 26340 3613 26398
intro 26399
gen 26400
mp 1045 3613 26401
intro 26402
dne 26403
intro 26404
gen 26405
mp 26329 26337 26406
gen 26407
mp 1048 26324 26408
intro 26409
* 359 757
s 26411
+ 26412 1
= 26413 11347
imp 26414 89
all 26415
imp 26416 89
+ 11352 26411
= 17 26418
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
imp 26417 26423
imp 26424 89
imp 26425 89
imp 11344 26426
imp 26427 89
imp 26428 89
imp 466 26429
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
= 7 627
imp 26438 89
all 26439
imp 26440 89
* 1 627
+ 26442 5
= 750 26443
imp 26444 89
all 26445
imp 26446 89
imp 26447 89
imp 26441 26448
imp 26449 89
imp 26450 485
imp 11341 26451
all 26452
all 26453
imp 26454 89
imp 26425 26455
imp 26456 89
imp 26457 89
all 26458
imp 26459 89
imp 26460 89
all 26461
imp 766 485
imp 11402 26463
all 26464
all 26465
imp 26466 89
imp 11445 26467
imp 26468 89
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
all 26473
imp 26474 89
= 935 904
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
imp 901 26480
imp 26481 89
imp 26482 485
imp 895 26483
all 26484
all 26485
imp 26486 89
imp 891 26487
imp 26488 89
imp 26489 89
all 26490
imp 26491 89
imp 26492 89
all 26493
imp 26494 89
all 26495
all 26496
spec 927 5 3613
spec 26497 1 26498
spec 925 231 26499
spec 26475 24244 26500
* 750 902
s 26502
+ 26503 1
= 26504 11408
imp 26505 89
all 26506
imp 26507 89
+ 11413 26502
= 17 26509
imp 26510 89
all 26511
imp 26512 89
imp 26513 89
imp 26508 26514
imp 26515 89
imp 26516 89
imp 11405 26517
imp 26518 89
imp 26519 89
imp 466 26520
imp 26521 89
imp 26522 89
all 26523
imp 26524 89
imp 26525 89
all 26526
imp 26527 89
imp 18620 11476
all 26529
all 26530
* 757 935
s 26532
+ 26533 1
= 26534 18626
imp 26535 89
all 26536
imp 26537 89
+ 18631 26532
= 17 26539
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 26538 26544
imp 26545 89
imp 26546 89
imp 26531 26547
imp 26548 89
imp 26549 89
imp 466 26550
imp 26551 89
imp 26552 89
all 26553
imp 26554 89
imp 26555 89
all 26556
imp 26557 89
= 112 459
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 457 26563
imp 26564 89
= 359 2257
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
imp 2256 26570
imp 26571 89
imp 25408 26572
imp 11402 26573
all 26574
all 26575
= 112 26509
imp 26577 89
all 26578
imp 26579 89
imp 26580 89
imp 26508 26581
imp 26582 89
imp 26583 89
imp 26576 26584
imp 26585 89
imp 26586 89
imp 26565 26587
imp 26588 89
imp 26589 89
all 26590
imp 26591 89
spec 26556 5 3613
spec 26590 1 3613
= 451 14625
imp 26595 89
all 26596
imp 26597 89
+ 25867 51
= 127 26599
imp 26600 89
all 26601
imp 26602 89
imp 26603 89
imp 26598 26604
imp 26605 89
= 219 1001
imp 26607 89
all 26608
imp 26609 89
= 219 3148
imp 26611 89
all 26612
imp 26613 89
= 7 14603
imp 26615 89
all 26616
imp 26617 89
* 1 14603
+ 26619 5
= 359 26620
imp 26621 89
all 26622
imp 26623 89
imp 26624 89
imp 26618 26625
imp 26626 89
imp 26627 25860
imp 26614 26628
spec 26453 0 3613
spec 26629 51 26630
spec 229 359 3613
mp 26610 26631 26632
mp 26606 26633 3613
mp 466 3613 26634
imp 2537 89
* 489 359
s 26637
= 1253 26638
imp 26639 89
all 26640
imp 26641 89
* 1 26638
+ 26643 1251
= 750 26644
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
imp 26642 26649
imp 26650 89
+ 489 1
= 26652 1414
imp 26653 89
all 26654
imp 26655 89
= 2097 1478
imp 26657 89
all 26658
imp 26659 89
* 2096 750
s 26661
= 7 26662
imp 26663 89
all 26664
imp 26665 89
* 1 26662
+ 26667 5
= 757 26668
imp 26669 89
all 26670
imp 26671 89
imp 26672 89
imp 26666 26673
imp 26674 89
* 2096 127
s 26676
= 7 26677
imp 26678 89
all 26679
imp 26680 89
* 1 26677
+ 26682 5
= 359 26683
imp 26684 89
all 26685
imp 26686 89
imp 26687 89
imp 26681 26688
imp 26689 89
imp 26675 26690
imp 26660 26691
* 1 902
imp 911 26450
imp 18620 26694
all 26695
spec 26696 6 3613
spec 26692 26693 26697
= 2097 6
imp 26699 89
all 26700
imp 26701 89
imp 14420 26702
spec 175 6 3613
spec 26703 757 26704
mp 1585 26705 3613
mp 26656 26698 26706
* 231 750
s 26708
= 7 26709
imp 26710 89
all 26711
imp 26712 89
* 1 26709
+ 26714 5
= 757 26715
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
imp 26713 26720
imp 26721 89
= 2252 26662
imp 26723 89
all 26724
imp 26725 89
+ 26667 2250
= 757 26727
imp 26728 89
all 26729
imp 26730 89
imp 26731 89
imp 26726 26732
imp 26733 89
imp 26722 26734
imp 26034 26735
* 489 757
s 26737
= 11463 26738
imp 26739 89
all 26740
imp 26741 89
* 1 26738
+ 26743 11461
= 902 26744
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
imp 26742 26749
imp 26750 89
imp 911 26751
imp 16400 26752
all 26753
spec 26754 5 3613
spec 26736 1 26755
mp 1585 26756 3613
all 26696
imp 3471 945
all 26759
all 26760
= 380 1478
imp 26762 89
all 26763
imp 26764 89
imp 837 26722
imp 26765 26766
imp 26761 26767
= 169 5845
imp 26769 89
all 26770
imp 26771 89
* 168 935
s 26773
= 7 26774
imp 26775 89
all 26776
imp 26777 89
* 1 26774
+ 26779 5
= 1416 26780
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
imp 26778 26785
imp 26786 89
imp 26787 911
imp 26772 26788
all 26789
all 26790
imp 26450 911
imp 18620 26792
imp 26791 26793
all 26794
* 168 1416
s 26796
= 7 26797
imp 26798 89
all 26799
imp 26800 89
* 1 26797
+ 26802 5
= 1469 26803
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
imp 26801 26808
imp 26809 89
imp 26810 944
imp 749 26811
all 26812
all 26813
imp 766 944
imp 952 26815
imp 26814 26816
all 26817
all 26818
* 168 1469
s 26820
= 7 26821
imp 26822 89
all 26823
imp 26824 89
* 1 26821
+ 26826 5
= 1390 26827
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
imp 26825 26832
imp 26833 89
= 1416 759
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
imp 756 26839
imp 26840 89
imp 26834 26841
imp 749 26842
all 26843
all 26844
= 902 856
imp 26846 89
all 26847
imp 26848 89
imp 26849 89
imp 854 26850
imp 26851 89
imp 26852 26787
imp 952 26853
imp 26845 26854
all 26855
all 26856
all 26857
* 168 1390
s 26859
= 7 26860
imp 26861 89
all 26862
imp 26863 89
* 1 26860
+ 26865 5
= 1648 26866
imp 26867 89
all 26868
imp 26869 89
imp 26870 89
imp 26864 26871
imp 26872 89
imp 26873 766
imp 749 26874
all 26875
all 26876
imp 959 26810
imp 952 26878
imp 26877 26879
all 26880
all 26881
all 26882
all 26883
= 2752 937
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 934 26889
imp 26890 89
imp 26891 766
imp 749 26892
all 26893
all 26894
= 1390 759
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 756 26900
imp 26901 89
imp 959 26902
imp 952 26903
imp 26895 26904
all 26905
all 26906
all 26907
all 26908
all 26909
spec 968 359 3613
spec 26910 127 26911
spec 26884 112 26912
spec 26858 17 26913
spec 26819 3148 26914
spec 26795 5 26915
spec 26768 1 26916
mp 26758 26917 3613
mp 11341 26918 3613
mp 485 26919 3613
mp 26450 26757 26920
mp 26651 26707 26921
intro 26922
= 25 902
imp 26924 89
all 26925
imp 26926 89
imp 403 14420
imp 121 26928
spec 210 5 3613
spec 26929 757 26930
spec 7582 757 7583
mp 11341 26932 3613
mp 26927 26931 26933
mp 26636 26934 3613
mp 1585 26923 26935
mp 1265 3613 26936
intro 26937
* 17 1416
s 26939
+ 26940 1
* 19765 127
s 26942
= 26941 26943
imp 26944 89
all 26945
imp 26946 89
* 1 26943
+ 26948 26939
= 359 26949
imp 26950 89
all 26951
imp 26952 89
imp 26953 89
imp 26947 26954
imp 26955 89
subst 331 5 757 3613 15444
* 3475 127
s 26958
= 2252 26959
imp 26960 89
all 26961
imp 26962 89
* 1 26959
+ 26964 2250
= 359 26965
imp 26966 89
all 26967
imp 26968 89
imp 26969 89
imp 26963 26970
imp 26971 89
* 1414 112
s 26973
= 7 26974
imp 26975 89
all 26976
imp 26977 89
* 1 26974
+ 26979 5
= 127 26980
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
imp 26978 26985
imp 26986 89
= 15731 26974
imp 26988 89
all 26989
imp 26990 89
+ 26979 757
= 127 26992
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26991 26997
imp 26998 89
* 1478 127
s 27000
= 1415 27001
imp 27002 89
all 27003
imp 27004 89
* 1 27001
+ 27006 902
= 359 27007
imp 27008 89
all 27009
imp 27010 89
imp 27011 89
imp 27005 27012
imp 27013 89
= 7 27001
imp 27015 89
all 27016
imp 27017 89
+ 27006 5
= 359 27019
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
imp 27018 27024
imp 27025 89
imp 27026 20896
imp 27014 27027
* 1417 359
s 27029
= 169 27030
imp 27031 89
all 27032
imp 27033 89
* 1 27030
+ 27035 17
= 750 27036
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
imp 27034 27041
imp 27042 89
= 7 27030
imp 27044 89
all 27045
imp 27046 89
+ 27035 5
= 750 27048
imp 27049 89
all 27050
imp 27051 89
imp 27052 89
imp 27047 27053
imp 27054 89
imp 27055 104
imp 27043 27056
all 27057
= 169 26709
imp 27059 89
all 27060
imp 27061 89
+ 26714 17
= 757 27063
imp 27064 89
all 27065
imp 27066 89
imp 27067 89
imp 27062 27068
imp 27069 89
imp 26722 104
imp 27070 27071
all 27072
all 27073
= 902 704
imp 27075 89
all 27076
imp 27077 89
imp 27078 89
imp 702 27079
imp 27080 89
= 902 830
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
imp 829 27086
imp 27087 89
imp 27088 104
imp 27081 27089
all 27090
all 27091
all 27092
spec 843 112 3613
spec 27093 17 27094
spec 27074 757 27095
spec 27058 750 27096
spec 27028 1 27097
* 1414 359
s 27099
= 15731 27100
imp 27101 89
all 27102
imp 27103 89
* 1 27100
+ 27105 757
= 750 27106
imp 27107 89
all 27108
imp 27109 89
imp 27110 89
imp 27104 27111
imp 27112 89
= 1415 1414
imp 27114 89
all 27115
imp 27116 89
= 2701 1478
imp 27118 89
all 27119
imp 27120 89
* 1478 750
s 27122
= 7 27123
imp 27124 89
all 27125
imp 27126 89
* 1 27123
+ 27128 5
= 757 27129
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
imp 27127 27134
imp 27135 89
imp 27136 27026
imp 27121 27137
spec 26696 757 3613
spec 27138 750 27139
spec 92 3148 3613
mp 27117 27140 27141
mp 27113 27142 3613
mp 26999 27098 27143
= 169 667
imp 27145 89
all 27146
imp 27147 89
* 1 667
+ 27149 17
= 359 27150
imp 27151 89
all 27152
imp 27153 89
imp 27154 89
imp 27148 27155
imp 27156 89
subst 27157 5 757 3613 3613
mp 26987 27144 27158
subst 26972 750 1 27159 3613
subst 26956 757 5 26957 27160
mp 1265 3613 27161
intro 27162
mp 26636 26938 27163
intro 27164
dne 27165
intro 27166
intro 27167
gen 27168
gen 27169
mp 11344 3613 27170
mp 26425 27171 3613
intro 27172
mp 26428 26635 27173
intro 27174
mp 26431 26594 27175
intro 27176
mp 26592 26593 27177
intro 27178
intro 27179
mp 26454 3613 3613
intro 27181
intro 27182
mp 26456 3613 27183
intro 27184
dne 27185
mp 26454 27180 27186
intro 27187
mp 26425 3613 3613
intro 27189
intro 27190
mp 26456 3613 27191
intro 27192
dne 27193
mp 26425 27188 27194
intro 27195
mp 26457 27196 3613
mp 26558 3613 27197
intro 27198
gen 27199
mp 26459 3613 27200
intro 27201
dne 27202
mp 26528 3613 27203
intro 27204
gen 27205
mp 26462 26501 27206
intro 27207
dne 27208
intro 27209
mp 891 3613 3613
intro 27211
intro 27212
mp 990 3613 27213
intro 27214
dne 27215
mp 891 27210 27216
intro 27217
mp 988 3613 3613
intro 27219
intro 27220
mp 990 3613 27221
intro 27222
dne 27223
mp 988 27218 27224
intro 27225
mp 991 3613 3613
intro 27227
intro 27228
mp 993 3613 27229
intro 27230
dne 27231
mp 991 27226 27232
intro 27233
mp 993 3613 25812
intro 27235
dne 27236
mp 466 27234 27237
intro 27238
mp 994 27239 3613
mp 26437 3613 27240
intro 27241
gen 27242
mp 996 3613 27243
intro 27244
dne 27245
mp 11337 3613 27246
intro 27247
gen 27248
mp 999 3613 27249
intro 27250
dne 27251
intro 27252
gen 27253
gen 27254
gen 27255
mp 1043 26410 27256
intro 27257
* 231 757
s 27259
= 7 27260
imp 27261 89
all 27262
imp 27263 89
* 1 27260
+ 27265 5
= 902 27266
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
imp 27264 27271
imp 27272 89
imp 27273 89
all 27274
imp 944 89
all 27276
imp 27277 89
= 1416 478
imp 27279 89
all 27280
imp 27281 89
imp 27282 89
imp 476 27283
imp 27284 89
imp 27285 89
all 27286
imp 27287 89
all 27288
spec 589 750 3613
spec 27289 359 27290
spec 27278 5 27291
= 169 27260
imp 27293 89
all 27294
imp 27295 89
+ 27265 17
= 902 27297
imp 27298 89
all 27299
imp 27300 89
imp 27301 89
imp 27296 27302
imp 27303 89
* 357 902
s 27305
= 7 27306
imp 27307 89
all 27308
imp 27309 89
* 1 27306
+ 27311 5
= 935 27312
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 27310 27317
imp 27318 89
* 357 750
s 27320
= 169 27321
imp 27322 89
all 27323
imp 27324 89
* 1 27321
+ 27326 17
= 757 27327
imp 27328 89
all 27329
imp 27330 89
imp 27331 89
imp 27325 27332
imp 27333 89
= 7 27321
imp 27335 89
all 27336
imp 27337 89
+ 27326 5
= 757 27339
imp 27340 89
all 27341
imp 27342 89
imp 27343 89
imp 27338 27344
imp 27345 89
imp 27346 104
imp 27334 27347
* 360 757
s 27349
= 169 27350
imp 27351 89
all 27352
imp 27353 89
* 1 27350
+ 27355 17
= 902 27356
imp 27357 89
all 27358
imp 27359 89
imp 27360 89
imp 27354 27361
imp 27362 89
= 7 27350
imp 27364 89
all 27365
imp 27366 89
+ 27355 5
= 902 27368
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
imp 27367 27373
imp 27374 89
imp 27375 104
imp 27363 27376
all 27377
* 231 902
s 27379
= 169 27380
imp 27381 89
all 27382
imp 27383 89
* 1 27380
+ 27385 17
= 935 27386
imp 27387 89
all 27388
imp 27389 89
imp 27390 89
imp 27384 27391
imp 27392 89
= 7 27380
imp 27394 89
all 27395
imp 27396 89
+ 27385 5
= 935 27398
imp 27399 89
all 27400
imp 27401 89
imp 27402 89
imp 27397 27403
imp 27404 89
imp 27405 104
imp 27393 27406
all 27407
all 27408
= 1416 704
imp 27410 89
all 27411
imp 27412 89
imp 27413 89
imp 702 27414
imp 27415 89
= 1416 830
imp 27417 89
all 27418
imp 27419 89
imp 27420 89
imp 829 27421
imp 27422 89
imp 27423 104
imp 27416 27424
all 27425
all 27426
all 27427
spec 843 359 3613
spec 27428 127 27429
spec 27409 17 27430
spec 27378 1 27431
spec 27348 5 27432
imp 27319 27346
imp 26163 27434
imp 895 26788
all 27436
spec 27437 17 3613
spec 27435 1 27438
mp 26146 27439 3613
mp 27273 27440 3613
mp 25526 27433 27441
mp 25704 27442 3613
subst 27319 1 5 27443 3613
mp 27304 3613 27444
intro 27445
gen 27446
mp 27275 27292 27447
intro 27448
dne 27449
intro 27450
intro 27451
intro 27452
gen 27453
gen 27454
gen 27455
gen 27456
gen 27457
gen 27458
gen 27459
mp 969 27258 27460
intro 27461
imp 614 556
imp 223 27463
all 27464
+ 359 17
+ 27466 1
= 27467 5
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27465 27472
imp 27473 89
imp 27474 89
imp 223 27475
imp 27476 89
imp 27477 89
all 27478
+ 750 112
+ 27480 1
= 27481 5
imp 27482 89
all 27483
imp 27484 89
imp 27485 89
imp 559 27486
imp 27487 89
imp 27488 89
imp 223 27489
imp 27490 89
imp 27491 89
all 27492
imp 27493 89
spec 569 113 3613
spec 27494 5 27495
imp 944 485
imp 1162 27497
all 27498
all 27499
imp 27500 89
imp 1232 27501
imp 27502 89
imp 27503 89
all 27504
imp 27505 89
imp 27506 89
all 27507
imp 27508 89
imp 911 863
imp 895 27510
all 27511
all 27512
imp 27513 89
all 27514
imp 2296 556
imp 223 27516
all 27517
imp 944 863
imp 1162 27519
all 27520
all 27521
imp 27522 89
all 27523
imp 27524 89
imp 17060 27525
imp 27518 27526
imp 223 27527
= 4912 5
imp 27529 89
all 27530
imp 27531 89
imp 26787 863
imp 749 27533
all 27534
all 27535
imp 27536 89
all 27537
imp 27538 89
imp 27532 27539
imp 559 27540
imp 223 27541
all 27542
= 1469 759
imp 27544 89
all 27545
imp 27546 89
imp 27547 89
imp 756 27548
imp 27549 89
imp 27550 863
imp 749 27551
all 27552
all 27553
imp 27554 89
all 27555
imp 27556 89
imp 25575 27557
imp 559 27558
imp 223 27559
all 27560
all 27561
spec 876 127 3613
spec 27562 112 27563
spec 27543 17 27564
spec 27528 1 27565
mp 223 27566 3613
mp 27465 27567 3613
= 2244 27466
imp 27569 89
all 27570
imp 27571 89
= 4844 27480
imp 27573 89
all 27574
imp 27575 89
imp 27485 17060
imp 27576 27577
= 4912 17
imp 27579 89
all 27580
imp 27581 89
imp 108 27532
imp 27582 27583
all 27584
spec 125 127 3613
spec 27585 11253 27586
spec 27578 1 27587
= 11253 11253
spec 27570 5 3613
refl 11253
law 27591
mp 27589 27590 27592
intro 27593
mp 27572 27588 27594
mp 27471 27595 3613
mp 10731 27568 27596
imp 26787 485
imp 1585 27598
all 27599
all 27600
imp 27601 89
imp 1604 27602
imp 27603 89
imp 27604 89
all 27605
imp 27606 89
imp 27607 89
all 27608
imp 27609 89
* 360 112
s 27611
= 358 27612
imp 27613 89
all 27614
imp 27615 89
* 1 27612
+ 27617 127
= 5 27618
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
imp 27616 27623
imp 27624 89
= 127 26443
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
imp 26441 27630
imp 27631 89
= 112 26443
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
imp 26441 27637
imp 27638 89
imp 27632 27639
imp 1162 27640
all 27641
all 27642
imp 27643 89
imp 27625 27644
imp 27645 89
imp 27646 89
all 27647
imp 2296 662
imp 223 27649
all 27650
imp 16456 735
imp 223 27652
all 27653
* 1001 127
s 27655
= 169 27656
imp 27657 89
all 27658
imp 27659 89
* 1 27656
+ 27661 17
= 5 27662
imp 27663 89
all 27664
imp 27665 89
imp 27666 89
imp 27660 27667
imp 27668 89
= 359 759
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 756 27674
imp 27675 89
imp 27676 773
imp 1585 27677
all 27678
all 27679
imp 27680 89
imp 27669 27681
imp 27682 89
imp 27683 89
all 27684
imp 27685 89
imp 552 27686
imp 27654 27687
imp 274 27688
imp 552 618
imp 223 27690
all 27691
= 5 25697
imp 27693 89
all 27694
imp 27695 89
imp 27696 89
imp 25696 27697
imp 27698 89
= 750 904
imp 27700 89
all 27701
imp 27702 89
imp 27703 89
imp 901 27704
imp 27705 89
= 112 904
imp 27707 89
all 27708
imp 27709 89
imp 27710 89
imp 901 27711
imp 27712 89
imp 27706 27713
imp 749 27714
all 27715
all 27716
imp 27717 89
imp 27699 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 614 27723
imp 27692 27724
imp 610 27725
all 27726
spec 789 1 3613
spec 788 5 27728
spec 27727 112 27729
spec 27689 17 27730
mp 301 27731 3613
mp 27651 27732 3613
= 27481 17
imp 27734 89
all 27735
imp 27736 89
= 113 27480
imp 27738 89
all 27739
imp 27740 89
+ 757 127
= 128 27742
imp 27743 89
all 27744
imp 27745 89
+ 27742 1
= 27747 5
imp 27748 89
all 27749
imp 27750 89
imp 27751 848
imp 27746 27752
spec 17069 27466 17070
spec 27753 5 27754
+ 17 359
= 27756 27466
spec 27739 359 3613
spec 18196 359 18197
mp 27757 27758 27759
intro 27760
mp 27741 27755 27761
mp 27737 27762 3613
mp 117 27733 27763
imp 26810 485
imp 15581 27765
all 27766
all 27767
imp 27768 89
imp 16370 27769
imp 27770 89
imp 27771 89
all 27772
imp 27773 89
imp 27774 89
all 27775
imp 27776 89
spec 27775 1 3613
imp 944 27639
imp 1162 27779
all 27780
all 27781
imp 27782 89
imp 27625 27783
imp 27784 89
spec 27605 17 3613
mp 27625 3613 3613
= 359 26715
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
imp 26713 27792
imp 27793 89
= 127 26715
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
imp 26713 27799
imp 27800 89
imp 27794 27801
imp 25571 27802
= 359 904
imp 27804 89
all 27805
imp 27806 89
imp 27807 89
imp 901 27808
imp 27809 89
imp 27706 27810
imp 15581 27811
all 27812
spec 27813 5 3613
spec 27803 1 27814
mp 1162 27815 3613
* 231 935
s 27817
= 7 27818
imp 27819 89
all 27820
imp 27821 89
* 1 27818
+ 27823 5
= 1416 27824
imp 27825 89
all 27826
imp 27827 89
imp 27828 89
imp 27822 27829
imp 27830 89
imp 27831 27794
imp 25571 27832
imp 26810 27706
imp 15581 27834
all 27835
spec 27836 5 3613
spec 27833 1 27837
mp 1162 27838 3613
mp 944 27839 3613
mp 27632 27816 27840
intro 27841
intro 27842
gen 27843
gen 27844
mp 27782 27787 27845
intro 27846
mp 27785 27786 27847
intro 27848
mp 27607 27778 27849
intro 27850
intro 27851
mp 27643 3613 3613
intro 27853
intro 27854
mp 27645 3613 27855
intro 27856
dne 27857
mp 27643 27852 27858
intro 27859
intro 27787
intro 27861
mp 27645 3613 27862
intro 27863
dne 27864
mp 27625 27860 27865
intro 27866
mp 27646 27867 3613
mp 27777 3613 27868
intro 27869
gen 27870
mp 27648 27764 27871
intro 27872
dne 27873
mp 27610 3613 27874
intro 27875
gen 27876
mp 27515 27597 27877
intro 27878
dne 27879
intro 27880
mp 27471 3613 3613
intro 27882
intro 27883
mp 27473 3613 27884
intro 27885
dne 27886
mp 27471 27881 27887
intro 27888
mp 27465 3613 3613
intro 27890
intro 27891
mp 27473 3613 27892
intro 27893
dne 27894
mp 27465 27889 27895
intro 27896
mp 27474 3613 3613
intro 27898
intro 27899
mp 27476 3613 27900
intro 27901
dne 27902
mp 27474 27897 27903
intro 27904
intro 20679
intro 27906
mp 27476 3613 27907
intro 27908
dne 27909
mp 223 27905 27910
intro 27911
mp 27477 27912 3613
mp 27509 3613 27913
intro 27914
gen 27915
mp 27479 27496 27916
intro 27917
dne 27918
gen 27919
gen 27920
gen 27921
gen 27922
mp 928 27462 27923
intro 27924
imp 911 27639
imp 16283 27926
all 27927
all 27928
imp 27929 89
all 27930
imp 27931 89
imp 552 27932
all 27933
= 25 17
imp 27935 89
all 27936
imp 27937 89
spec 27933 5 3613
spec 92 5 3613
mp 27938 27939 27940
intro 27941
= 169 357
imp 27943 89
all 27944
imp 27945 89
imp 27946 27926
all 27947
all 27948
imp 27949 89
all 27950
imp 27951 89
imp 253 27952
imp 27933 27953
all 27954
= 2 17
imp 27956 89
all 27957
imp 27958 89
imp 470 864
all 27960
all 27961
imp 27962 89
all 27963
imp 27964 89
imp 27959 27965
ind 27933
= 0 478
imp 27968 89
all 27969
imp 27970 89
imp 27971 89
imp 476 27972
imp 27973 89
imp 26450 27974
imp 470 27975
all 27976
all 27977
spec 27963 0 3613
= 169 17
imp 27980 89
all 27981
imp 27982 89
spec 181 5 3613
= 380 0
imp 27985 89
all 27986
imp 27987 89
imp 97 14420
imp 27988 27989
spec 25584 0 25585
spec 27990 5 27991
mp 470 27992 3613
spec 97 5 3613
mp 27959 27993 27994
mp 27983 27984 27995
intro 27996
dne 27997
intro 27998
intro 27999
gen 28000
gen 28001
mp 27978 27979 28002
intro 28003
intro 28004
mp 27966 27967 28005
= 169 360
imp 28007 89
all 28008
imp 28009 89
imp 944 773
imp 28010 28011
all 28012
all 28013
imp 28014 89
all 28015
imp 28016 89
imp 26722 89
all 28018
imp 911 89
all 28020
imp 28021 89
= 935 478
imp 28023 89
all 28024
imp 28025 89
imp 28026 89
imp 476 28027
imp 28028 89
imp 28029 89
all 28030
imp 28031 89
all 28032
spec 589 359 3613
spec 28033 127 28034
spec 28022 5 28035
imp 26787 27713
imp 1005 28037
all 28038
all 28039
imp 28040 89
all 28041
imp 28042 89
* 357 359
s 28044
= 169 28045
imp 28046 89
all 28047
imp 28048 89
* 1 28045
+ 28050 17
= 5 28051
imp 28052 89
all 28053
imp 28054 89
imp 28055 89
imp 28049 28056
imp 28057 89
imp 27810 27713
imp 895 28059
all 28060
all 28061
imp 28062 89
imp 28058 28063
imp 28064 89
imp 28065 89
all 28066
= 59 750
imp 28068 89
all 28069
imp 28070 89
imp 2296 28071
imp 223 28072
all 28073
* 360 750
s 28075
= 169 28076
imp 28077 89
all 28078
imp 28079 89
* 1 28076
+ 28081 17
= 5 28082
imp 28083 89
all 28084
imp 28085 89
imp 28086 89
imp 28080 28087
imp 28088 89
= 750 937
imp 28090 89
all 28091
imp 28092 89
imp 28093 89
imp 934 28094
imp 28095 89
= 112 937
imp 28097 89
all 28098
imp 28099 89
imp 28100 89
imp 934 28101
imp 28102 89
imp 28096 28103
imp 1162 28104
all 28105
all 28106
imp 28107 89
imp 28089 28108
imp 28109 89
imp 28110 89
all 28111
imp 28112 89
imp 2296 28113
imp 28074 28114
imp 2230 28115
= 59 757
imp 28117 89
all 28118
imp 28119 89
imp 552 28120
imp 223 28121
all 28122
= 5 27297
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
imp 27296 28128
imp 28129 89
= 757 26780
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
imp 26778 28135
imp 28136 89
= 112 26780
imp 28138 89
all 28139
imp 28140 89
imp 28141 89
imp 26778 28142
imp 28143 89
imp 28137 28144
imp 749 28145
all 28146
all 28147
imp 28148 89
imp 28130 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 16456 28154
imp 28123 28155
imp 1451 28156
all 28157
= 902 759
imp 28159 89
all 28160
imp 28161 89
imp 28162 89
imp 756 28163
imp 28164 89
imp 28165 773
imp 749 28166
all 28167
all 28168
imp 28169 89
imp 745 28170
imp 28171 89
imp 28172 89
all 28173
imp 28174 89
imp 552 28175
imp 738 28176
imp 274 28177
all 28178
all 28179
spec 789 5 3613
spec 28180 112 28181
spec 28158 17 28182
spec 28116 1 28183
mp 610 28184 3613
imp 16482 28071
imp 223 28186
spec 28187 1 3613
mp 223 28188 3613
imp 10731 108
imp 17270 28190
spec 124 112 20291
spec 28191 359 28192
mp 614 28193 3613
mp 17056 28194 3613
mp 16456 28189 28195
intro 28196
intro 28197
gen 28198
mp 621 28185 28199
= 4912 127
imp 28201 89
all 28202
imp 28203 89
imp 25575 108
imp 26927 28205
spec 124 750 20291
spec 28206 112 28207
* 357 757
s 28209
= 7 28210
imp 28211 89
all 28212
imp 28213 89
* 1 28210
+ 28215 5
= 902 28216
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
imp 28214 28221
imp 28222 89
imp 28223 16750
imp 944 16793
all 28225
= 8 1416
imp 28227 89
all 28228
imp 28229 89
imp 27285 28230
all 28231
all 28232
spec 794 750 3613
spec 28233 359 28234
spec 28226 17 28235
spec 28224 1 28236
mp 26722 28237 3613
mp 16482 28208 28238
mp 28204 28239 3613
mp 614 28200 28240
imp 26810 28103
imp 3152 28242
all 28243
all 28244
imp 28245 89
all 28246
imp 28247 89
spec 28246 1 3613
imp 2545 89
= 380 757
imp 28251 89
all 28252
imp 28253 89
= 750 27398
imp 28255 89
all 28256
imp 28257 89
imp 28258 89
imp 27397 28259
imp 28260 89
= 127 27398
imp 28262 89
all 28263
imp 28264 89
imp 28265 89
imp 27397 28266
imp 28267 89
imp 28261 28268
imp 28254 28269
= 359 26780
imp 28271 89
all 28272
imp 28273 89
imp 28274 89
imp 26778 28275
imp 28276 89
imp 28137 28277
imp 1585 28278
all 28279
spec 28280 5 3613
spec 28270 1 28281
mp 895 28282 3613
* 231 1416
s 28284
= 7 28285
imp 28286 89
all 28287
imp 28288 89
* 1 28285
+ 28290 5
= 1469 28291
imp 28292 89
all 28293
imp 28294 89
imp 28295 89
imp 28289 28296
imp 28297 89
imp 28298 28261
imp 28254 28299
imp 26834 28137
imp 1585 28301
all 28302
spec 28303 5 3613
spec 28300 1 28304
mp 895 28305 3613
mp 26787 28306 3613
mp 27810 28283 28307
intro 28308
spec 26929 359 26930
spec 7582 359 7583
mp 1005 28311 3613
mp 17080 28310 28312
mp 28250 28313 3613
mp 895 28309 28314
mp 27713 3613 28315
intro 28316
* 6 902
s 28318
= 169 28319
imp 28320 89
all 28321
imp 28322 89
* 1 28319
+ 28324 17
= 127 28325
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 28323 28330
imp 28331 89
subst 331 5 359 3613 15444
* 1001 935
s 28334
= 7 28335
imp 28336 89
all 28337
imp 28338 89
* 1 28335
+ 28340 5
= 1416 28341
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
imp 28339 28346
imp 28347 89
* 3148 902
s 28349
= 7 28350
imp 28351 89
all 28352
imp 28353 89
* 1 28350
+ 28355 5
= 127 28356
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
imp 28354 28361
imp 28362 89
= 358 28335
imp 28364 89
all 28365
imp 28366 89
+ 28340 127
= 1416 28368
imp 28369 89
all 28370
imp 28371 89
imp 28372 89
imp 28367 28373
imp 28374 89
* 3148 1416
s 28376
= 1589 28377
imp 28378 89
all 28379
imp 28380 89
* 1 28377
+ 28382 359
= 1469 28383
imp 28384 89
all 28385
imp 28386 89
imp 28387 89
imp 28381 28388
imp 28389 89
= 7 28377
imp 28391 89
all 28392
imp 28393 89
+ 28382 5
= 1469 28395
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
imp 28394 28400
imp 28401 89
imp 28402 3610
imp 28390 28403
* 1414 1469
s 28405
= 169 28406
imp 28407 89
all 28408
imp 28409 89
* 1 28406
+ 28411 17
= 1390 28412
imp 28413 89
all 28414
imp 28415 89
imp 28416 89
imp 28410 28417
imp 28418 89
= 7 28406
imp 28420 89
all 28421
imp 28422 89
+ 28411 5
= 1390 28424
imp 28425 89
all 28426
imp 28427 89
imp 28428 89
imp 28423 28429
imp 28430 89
imp 28431 104
imp 28419 28432
all 28433
* 231 1390
s 28435
= 169 28436
imp 28437 89
all 28438
imp 28439 89
* 1 28436
+ 28441 17
= 1648 28442
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
imp 28440 28447
imp 28448 89
= 7 28436
imp 28450 89
all 28451
imp 28452 89
+ 28441 5
= 1648 28454
imp 28455 89
all 28456
imp 28457 89
imp 28458 89
imp 28453 28459
imp 28460 89
imp 28461 104
imp 28449 28462
all 28463
all 28464
= 2752 704
imp 28466 89
all 28467
imp 28468 89
imp 28469 89
imp 702 28470
imp 28471 89
= 2752 830
imp 28473 89
all 28474
imp 28475 89
imp 28476 89
imp 829 28477
imp 28478 89
imp 28479 104
imp 28472 28480
all 28481
all 28482
all 28483
spec 843 935 3613
spec 28484 902 28485
spec 28465 359 28486
spec 28434 112 28487
spec 28404 1 28488
mp 28375 28489 3613
mp 28348 28490 3613
subst 28363 112 1 28491 3613
intro 28492
* 6 1416
s 28494
= 169 28495
imp 28496 89
all 28497
imp 28498 89
* 1 28495
+ 28500 17
= 1469 28501
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
imp 28499 28506
imp 28507 89
subst 2563 359 5 28333 10130
subst 28508 5 359 28509 3613
mp 28348 28493 28510
subst 28332 359 5 28333 28511
mp 27713 3613 28512
intro 28513
mp 28250 28317 28514
intro 28515
dne 28516
intro 28517
intro 28518
gen 28519
gen 28520
mp 28040 28249 28521
intro 28522
intro 28523
mp 28062 3613 3613
intro 28525
intro 28526
mp 28064 3613 28527
intro 28528
dne 28529
mp 28062 28524 28530
intro 28531
mp 28058 3613 3613
intro 28533
intro 28534
mp 28064 3613 28535
intro 28536
dne 28537
mp 28058 28532 28538
intro 28539
mp 28065 28540 3613
mp 28248 3613 28541
intro 28542
gen 28543
mp 28067 28241 28544
intro 28545
dne 28546
mp 28043 3613 28547
intro 28548
gen 28549
mp 28019 28036 28550
intro 28551
dne 28552
mp 28017 3613 28553
intro 28554
gen 28555
mp 27931 20601 28556
intro 28557
dne 28558
intro 28559
= 25 168
imp 28561 89
all 28562
imp 28563 89
imp 186 108
imp 28564 28565
spec 124 193 20291
spec 28566 17 28567
spec 102 1 3613
mp 102 28568 28569
mp 253 28570 3613
mp 552 28560 28571
intro 28572
intro 28573
gen 28574
mp 27955 28006 28575
mp 27934 27942 28576
intro 28577
intro 28578
intro 28579
gen 28580
gen 28581
gen 28582
gen 28583
mp 877 27925 28584
intro 28585
+ 712 5
= 28587 359
imp 28588 89
all 28589
imp 28590 89
imp 28591 89
imp 829 28592
imp 28593 89
+ 712 17
= 28595 359
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
imp 702 28600
imp 28601 89
= 380 28045
imp 28603 89
all 28604
imp 28605 89
* 28045 1
+ 28607 112
= 28608 750
imp 28609 89
all 28610
imp 28611 89
imp 28612 89
imp 28606 28613
imp 28614 89
= 7 28045
imp 28616 89
all 28617
imp 28618 89
+ 28607 5
= 28620 750
imp 28621 89
all 28622
imp 28623 89
imp 28624 89
imp 28619 28625
imp 28626 89
imp 28627 402
imp 28615 28628
* 28076 1
+ 28630 17
= 28631 757
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
imp 28080 28636
imp 28637 89
= 7 28076
imp 28639 89
all 28640
imp 28641 89
+ 28630 5
= 28643 757
imp 28644 89
all 28645
imp 28646 89
imp 28647 89
imp 28642 28648
imp 28649 89
imp 28650 104
imp 28638 28651
all 28652
= 800 902
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
imp 799 28658
imp 28659 89
= 237 902
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
imp 235 28665
imp 28666 89
imp 28667 104
imp 28660 28668
all 28669
all 28670
spec 819 127 3613
spec 28671 471 28672
spec 28653 5 28673
spec 28629 1 28674
+ 28050 5
= 750 28676
imp 28677 89
all 28678
imp 28679 89
imp 28680 89
imp 28619 28681
imp 28682 89
imp 28683 28627
* 752 1
+ 28685 5
= 28686 757
imp 28687 89
all 28688
imp 28689 89
imp 28690 89
imp 756 28691
imp 28692 89
imp 766 28693
all 28694
= 902 478
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
imp 476 28700
imp 28701 89
= 572 902
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
imp 476 28707
imp 28708 89
imp 28702 28709
all 28710
all 28711
spec 824 127 3613
spec 28712 112 28713
spec 28695 17 28714
spec 28684 5 28715
mp 711 28716 3613
mp 28602 28675 28717
spec 28684 1 28715
mp 837 28719 3613
mp 28594 28718 28720
intro 28721
intro 28722
gen 28723
gen 28724
gen 28725
gen 28726
gen 28727
mp 844 28586 28728
intro 28729
mp 476 3613 3613
intro 28731
intro 28732
mp 484 3613 28733
intro 28734
dne 28735
mp 476 3613 28736
mp 482 3613 3613
intro 28738
intro 28739
mp 484 3613 28740
intro 28741
dne 28742
spec 28597 1 3613
* 670 5
+ 28745 17
= 28746 1
subst 2566 127 478 3613 17127
= 28746 42
= 712 703
spec 66 472 3613
spec 28750 1 28751
refl 572
law 28753
subst 28749 571 477 28752 28754
subst 28747 478 127 28748 28755
mp 573 28744 28756
intro 28757
mp 28599 3613 28758
intro 28759
gen 28760
mp 481 28743 28761
intro 28762
dne 28763
mp 576 28737 28764
intro 28765
intro 28766
gen 28767
gen 28768
gen 28769
gen 28770
mp 825 28730 28771
intro 28772
imp 370 89
all 28774
+ 365 17
= 366 28776
= 10492 10450
imp 28778 14475
= 24856 13
imp 28780 26009
all 28781
spec 46 112 3613
spec 28782 17 28783
spec 28779 365 28784
+ 25385 127
= 28786 1
* 360 1
+ 28788 112
+ 25385 112
= 28789 28790
spec 16578 1 16579
= 380 360
imp 28793 89
all 28794
imp 28795 89
= 358 1001
imp 28797 89
all 28798
imp 28799 89
+ 1182 112
= 28801 750
+ 28788 127
= 28803 750
imp 28804 204
imp 28802 28805
imp 28800 28806
= 1589 3148
imp 28808 89
all 28809
imp 28810 89
+ 1590 127
= 28812 757
* 1001 1
+ 28814 359
= 28815 757
imp 28816 204
imp 28813 28817
imp 28811 28818
all 28819
= 1477 1414
imp 28821 89
all 28822
imp 28823 89
+ 15585 359
= 28825 902
* 3148 1
+ 28827 17
= 28828 902
imp 28829 204
imp 28826 28830
imp 28824 28831
all 28832
all 28833
= 358 1478
imp 28835 89
all 28836
imp 28837 89
+ 16404 112
= 28839 935
* 1414 1
+ 28841 17
= 28842 935
imp 28843 204
imp 28840 28844
imp 28838 28845
all 28846
all 28847
all 28848
= 366 1416
= 369 1416
imp 28851 204
imp 28850 28852
imp 364 28853
all 28854
all 28855
all 28856
all 28857
spec 378 359 3613
spec 28858 127 28859
spec 28849 17 28860
spec 28834 112 28861
spec 28820 1 28862
spec 28807 5 28863
mp 28796 28864 3613
mp 370 28865 3613
mp 367 28866 3613
mp 108 28792 28867
= 1589 1001
imp 28869 89
all 28870
imp 28871 89
= 28786 750
= 28789 750
imp 28874 552
imp 28873 28875
imp 28872 28876
= 1477 3148
imp 28878 89
all 28879
imp 28880 89
+ 1590 359
= 28882 757
+ 28814 127
= 28884 757
imp 28885 204
imp 28883 28886
imp 28881 28887
all 28888
= 15731 1414
imp 28890 89
all 28891
imp 28892 89
+ 15585 750
= 28894 902
imp 28895 28830
imp 28893 28896
all 28897
all 28898
spec 28849 112 28860
spec 28899 17 28900
spec 28889 5 28901
spec 28877 1 28902
mp 364 28903 3613
mp 367 28904 3613
mp 370 28905 3613
mp 204 28868 28906
subst 331 5 1 28907 15444
subst 1748 1 5 28908 11645
refl 28776
law 28910
subst 28791 5 1 28909 28911
= 1 28801
refl 369
law 28914
subst 28913 369 359 3613 28915
subst 9904 369 28776 28912 28916
subst 28787 359 28776 28917 3613
mp 28777 28785 28918
mp 14455 3613 28919
intro 28920
gen 28921
mp 28775 3613 28922
intro 28923
dne 28924
mp 37 3613 28925
intro 28926
gen 28927
mp 803 3613 28928
intro 28929
dne 28930
intro 28931
mp 811 3613 3613
intro 28933
intro 28934
mp 813 3613 28935
intro 28936
dne 28937
mp 811 28932 28938
intro 28939
mp 235 3613 3613
intro 28941
intro 28942
mp 813 3613 28943
intro 28944
dne 28945
mp 235 28940 28946
intro 28947
mp 814 28948 3613
intro 28949
mp 804 3613 3613
intro 28951
intro 28952
mp 806 3613 28953
intro 28954
dne 28955
mp 804 28950 28956
intro 28957
mp 799 3613 3613
intro 28959
intro 28960
mp 806 3613 28961
intro 28962
dne 28963
mp 799 28958 28964
intro 28965
mp 807 28966 3613
intro 28967
intro 28968
gen 28969
gen 28970
gen 28971
gen 28972
mp 820 28773 28973
intro 28974
+ 5 477
= 28976 127
spec 17268 477 3613
* 5 670
+ 17 28979
= 28980 1
spec 18216 477 18217
subst 28981 478 127 28748 28982
mp 28977 28978 28983
intro 28984
mp 17270 3613 28985
intro 28986
gen 28987
mp 481 28743 28988
intro 28989
dne 28990
intro 28991
gen 28992
gen 28993
gen 28994
gen 28995
mp 795 28975 28996
intro 28997
* 6 359
s 28999
* 29000 1
* 28045 17
s 29002
= 29001 29003
imp 29004 89
all 29005
imp 29006 89
imp 278 29007
all 29008
imp 29009 89
all 29010
imp 204 618
imp 223 29012
all 29013
* 6 750
s 29015
* 29016 1
* 26709 17
s 29018
= 29017 29019
imp 29020 89
all 29021
imp 29022 89
imp 253 29023
all 29024
imp 29025 89
all 29026
imp 29027 89
imp 29014 29028
imp 610 29029
spec 684 17 3613
spec 29030 5 29031
mp 274 29032 3613
mp 738 29033 3613
+ 28050 112
= 5 29035
imp 29036 89
all 29037
imp 29038 89
imp 29039 89
imp 28606 29040
imp 29041 89
imp 911 27713
imp 895 29043
all 29044
all 29045
imp 29046 89
imp 29042 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
s 28745
* 669 359
+ 29054 17
* 29053 29055
+ 359 29056
= 29057 704
imp 29058 89
all 29059
imp 29060 89
imp 29061 89
imp 702 29062
imp 29063 89
* 28076 112
s 29065
* 28075 757
+ 29067 127
* 29066 29068
+ 757 29069
= 29070 759
imp 29071 89
all 29072
imp 29073 89
imp 29074 89
imp 756 29075
imp 29076 89
imp 766 29077
imp 749 29078
all 29079
all 29080
imp 29081 89
imp 29064 29082
imp 29083 89
s 571
* 471 127
+ 29086 5
* 29085 29087
+ 127 29088
spec 29050 29089 3613
= 25 669
imp 29091 89
all 29092
imp 29093 89
imp 121 7581
spec 175 5 3613
spec 29095 471 29096
= 128 669
imp 29098 89
all 29099
imp 29100 89
= 25 127
imp 29102 89
all 29103
imp 29104 89
imp 10731 121
imp 17009 29106
spec 17640 112 17641
spec 29107 471 29108
mp 29105 29109 3613
= 12957 669
imp 29111 89
all 29112
imp 29113 89
= 128 12956
imp 29115 89
all 29116
imp 29117 89
= 2244 13045
imp 29119 89
all 29120
imp 29121 89
= 13046 5
imp 29123 89
all 29124
imp 29125 89
imp 29126 10731
imp 29122 29127
= 4844 17
imp 29129 89
all 29130
imp 29131 89
imp 108 17060
imp 29132 29133
all 29134
spec 125 112 3613
spec 29135 9916 29136
spec 29128 471 29137
= 112 9916
imp 3610 10731
spec 110 112 3613
spec 29140 9916 29141
= 1 12956
refl 9916
law 29144
subst 29143 9916 112 14635 29145
mp 29139 29142 29146
mp 29118 29138 29147
= 219 357
imp 29149 89
all 29150
imp 29151 89
= 13046 365
imp 29153 89
all 29154
imp 29155 89
imp 10731 29156
imp 29152 29157
= 219 360
imp 29159 89
all 29160
imp 29161 89
= 11944 1182
imp 29163 89
all 29164
imp 29165 89
imp 108 29166
imp 29162 29167
all 29168
= 11944 148
imp 29170 89
all 29171
imp 29172 89
imp 108 29173
imp 274 29174
all 29175
all 29176
spec 157 51 3613
spec 29177 168 29178
spec 29169 112 29179
spec 29158 112 29180
spec 229 17 3613
mp 19898 29181 29182
mp 14674 29183 14707
mp 29114 29148 29184
mp 29101 29110 29185
mp 29094 29097 29186
mp 702 3613 29187
* 1 29087
+ 29189 127
* 29190 472
+ 29191 5
= 29089 29192
spec 29059 29190 3613
s 712
* 29195 29055
+ 359 29196
* 1 29055
+ 29198 359
* 29199 670
+ 29200 17
= 29197 29201
s 28607
* 28044 750
+ 29204 5
* 29203 29205
+ 750 29206
* 1 29205
+ 29208 750
* 29209 28045
+ 29210 5
= 29207 29211
all 29212
s 28630
* 28075 17
+ 29215 5
* 29214 29216
+ 17 29217
* 1 29216
+ 29219 17
* 29220 28076
+ 29221 5
= 29218 29222
all 29223
all 29224
spec 697 471 3613
spec 29225 127 29226
spec 29213 5 29227
spec 29202 1 29228
mp 29193 29194 29229
intro 29230
mp 29061 29188 29231
intro 29232
mp 29064 3613 29233
= 28685 29069
imp 29235 89
all 29236
imp 29237 89
* 27260 1
= 29239 5
imp 29240 89
all 29241
imp 29242 89
+ 902 5
= 29244 27297
imp 29245 89
all 29246
imp 29247 89
imp 29248 89
imp 27296 29249
imp 29250 89
imp 29243 29251
imp 27304 29252
+ 29204 112
* 29003 29254
= 169 27306
imp 29256 89
all 29257
imp 29258 89
+ 27311 17
= 935 29260
imp 29261 89
all 29262
imp 29263 89
imp 29264 89
imp 29259 29265
imp 29266 89
* 27306 1
= 29268 5
imp 29269 89
all 29270
imp 29271 89
+ 935 5
= 29273 29260
imp 29274 89
all 29275
imp 29276 89
imp 29277 89
imp 29259 29278
imp 29279 89
imp 29272 29280
imp 29267 29281
all 29282
= 169 27818
imp 29284 89
all 29285
imp 29286 89
+ 27823 17
= 1416 29288
imp 29289 89
all 29290
imp 29291 89
imp 29292 89
imp 29287 29293
imp 29294 89
* 27818 1
= 29296 5
imp 29297 89
all 29298
imp 29299 89
+ 1416 5
= 29301 29288
imp 29302 89
all 29303
imp 29304 89
imp 29305 89
imp 29287 29306
imp 29307 89
imp 29300 29308
imp 29295 29309
all 29310
all 29311
= 1469 704
imp 29313 89
all 29314
imp 29315 89
imp 29316 89
imp 702 29317
imp 29318 89
+ 1469 5
= 29320 704
imp 29321 89
all 29322
imp 29323 89
imp 29324 89
imp 702 29325
imp 29326 89
imp 716 29327
imp 29319 29328
all 29329
all 29330
all 29331
spec 730 750 3613
spec 29332 359 29333
spec 29312 5 29334
spec 29283 1 29335
spec 29253 29255 29336
mp 766 29337 3613
= 28685 29066
imp 29339 89
all 29340
imp 29341 89
* 1001 757
s 29343
* 29344 127
s 29345
= 29239 29346
imp 29347 89
all 29348
imp 29349 89
* 29346 5
= 29239 29351
imp 29352 89
all 29353
imp 29354 89
imp 29350 29355
= 29268 17
imp 29357 89
all 29358
imp 29359 89
= 29268 69
imp 29361 89
all 29362
imp 29363 89
imp 29360 29364
all 29365
spec 540 29000 3613
spec 29366 29003 29367
spec 29356 29254 29368
* 6 757
s 29370
* 29371 1
= 29372 29346
imp 29373 89
all 29374
imp 29375 89
imp 15760 29376
spec 29377 5 3613
mp 749 29378 3613
mp 29342 29369 29379
mp 29238 29338 29380
intro 29381
intro 29382
gen 29383
gen 29384
mp 29081 29234 29385
intro 29386
mp 29084 29090 29387
intro 29388
mp 29052 3613 29389
intro 29390
gen 29391
mp 29011 29034 29392
intro 29393
dne 29394
intro 29395
intro 29396
intro 29397
gen 29398
gen 29399
gen 29400
gen 29401
mp 790 28998 29402
intro 29403
mp 702 3613 3613
intro 29405
intro 29406
mp 710 3613 29407
intro 29408
dne 29409
mp 702 3613 29410
mp 708 3613 3613
intro 29412
intro 29413
mp 710 3613 29414
intro 29415
dne 29416
+ 750 17
= 29418 29035
imp 29419 89
all 29420
imp 29421 89
= 28607 17
imp 29423 89
all 29424
+ 757 112
+ 28081 127
= 29426 29427
imp 29428 89
all 29429
imp 29430 89
* 8 28045
+ 29432 112
= 29418 29433
spec 29429 8 3613
* 18 28076
+ 29436 127
= 10450 29437
* 5 28045
+ 29439 112
subst 2560 750 29440 3613 21939
* 17 28076
+ 29442 127
+ 29443 1
= 29444 29437
* 28076 5
= 1 29446
refl 28607
law 29448
subst 29447 28607 17 3613 29449
subst 311 17 28607 29450 25282
+ 29443 29446
= 29452 1
* 1 24211
* 5 24211
+ 486 112
+ 29455 29456
+ 5 29457
+ 18541 29458
+ 29454 29459
+ 1 29460
= 1 29437
= 29437 1
+ 29455 486
+ 5 29464
+ 18541 29465
+ 29454 29466
+ 1 29467
+ 29468 112
* 5 24218
* 17 24218
+ 29471 25273
+ 17 29472
+ 1088 29473
+ 29470 29474
+ 5 29475
+ 29476 127
= 29477 1
+ 29467 112
+ 1 29479
+ 29475 127
+ 5 29481
= 29482 8
= 29481 1
+ 29466 112
+ 29454 29485
+ 29474 127
+ 29470 29487
+ 29470 1
= 29488 29489
= 29487 1
+ 29465 112
+ 18541 29492
+ 29473 127
+ 1088 29494
= 29495 9016
= 29494 1
+ 29464 112
+ 5 29498
+ 29472 127
+ 17 29500
= 29501 25
+ 29472 1
+ 25273 1
+ 29471 29504
= 29503 29505
* 112 24342
+ 29507 5
+ 29508 1
+ 29507 8
= 29509 29510
all 29511
spec 23 29455 3613
spec 29512 486 29513
spec 29506 112 29514
refl 29499
law 29516
subst 29502 29498 29457 29515 29517
+ 29473 1
+ 17 29503
= 29519 29520
+ 112 8
= 159 29522
all 29523
spec 23 5 3613
spec 29524 29464 29525
spec 29521 112 29526
subst 29497 29499 29458 29518 29527
refl 29493
law 29529
subst 29496 29492 29458 29528 29530
+ 29474 1
+ 1088 29519
= 29532 29533
spec 23961 29465 23962
spec 29534 112 29535
subst 29491 29493 29459 29531 29536
refl 29486
law 29538
subst 29490 29485 29459 29537 29539
+ 29475 1
+ 29470 29532
= 29541 29542
* 17 24342
+ 29544 5
+ 29545 1
+ 29544 8
= 29546 29547
all 29548
spec 23 29454 3613
spec 29549 29466 29550
spec 29543 112 29551
subst 29484 29486 29460 29540 29552
refl 29480
law 29554
subst 29483 29479 29460 29553 29555
+ 29476 1
+ 5 29541
= 29557 29558
spec 22 29467 10482
spec 29559 112 29560
subst 29478 29480 29461 29556 29561
= 29437 10492
= 29436 1
+ 24211 359
+ 51 29565
* 13 29566
+ 5 17
+ 24218 750
+ 51 29569
* 29568 29570
= 29571 1
+ 29454 18541
+ 1 29573
+ 29574 29465
+ 29470 1088
+ 5 29576
+ 29577 29473
= 29578 1
+ 29573 29465
+ 1 29580
+ 29576 29473
+ 5 29582
= 29583 8
+ 29576 1
+ 29470 9016
= 29585 29586
spec 29549 18541 29550
spec 29587 29465 29588
refl 29581
law 29590
subst 29584 29580 29467 29589 29591
+ 29577 1
+ 5 29585
= 29593 29594
spec 22 29573 10482
spec 29595 29465 29596
subst 29579 29581 29468 29592 29597
* 1 29566
* 5 29566
+ 29599 29600
* 5 29570
* 17 29570
+ 29602 29603
= 29604 1
+ 29574 29600
+ 29577 29603
= 29607 29593
= 29603 1
* 5 51
* 5 29565
+ 29610 29611
* 17 29569
+ 9943 29613
= 29614 1
+ 5 29611
+ 17 29613
= 29617 25
+ 24218 1
* 17 29619
+ 29471 70
= 29620 29621
* 112 8
+ 148 313
= 29623 29624
all 29625
spec 74 5 3613
spec 29626 24211 29627
spec 29622 359 29628
refl 29616
law 29630
subst 29618 29611 29464 29629 29631
+ 1 29613
= 29614 29633
refl 29612
law 29635
subst 29634 29610 5 24604 29636
subst 29615 29616 29465 29632 29637
* 17 219
+ 9943 70
= 29639 29640
spec 29626 51 29627
spec 29641 29565 29642
subst 29609 29612 29465 29638 29643
refl 29606
law 29645
subst 29608 29600 29465 29644 29646
+ 1 29603
= 29604 29648
= 29602 1
* 1 29565
+ 52 29651
* 5 29569
+ 29610 29653
= 29654 1
+ 1 29651
+ 5 29653
= 29657 8
* 5 29619
+ 29470 59
= 29659 29660
spec 74 1 3613
spec 73 24211 29662
spec 29661 359 29663
refl 29656
law 29665
subst 29658 29651 29573 29664 29666
+ 1 29653
= 29654 29668
spec 53 1 3613
refl 29652
law 29671
subst 29669 52 1 29670 29672
subst 29655 29656 29574 29667 29673
* 5 219
+ 29610 59
= 29675 29676
spec 73 51 29662
spec 29677 29565 29678
subst 29650 29652 29574 29674 29679
refl 29601
law 29681
subst 29649 29599 29574 29680 29682
subst 29605 29606 29575 29647 29683
* 29568 1
+ 59 70
= 29685 29686
spec 80 1 3613
spec 79 5 29688
spec 29687 29566 29689
subst 29572 29601 29575 29684 29690
subst 29572 29575 29468 29598 29691
* 13 28045
* 29568 28076
= 29694 29685
= 28076 1
+ 29565 51
+ 29569 51
= 29698 1
+ 51 359
+ 24211 29700
+ 24218 219
+ 51 29619
= 29702 29703
+ 24342 8
+ 24342 1
+ 5 29706
= 29705 29707
all 29708
spec 34 24211 3613
spec 29709 51 29710
spec 29704 359 29711
+ 24211 24910
+ 750 51
+ 24218 29714
= 29715 29619
spec 24105 51 24106
refl 29713
law 29718
subst 29716 24910 29700 29717 29719
+ 29569 1
+ 24218 4844
= 29721 29722
+ 24342 5
+ 29724 1
= 29725 29705
all 29726
spec 23 24211 3613
spec 29727 359 29728
spec 29723 51 29729
subst 29699 29713 29701 29720 29730
subst 29699 29701 29566 29712 29731
s 29565
= 1 29698
+ 29565 0
s 29735
+ 29569 0
s 29737
= 29738 193
add0 29565
law 29740
refl 29736
law 29742
subst 29739 29735 29565 29741 29743
addS 29565 0
law 29745
subst 29699 29736 29733 29744 29746
refl 29697
law 29748
subst 29734 29697 29733 29747 29749
= 28076 193
= 28075 1
* 10459 359
* 29700 750
= 29754 1
+ 359 24211
spec 24105 24211 24106
+ 13045 24211
+ 8651 24218
+ 1 24218
= 29759 29760
refl 29758
law 29762
subst 29761 13045 359 15396 29763
* 29700 1
+ 55 18974
= 29765 29766
spec 8676 127 8677
spec 29767 359 29768
subst 29755 29758 29756 29764 29769
subst 29755 29756 29565 29757 29770
= 28075 23935
= 360 1
= 1 24910
= 24910 1
= 24529 193
refl 10502
law 29777
subst 29776 10501 127 15431 29778
addS 127 0
law 29780
subst 29775 10502 357 29779 29781
refl 10496
law 29783
subst 29774 10496 357 29782 29784
subst 29773 10496 10459 24913 29785
refl 28044
law 29787
subst 29772 357 10459 29786 29788
subst 29752 29753 29565 29771 29789
refl 28045
law 29791
subst 29751 28044 29565 29790 29792
subst 29696 29733 29697 29750 29793
subst 29696 29697 29566 29732 29794
refl 29693
law 29796
subst 29695 28045 29566 29795 29797
= 29436 28081
spec 18216 1 18217
refl 29432
law 29801
subst 29799 8 13 29800 29802
subst 29564 29693 29567 29798 29803
subst 29564 29567 29468 29692 29804
refl 29433
law 29806
subst 29563 29432 29468 29805 29807
subst 29463 29469 29461 29562 29808
subst 29462 29433 29461 29809 29807
+ 29458 29574
+ 25273 127
+ 29471 29812
+ 17 29813
+ 29814 29577
= 29815 1
+ 18541 29457
+ 29454 29817
+ 1 29818
+ 5 29819
+ 1088 29813
+ 29470 29821
+ 5 29822
+ 17 29823
= 29824 1
+ 5 29818
+ 1 29826
+ 17 29822
+ 5 29828
= 29829 8
= 29828 1
+ 5 29817
+ 29454 29832
+ 17 29821
+ 29470 29834
= 29835 29489
+ 17 9016
= 29837 23956
+ 5 113
= 29522 29839
all 29840
spec 34 5 3613
spec 29841 18541 29842
spec 29838 29457 29843
refl 29833
law 29845
subst 29836 29832 29459 29844 29846
+ 17 29489
+ 29470 25
= 29848 29849
spec 29841 29454 29842
spec 29850 29817 29851
subst 29831 29833 29460 29847 29852
refl 29827
law 29854
subst 29830 29826 29460 29853 29855
spec 29841 1 29842
spec 32 29818 29857
subst 29825 29827 29461 29856 29858
+ 29457 29574
+ 5 29860
+ 29813 29577
+ 17 29862
= 29863 25
= 29862 1
+ 18541 29456
+ 29454 29866
+ 1 29867
+ 29455 29868
+ 1088 29812
+ 29470 29870
+ 5 29871
+ 29471 29872
= 29873 1
+ 29455 29867
+ 1 29875
+ 29471 29871
+ 5 29877
= 29878 8
= 29877 1
+ 29455 29866
+ 29454 29881
+ 29471 29870
+ 29470 29883
= 29884 29489
+ 29471 9016
+ 29471 1
+ 1088 29887
= 29886 29888
+ 29507 1
+ 5 29890
= 29510 29891
all 29892
spec 34 29455 3613
spec 29893 18541 29894
spec 29889 29456 29895
refl 29882
law 29897
subst 29885 29881 29817 29896 29898
+ 29471 29489
+ 29470 29887
= 29900 29901
spec 29893 29454 29894
spec 29902 29866 29903
subst 29880 29882 29818 29899 29904
refl 29876
law 29906
subst 29879 29875 29818 29905 29907
+ 29471 8
+ 5 29887
= 29909 29910
spec 29893 1 29894
spec 29911 29867 29912
subst 29874 29876 29819 29908 29913
+ 29456 29574
+ 29455 29915
+ 29812 29577
+ 29471 29917
= 29918 29887
= 29917 1
+ 18541 112
+ 29454 29921
+ 1 29922
+ 486 29923
+ 1088 127
+ 29470 29925
+ 5 29926
+ 25273 29927
= 29928 1
+ 486 29922
+ 1 29930
+ 25273 29926
+ 5 29932
= 29933 8
= 29932 1
+ 486 29921
+ 29454 29936
+ 25273 29925
+ 29470 29938
= 29939 29489
+ 25273 9016
+ 1088 29504
= 29941 29942
+ 11522 8
+ 11522 1
+ 5 29945
= 29944 29946
all 29947
spec 34 486 3613
spec 29948 18541 29949
spec 29943 112 29950
refl 29937
law 29952
subst 29940 29936 29866 29951 29953
+ 25273 29489
+ 29470 29504
= 29955 29956
spec 29948 29454 29949
spec 29957 29921 29958
subst 29935 29937 29867 29954 29959
refl 29931
law 29961
subst 29934 29930 29867 29960 29962
+ 25273 8
+ 5 29504
= 29964 29965
spec 29948 1 29949
spec 29966 29922 29967
subst 29929 29931 29868 29963 29968
+ 112 29574
+ 486 29970
+ 127 29577
+ 25273 29972
= 29973 29504
= 29972 1
+ 112 29573
+ 1 29976
+ 127 29576
+ 5 29978
= 29979 8
= 29978 1
+ 112 18541
+ 29454 29982
+ 127 1088
+ 29470 29984
= 29985 29489
spec 10493 18541 10494
refl 29983
law 29988
subst 29986 29982 29921 29987 29989
+ 127 29489
+ 29470 128
= 29991 29992
+ 359 8
+ 5 2244
= 29994 29995
all 29996
spec 34 112 3613
spec 29997 29454 29998
spec 29993 18541 29999
subst 29981 29983 29922 29990 30000
refl 29977
law 30002
subst 29980 29976 29922 30001 30003
spec 29997 1 29998
spec 24904 29573 30005
subst 29975 29977 29923 30004 30006
refl 29971
law 30008
subst 29974 29970 29923 30007 30009
+ 29812 1
+ 25273 128
= 30011 30012
+ 11522 5
+ 30014 1
= 30015 29944
all 30016
spec 23 486 3613
spec 30017 112 30018
spec 30013 29574 30019
subst 29920 29971 29924 30010 30020
subst 29920 29924 29868 29969 30021
refl 29916
law 30023
subst 29919 29915 29868 30022 30024
+ 29813 1
+ 29471 30011
= 30026 30027
spec 29512 29456 29513
spec 30028 29574 30029
subst 29865 29916 29869 30025 30030
subst 29865 29869 29819 29914 30031
refl 29861
law 30033
subst 29864 29860 29819 30032 30034
+ 29814 1
+ 17 30026
= 30036 30037
spec 29524 29457 29525
spec 30038 29574 30039
subst 29816 29861 29820 30035 30040
subst 29816 29820 29461 29859 30041
+ 29458 28607
+ 29814 29446
= 30044 30036
= 29446 1
* 29566 1
* 29570 5
= 30048 1
* 29565 1
+ 55 30050
* 29569 5
+ 452 30052
= 30053 1
+ 1 30050
+ 5 30052
= 30056 8
= 30052 1
* 24211 1
+ 30059 18974
* 24218 5
+ 30061 23451
= 30062 1
+ 29454 18974
+ 29470 23451
= 30065 29489
refl 30064
law 30067
subst 30066 18974 18541 23938 30068
= 30062 24117
= 30061 1
* 127 18541
* 359 1088
= 30073 1
* 23615 359
* 486 1
* 5 18974
= 30076 30077
spec 85 127 24788
spec 30078 359 30079
* 9965 359
* 16941 750
= 30082 23935
spec 24323 1 24324
refl 30081
law 30085
subst 30083 9965 23615 30084 30086
= 1 30082
spec 24387 1 24388
spec 24801 359 30089
subst 30088 30081 30072 30090 30086
subst 30074 30081 30075 30087 30091
subst 30074 30075 29454 30080 30092
* 127 18974
* 359 23451
= 30095 18974
refl 30094
law 30097
subst 30096 18974 18541 23938 30098
spec 24402 1 24403
subst 30071 30094 30072 30099 30100
subst 30071 30072 29454 30093 30101
refl 30060
law 30103
subst 30070 30059 29454 30102 30104
subst 30063 30064 29573 30069 30105
* 29569 1
+ 24400 23934
= 30107 30108
* 29724 1
* 24342 1
+ 30111 59
= 30110 30112
all 30113
spec 80 24211 3613
spec 30114 359 30115
spec 30109 1 30116
subst 30058 30060 29573 30106 30117
refl 30055
law 30119
subst 30057 30050 29573 30118 30120
+ 1 30052
= 30053 30122
refl 30051
law 30124
subst 30123 55 1 10529 30125
subst 30054 30055 29574 30121 30126
* 29570 1
+ 55 30107
= 30128 30129
spec 8676 29565 8677
spec 30130 1 30131
subst 30049 30051 29574 30127 30132
= 29446 64
subst 30134 28045 29566 29795 29449
subst 30046 30047 29574 30133 30135
refl 30043
law 30137
subst 30045 28607 29574 30136 30138
+ 1 29446
= 29452 30140
= 29443 1
= 29443 10492
= 29442 1
= 29442 70
refl 29439
law 30146
subst 30145 28045 29566 29795 30147
subst 30144 29600 29465 29644 30148
refl 29440
law 30150
subst 30143 29439 29465 30149 30151
subst 30142 29492 29458 29528 30152
+ 29440 28607
refl 30154
law 30155
subst 30141 29440 29458 30153 30156
subst 29453 30043 29811 30139 30157
subst 29453 29811 29461 30042 30158
subst 29453 29461 29433 29810 30159
subst 29445 28607 17 29451 30160
subst 29438 29440 750 29441 30161
mp 29434 29435 30162
intro 30163
mp 29431 3613 30164
intro 30165
gen 30166
mp 29425 3613 30167
intro 30168
dne 30169
mp 29422 3613 30170
intro 30171
gen 30172
mp 707 29417 30173
intro 30174
dne 30175
mp 721 29411 30176
intro 30177
intro 30178
intro 30179
gen 30180
gen 30181
gen 30182
gen 30183
gen 30184
mp 731 29404 30185
intro 30186
* 878 386
+ 112 30188
= 30189 1
* 1 1921
* 1 11025
* 112 112
* 17 30193
* 1 30194
+ 17 11025
+ 5 30196
+ 30195 30197
+ 30192 30198
+ 30191 30199
+ 64 30200
* 5 386
+ 30202 112
* 30203 357
+ 30204 17
= 1 30205
= 30205 1
+ 30195 30196
+ 30192 30208
+ 30191 30209
+ 64 30210
+ 30211 5
* 5 24244
* 5 11046
* 127 127
* 112 30215
* 5 30216
+ 112 11046
+ 30217 30218
+ 30214 30219
+ 30213 30220
+ 2139 30221
+ 30222 17
= 30223 1
+ 30210 5
+ 64 30225
+ 30221 17
+ 2139 30227
= 30228 11152
= 30227 1
+ 30209 5
+ 30191 30231
+ 30220 17
+ 30213 30233
+ 30213 1
= 30234 30235
= 30233 1
+ 30208 5
+ 30192 30238
+ 30219 17
+ 30214 30240
+ 30214 1
= 30241 30242
= 30240 1
+ 30196 5
+ 30195 30245
+ 30218 17
+ 30217 30247
+ 30217 1
= 30248 30249
= 30247 1
+ 17 11077
+ 112 25
+ 17 113
= 30253 30254
spec 24905 5 24906
spec 30255 11025 30256
+ 11025 5
+ 17 30258
+ 11046 17
+ 112 30260
= 30261 113
+ 1 11046
= 11091 30263
spec 15 11025 3613
spec 30264 5 30265
refl 30259
law 30267
subst 30262 30258 11077 30266 30268
+ 30218 1
+ 112 11091
= 30270 30271
spec 24922 11025 24923
spec 30272 5 30273
subst 30251 30259 30252 30269 30274
subst 30251 30252 30197 30257 30275
refl 30246
law 30277
subst 30250 30245 30197 30276 30278
+ 30219 1
+ 30217 30270
= 30280 30281
* 359 359
* 127 30283
* 17 30284
+ 30285 5
+ 30286 1
+ 30285 8
= 30287 30288
all 30289
spec 23 30195 3613
spec 30290 30196 30291
spec 30282 5 30292
subst 30244 30246 30198 30279 30293
refl 30239
law 30295
subst 30243 30238 30198 30294 30296
+ 30220 1
+ 30214 30280
= 30298 30299
+ 24223 1
+ 24212 8
= 30301 30302
all 30303
spec 23 30192 3613
spec 30304 30208 30305
spec 30300 5 30306
subst 30237 30239 30199 30297 30307
refl 30232
law 30309
subst 30236 30231 30199 30308 30310
+ 30221 1
+ 30213 30298
= 30312 30313
* 17 1009
+ 30315 5
+ 30316 1
+ 30315 8
= 30317 30318
all 30319
spec 23 30191 3613
spec 30320 30209 30321
spec 30314 5 30322
subst 30230 30232 30200 30311 30323
refl 30226
law 30325
subst 30229 30225 30200 30324 30326
+ 30222 1
+ 2139 30312
= 30328 30329
+ 30258 1
= 30331 11088
all 30332
spec 23 64 3613
spec 30333 30210 30334
spec 30330 5 30335
subst 30224 30226 30201 30327 30336
= 30205 42
= 30204 1
+ 30192 17
+ 64 30340
* 30341 10456
+ 30214 112
+ 2139 30343
* 30344 10459
= 30345 1
+ 64 30191
+ 30347 30209
+ 2139 30213
+ 30349 1
+ 2139 30235
= 30350 30351
spec 30333 30191 30334
spec 30352 30209 30353
* 64 10456
* 30340 10456
+ 30355 30356
* 2139 10459
* 30343 10459
+ 30358 30359
= 30360 1
+ 30347 30356
+ 30349 30359
= 30363 30350
= 30359 1
+ 30192 30195
+ 30366 30196
+ 30214 30217
+ 30368 1
+ 30214 30249
= 30369 30370
spec 30304 30195 30305
spec 30371 30196 30372
* 30192 10456
* 17 10456
+ 30374 30375
* 30214 10459
* 112 10459
+ 30377 30378
= 30379 1
+ 30366 30375
+ 30368 30378
= 30382 30369
= 30378 1
+ 9943 11025
+ 9945 11046
= 30386 30263
refl 30385
law 30388
subst 30387 9943 17 9951 30389
spec 9963 112 9970
subst 30384 30385 30196 30390 30391
refl 30381
law 30393
subst 30383 30375 30196 30392 30394
+ 1 30378
= 30379 30396
= 30377 1
* 30192 51
* 30192 112
+ 30399 30400
* 30214 51
* 30214 127
+ 30402 30403
= 30404 1
+ 30192 30400
+ 30214 30403
= 30407 30242
= 30403 1
* 11025 112
* 1 30410
* 11046 127
* 5 30412
= 30413 59
* 11046 1
* 112 9965
= 30415 30416
spec 24273 112 24274
spec 30417 112 30418
refl 30411
law 30420
subst 30414 30410 30194 30419 30421
* 30214 1
* 5 30415
= 30423 30424
spec 85 11025 24788
spec 30425 112 30426
subst 30409 30411 30195 30422 30427
refl 30406
law 30429
subst 30408 30400 30195 30428 30430
+ 1 30403
= 30404 30432
spec 53 30192 3613
refl 30401
law 30435
subst 30433 30399 30192 30434 30436
subst 30405 30406 30366 30431 30437
* 30214 219
+ 30402 30423
= 30439 30440
* 24212 8
* 24212 5
* 24212 1
+ 30443 30444
= 30442 30445
all 30446
spec 74 30192 3613
spec 30447 51 30448
spec 30441 112 30449
subst 30398 30401 30366 30438 30450
refl 30376
law 30452
subst 30397 30374 30366 30451 30453
subst 30380 30381 30367 30395 30454
* 30343 1
+ 30423 313
= 30456 30457
* 24223 1
+ 30444 59
= 30459 30460
all 30461
spec 80 30192 3613
spec 30462 17 30463
spec 30458 10456 30464
subst 30365 30376 30367 30455 30465
subst 30365 30367 30209 30373 30466
refl 30362
law 30468
subst 30364 30356 30209 30467 30469
+ 1 30359
= 30360 30471
= 30358 1
* 64 51
* 64 112
+ 30474 30475
* 2139 51
* 2139 127
+ 30477 30478
= 30479 1
+ 64 30475
+ 2139 30478
= 30482 11152
* 2139 1
* 5 70
= 30484 30485
spec 85 5 24788
spec 30486 112 30487
refl 30481
law 30489
subst 30483 30475 30191 30488 30490
+ 1 30478
= 30479 30492
spec 53 64 3613
refl 30476
law 30495
subst 30493 30474 64 30494 30496
subst 30480 30481 30347 30491 30497
* 2139 219
+ 30477 30484
= 30499 30500
* 11025 8
* 11025 5
* 11025 1
+ 30503 30504
= 30502 30505
all 30506
spec 74 64 3613
spec 30507 51 30508
spec 30501 112 30509
subst 30473 30476 30347 30498 30510
refl 30357
law 30512
subst 30472 30355 30347 30511 30513
subst 30361 30362 30348 30470 30514
* 30344 1
+ 30484 30456
= 30516 30517
* 30258 1
+ 30504 59
= 30519 30520
all 30521
spec 80 64 3613
spec 30522 30340 30523
spec 30518 10456 30524
subst 30346 30357 30348 30515 30525
subst 30346 30348 30211 30354 30526
* 30341 231
* 30344 357
= 30529 30516
refl 30528
law 30531
subst 30530 231 10456 10515 30532
* 1 357
= 30204 30534
= 30203 1
+ 64 30192
+ 30537 17
+ 2139 30214
+ 30539 1
+ 2139 30242
= 30540 30541
spec 30333 30192 30334
spec 30542 17 30543
= 30203 10450
= 30202 1
* 1 11077
* 5 25
+ 2139 59
= 30548 30549
spec 73 5 29662
spec 30550 11025 30551
= 30202 59
= 386 1
= 386 42
spec 24792 17 24793
refl 687
law 30557
subst 30555 279 11025 30556 30558
subst 30554 30258 11077 30266 30559
refl 690
law 30561
subst 30553 687 11077 30560 30562
subst 30546 30547 30537 30552 30563
refl 691
law 30565
subst 30545 690 30537 30564 30566
subst 30536 30538 30341 30544 30567
refl 692
law 30569
subst 30535 691 30341 30568 30570
subst 30339 30528 30342 30533 30571
subst 30339 30342 30211 30527 30572
refl 693
law 30574
subst 30338 692 30211 30573 30575
subst 30207 30212 30201 30337 30576
subst 30206 693 30201 30577 30575
+ 30195 11077
+ 30192 30579
+ 30191 30580
+ 64 30581
+ 17 30582
+ 17 11046
+ 30217 30584
+ 30214 30585
+ 30213 30586
+ 2139 30587
+ 112 30588
= 30589 1
+ 17 30581
+ 64 30591
+ 112 30587
+ 2139 30593
= 30594 11152
= 30593 1
+ 17 30580
+ 30191 30597
+ 112 30586
+ 30213 30599
= 30600 30235
= 30599 1
+ 17 30579
+ 30192 30603
+ 112 30585
+ 30214 30605
= 30606 30242
= 30605 1
+ 30195 30252
+ 112 30584
+ 30217 30610
= 30611 30249
refl 30609
law 30613
subst 30612 30252 30197 30257 30614
+ 112 30249
+ 30217 113
= 30616 30617
spec 24905 30195 24906
spec 30618 11077 30619
subst 30608 30609 30198 30615 30620
refl 30604
law 30622
subst 30607 30603 30198 30621 30623
+ 112 30242
+ 30214 113
= 30625 30626
spec 24905 30192 24906
spec 30627 30579 30628
subst 30602 30604 30199 30624 30629
refl 30598
law 30631
subst 30601 30597 30199 30630 30632
+ 112 30235
+ 30213 113
= 30634 30635
spec 24905 30191 24906
spec 30636 30580 30637
subst 30596 30598 30200 30633 30638
refl 30592
law 30640
subst 30595 30591 30200 30639 30641
+ 112 11152
+ 2139 113
= 30643 30644
spec 24905 64 24906
spec 30645 30581 30646
subst 30590 30592 30201 30642 30647
= 30189 113
= 30188 1
+ 1 1209
+ 51 30651
* 30652 11077
+ 5 1969
+ 51 30654
* 30655 30584
= 30656 1
+ 30191 30366
+ 64 30658
+ 11077 30659
+ 30213 30368
+ 2139 30661
+ 30584 30662
= 30663 1
+ 30195 11025
+ 30192 30665
+ 30191 30666
+ 64 30667
+ 5 30668
+ 30217 11046
+ 30214 30670
+ 30213 30671
+ 2139 30672
+ 17 30673
= 30674 1
+ 5 30667
+ 64 30676
+ 17 30672
+ 2139 30678
= 30679 11152
= 30678 1
+ 5 30666
+ 30191 30682
+ 17 30671
+ 30213 30684
= 30685 30235
= 30684 1
+ 5 30665
+ 30192 30688
+ 17 30670
+ 30214 30690
= 30691 30242
+ 17 30249
+ 30217 25
= 30693 30694
spec 29841 30195 29842
spec 30695 11025 30696
refl 30689
law 30698
subst 30692 30688 30579 30697 30699
+ 17 30242
+ 30214 25
= 30701 30702
spec 29841 30192 29842
spec 30703 30665 30704
subst 30687 30689 30580 30700 30705
refl 30683
law 30707
subst 30686 30682 30580 30706 30708
+ 17 30235
+ 30213 25
= 30710 30711
spec 29841 30191 29842
spec 30712 30666 30713
subst 30681 30683 30581 30709 30714
refl 30677
law 30716
subst 30680 30676 30581 30715 30717
+ 17 11152
+ 2139 25
= 30719 30720
spec 29841 64 29842
spec 30721 30667 30722
subst 30675 30677 30582 30718 30723
+ 11025 30659
+ 5 30725
+ 11046 30662
+ 17 30727
= 30728 25
= 30727 1
+ 11025 30658
+ 64 30731
+ 11046 30661
+ 2139 30733
= 30734 11152
= 30733 1
+ 11025 30366
+ 30191 30737
+ 11046 30368
+ 30213 30739
= 30740 30235
= 30739 1
+ 11025 30195
+ 30192 30743
+ 11046 30217
+ 30214 30745
= 30746 30242
spec 30264 30195 30265
refl 30744
law 30749
subst 30747 30743 30665 30748 30750
+ 11046 30242
+ 30214 11091
= 30752 30753
+ 24211 8
+ 24211 1
+ 5 30756
= 30755 30757
all 30758
spec 34 11025 3613
spec 30759 30192 30760
spec 30754 30195 30761
subst 30742 30744 30666 30751 30762
refl 30738
law 30764
subst 30741 30737 30666 30763 30765
+ 11046 30235
+ 30213 11091
= 30767 30768
spec 30759 30191 30760
spec 30769 30366 30770
subst 30736 30738 30667 30766 30771
refl 30732
law 30773
subst 30735 30731 30667 30772 30774
+ 11046 11152
+ 2139 11091
= 30776 30777
spec 30759 64 30760
spec 30778 30658 30779
subst 30730 30732 30668 30775 30780
refl 30726
law 30782
subst 30729 30725 30668 30781 30783
+ 30584 1
+ 17 11091
= 30785 30786
spec 29524 11025 29525
spec 30787 30659 30788
subst 30664 30726 30669 30784 30789
subst 30664 30669 30582 30724 30790
* 30651 11077
+ 11108 30792
* 51 30584
* 30654 30584
+ 30794 30795
= 30796 1
+ 11077 30792
+ 30584 30795
= 30799 30785
= 30795 1
+ 30191 30195
+ 30537 30802
+ 30213 30217
+ 30539 30804
= 30805 1
+ 30192 30802
+ 64 30807
+ 30214 30804
+ 2139 30809
= 30810 11152
+ 30214 30235
+ 30213 30242
= 30812 30813
+ 24212 1
+ 5 30815
= 30302 30816
all 30817
spec 34 30192 3613
spec 30818 30191 30819
spec 30814 30195 30820
refl 30808
law 30822
subst 30811 30807 30658 30821 30823
spec 30542 30802 30543
subst 30806 30808 30659 30824 30825
* 1209 11077
+ 30547 30827
* 5 30584
* 1969 30584
+ 30829 30830
= 30831 1
+ 30537 30827
+ 30539 30830
= 30834 30540
= 30830 1
* 1209 5
* 1209 11025
+ 30837 30838
* 1969 17
* 1969 11046
+ 30840 30841
= 30842 1
+ 30191 30838
+ 30213 30841
= 30845 30235
= 30841 1
* 112 11025
* 1 30848
* 127 11046
* 5 30850
= 30851 59
= 30850 1
* 279 112
* 385 127
= 30855 23615
refl 30854
law 30857
subst 30856 279 11025 30556 30858
= 1 30855
* 385 1
* 127 313
= 30861 30862
spec 24802 17 24803
spec 30863 112 30864
subst 30860 30854 30848 30865 30858
subst 30853 30854 30410 30859 30866
subst 30853 30410 30194 30419 30867
refl 30849
law 30869
subst 30852 30848 30194 30868 30870
spec 24787 11025 24789
subst 30847 30849 30195 30871 30872
refl 30844
law 30874
subst 30846 30838 30195 30873 30875
+ 1 30841
= 30842 30877
= 30840 1
* 1 148
* 5 146
= 30881 59
spec 24792 5 24793
refl 30880
law 30884
subst 30882 148 1921 30883 30885
spec 24787 5 24789
subst 30879 30880 30191 30886 30887
refl 30839
law 30889
subst 30878 30837 30191 30888 30890
subst 30843 30844 30802 30876 30891
* 1969 25
+ 30840 24785
= 30893 30894
* 20046 8
* 20046 5
* 20046 1
+ 30897 30898
= 30896 30899
all 30900
spec 74 1209 3613
spec 30901 5 30902
spec 30895 11025 30903
subst 30836 30839 30802 30892 30904
refl 30833
law 30906
subst 30835 30827 30802 30905 30907
+ 1 30830
= 30831 30909
refl 30828
law 30911
subst 30910 30547 30537 30552 30912
subst 30832 30833 30803 30908 30913
* 30654 1
+ 59 24785
= 30915 30916
spec 79 1209 29688
spec 30917 11077 30918
subst 30801 30828 30803 30914 30919
subst 30801 30803 30659 30826 30920
refl 30798
law 30922
subst 30800 30792 30659 30921 30923
+ 1 30795
= 30796 30925
= 30794 1
* 51 11046
+ 9914 30928
= 30929 1
+ 17 30928
= 30931 25
spec 56 11025 3613
refl 11121
law 30934
subst 30932 11117 11025 30933 30935
+ 1 30928
= 30929 30937
refl 11118
law 30939
subst 30938 452 5 14140 30940
subst 30930 11121 11077 30936 30941
* 51 25
+ 9914 55
= 30943 30944
spec 10841 5 10842
spec 30945 11025 30946
subst 30927 11118 11077 30942 30947
refl 30793
law 30949
subst 30926 11108 11077 30948 30950
subst 30797 30798 30660 30924 30951
* 30655 1
+ 55 30915
= 30953 30954
spec 8676 30651 8677
spec 30955 11077 30956
subst 30657 30793 30660 30952 30957
subst 30657 30660 30582 30791 30958
* 30652 687
* 30655 386
= 30961 30953
refl 30960
law 30963
subst 30962 687 11077 30560 30964
* 1 386
= 30188 30966
= 878 1
+ 30651 51
+ 30654 51
= 30970 1
+ 51 1209
+ 1 30972
spec 10466 1209 10468
+ 1209 51
+ 1 30975
+ 1969 51
+ 5 30977
= 30978 8
+ 1 1969
= 20041 30980
spec 15 1209 3613
spec 30981 51 30982
refl 30976
law 30984
subst 30979 30975 30972 30983 30985
+ 30654 1
+ 5 20041
= 30987 30988
spec 22 1209 10482
spec 30989 51 30990
subst 30971 30976 30973 30986 30991
subst 30971 30973 30652 30974 30992
s 30651
= 1 30970
+ 30651 0
s 30996
+ 30654 0
s 30998
= 30999 193
add0 30651
law 31001
refl 30997
law 31003
subst 31000 30996 30651 31002 31004
addS 30651 0
law 31006
subst 30971 30997 30994 31005 31007
refl 30969
law 31009
subst 30995 30969 30994 31008 31010
= 878 193
= 365 1
* 10456 1
* 10459 5
= 31015 1
+ 55 313
+ 452 395
= 31018 1
+ 1 313
+ 5 395
= 31021 8
refl 31020
law 31023
subst 31022 313 1209 24794 31024
+ 1 395
= 31018 31026
refl 31017
law 31028
subst 31027 55 1 10529 31029
subst 31019 31020 30651 31025 31030
* 10459 1
+ 55 9965
= 31032 31033
spec 8676 112 8677
spec 31034 1 31035
subst 31016 31017 30651 31031 31036
= 365 64
refl 236
law 31039
subst 31038 231 10456 10515 31040
subst 31013 31014 30651 31037 31041
refl 686
law 31043
subst 31012 236 30651 31042 31044
subst 30968 30994 30969 31011 31045
subst 30968 30969 30652 30993 31046
refl 688
law 31048
subst 30967 686 30652 31047 31049
subst 30650 30960 30653 30965 31050
subst 30650 30653 30582 30959 31051
refl 689
law 31053
subst 30649 688 30582 31052 31054
subst 30190 30583 30201 30648 31055
subst 30190 30201 693 30578 31056
gen 31057
gen 31058
gen 31059
gen 31060
mp 698 30187 31061
intro 31062
imp 253 29007
all 31064
imp 31065 89
all 31066
imp 31067 89
imp 204 31068
all 31069
spec 31069 1 3613
mp 92 31071 20465
intro 31072
imp 235 29007
all 31074
imp 31075 89
all 31076
imp 31077 89
imp 336 31078
imp 31069 31079
all 31080
imp 14410 676
all 31082
imp 31083 89
all 31084
imp 31085 89
imp 97 31086
ind 31069
* 6 112
s 31089
* 31090 1
* 472 0
s 31092
= 31091 31093
imp 31094 89
all 31095
imp 31096 89
imp 14410 31097
all 31098
spec 31084 0 3613
mp 31099 31100 14434
intro 31101
intro 31102
mp 31087 31088 31103
spec 28566 5 28567
mp 102 31105 28569
mp 336 31106 3613
mp 204 3613 31107
= 7 357
imp 31109 89
all 31110
imp 31111 89
* 28076 17
s 31113
= 29017 31114
imp 31115 89
all 31116
imp 31117 89
imp 31112 31118
all 31119
imp 31120 89
all 31121
imp 31122 89
* 630 5
= 31124 29203
imp 31125 89
all 31126
imp 31127 89
imp 31128 89
all 31129
* 752 5
= 31131 29214
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
all 31136
imp 31137 89
imp 278 31138
imp 14674 31139
imp 28074 31140
imp 2230 31141
imp 16456 28120
imp 223 31143
all 31144
* 897 5
s 29239
= 31146 31147
imp 31148 89
all 31149
imp 31150 89
imp 31151 89
all 31152
imp 31153 89
imp 336 31154
imp 17270 31155
imp 31145 31156
imp 1451 31157
all 31158
= 59 902
imp 31160 89
all 31161
imp 31162 89
imp 614 31163
imp 223 31164
all 31165
* 930 5
* 27380 1
s 31168
= 31167 31169
imp 31170 89
all 31171
imp 31172 89
imp 31173 89
all 31174
imp 31175 89
imp 336 31176
imp 625 31177
imp 31166 31178
imp 2731 31179
all 31180
all 31181
spec 646 112 3613
spec 31182 17 31183
spec 31159 17 31184
spec 31142 5 31185
mp 610 31186 3613
mp 621 31187 3613
mp 17908 31188 17934
mp 952 31189 3613
= 7 360
imp 31191 89
all 31192
imp 31193 89
* 29344 17
s 31195
= 29372 31196
imp 31197 89
all 31198
imp 31199 89
imp 31194 31200
all 31201
imp 31202 89
all 31203
imp 31204 89
= 7 1001
imp 31206 89
all 31207
imp 31208 89
* 28319 1
* 28350 17
s 31211
= 31210 31212
imp 31213 89
all 31214
imp 31215 89
imp 31209 31216
all 31217
imp 31218 89
all 31219
imp 31220 89
* 127 31196
+ 31222 17
* 29344 31223
s 31224
= 29372 31225
imp 31226 89
all 31227
imp 31228 89
imp 31194 31229
all 31230
* 17 29203
+ 31232 1
spec 31219 31233 3613
* 930 1
= 31235 5
imp 31236 89
all 31237
imp 31238 89
s 29446
* 29066 31240
* 112 31240
+ 31242 5
* 28076 31243
s 31244
= 1 31225
* 29344 1
s 31247
* 127 31248
+ 31249 1
* 29344 31250
s 31251
* 29346 31248
= 31252 31253
* 28350 1
s 31255
* 5 31256
+ 31257 1
* 28350 31258
s 31259
* 28350 5
s 31261
* 31262 31256
= 31260 31263
all 31264
spec 657 28076 3613
spec 31265 112 31266
spec 31254 5 31267
refl 31245
law 31269
subst 31246 31245 31241 31268 31270
imp 2569 89
* 29346 31196
= 29372 31273
imp 31274 89
all 31275
imp 31276 89
* 28350 359
s 31278
= 31235 31279
imp 31280 89
all 31281
imp 31282 89
* 31279 5
= 31235 31284
imp 31285 89
all 31286
imp 31287 89
imp 31283 31288
= 29296 17
imp 31290 89
all 31291
imp 31292 89
= 29296 69
imp 31294 89
all 31295
imp 31296 89
imp 31293 31297
all 31298
* 193 750
s 31300
spec 540 31301 3613
spec 31299 29066 31302
spec 31289 31240 31303
= 31210 31279
imp 31305 89
all 31306
imp 31307 89
imp 15760 31308
spec 31309 1 3613
spec 210 1 3613
spec 209 127 31311
spec 217 1 3613
spec 216 127 31313
mp 31194 31314 3613
mp 2296 31312 31315
mp 31272 31316 3613
mp 394 31310 31317
mp 29376 31304 31318
mp 31277 3613 31319
intro 31320
* 28350 112
s 31322
* 31279 31323
= 31210 31324
imp 31325 89
all 31326
imp 31327 89
subst 1748 1 127 3613 11645
* 1001 902
s 31330
* 31331 1
= 31332 5
imp 31333 89
all 31334
imp 31335 89
* 31240 29066
= 1 31273
* 29346 1
* 1 29346
= 31339 31340
spec 66 29066 3613
spec 31341 31240 31342
refl 31241
law 31344
subst 31338 31241 31337 31343 31345
* 27350 1
= 31347 31196
imp 31348 89
all 31349
imp 31350 89
= 31332 31323
imp 31352 89
all 31353
imp 31354 89
* 31323 5
= 31332 31356
imp 31357 89
all 31358
imp 31359 89
imp 31355 31360
* 3148 935
s 31362
* 31363 1
= 31364 17
imp 31365 89
all 31366
imp 31367 89
= 31364 69
imp 31369 89
all 31370
imp 31371 89
imp 31368 31372
all 31373
spec 540 27321 3613
spec 31374 31240 31375
spec 31361 29066 31376
* 27321 17
= 31378 31240
spec 31349 17 3613
mp 31379 31380 3613
intro 31381
mp 31351 31377 31382
subst 31336 31337 31241 31346 31383
subst 31328 127 1 31329 31384
mp 31277 3613 31385
intro 31386
mp 31272 31321 31387
intro 31388
dne 31389
subst 31239 31241 31245 31271 31390
intro 31391
gen 31392
mp 31231 31234 31393
intro 31394
mp 31221 3613 31395
intro 31396
gen 31397
mp 31127 3613 31398
intro 31399
dne 31400
mp 31205 3613 31401
intro 31402
gen 31403
mp 31130 31190 31404
intro 31405
dne 31406
mp 31123 3613 31407
intro 31408
gen 31409
mp 31067 31108 31410
intro 31411
dne 31412
intro 31413
intro 31414
gen 31415
mp 31081 31104 31416
mp 31070 31073 31417
intro 31418
intro 31419
gen 31420
gen 31421
mp 685 31063 31422
intro 31423
s 148
* 17 31425
+ 31426 5
* 112 31427
s 31428
= 31429 1
* 17 17
* 5 31431
* 1 31432
+ 11262 2139
+ 31433 31434
+ 51 31435
s 279
* 31437 31425
= 1 31438
= 31438 1
+ 51 2139
+ 51 11262
* 31441 31442
+ 51 11025
+ 51 1921
* 31444 31445
= 31446 1
+ 31433 2139
+ 31442 31448
* 5 30194
+ 31450 11025
+ 31445 31451
= 31452 1
+ 11262 31448
+ 51 31454
+ 1921 31451
+ 51 31456
= 31457 219
+ 31450 1
+ 1921 31459
+ 31450 9892
= 31460 31461
+ 24244 8
+ 5 24316
= 31463 31464
all 31465
spec 34 11262 3613
spec 31466 31433 31467
spec 31462 2139 31468
refl 31455
law 31470
subst 31458 31454 31435 31469 31471
+ 31445 1
+ 51 9892
= 31473 31474
spec 10807 11262 10808
spec 31475 31448 31476
subst 31453 31455 31436 31472 31477
* 51 31442
* 2139 31442
+ 31479 31480
* 51 31445
* 11025 31445
+ 31482 31483
= 31484 1
+ 31442 31480
+ 31445 31483
= 31487 31473
= 31483 1
+ 2139 31433
spec 11154 31433 11155
* 2139 11262
+ 30477 31492
* 11025 51
* 11025 1921
+ 31494 31495
= 31496 1
+ 2139 31492
+ 11025 31495
= 31499 11043
= 31495 1
* 1 31431
* 5 31502
* 5 30193
* 17 31504
= 31505 1
* 64 31431
spec 30486 31431 30487
* 59 31431
* 69 30193
* 1 30193
= 31510 31511
spec 66 5 3613
spec 20556 1 31513
refl 31509
law 31515
subst 31512 59 64 31514 31516
= 1 31510
* 148 1
* 112 59
= 31519 31520
all 31521
spec 86 5 3613
spec 31522 1 31523
spec 84 31431 31524
subst 31518 31509 31503 31525 31516
subst 31506 31509 31507 31517 31526
subst 31506 31507 31433 31508 31527
* 17 11262
* 5 31529
* 112 1921
* 17 31531
= 31532 70
= 31531 1
* 11262 17
* 1921 1
* 5 313
= 31536 31537
spec 85 17 24788
spec 31538 17 31539
* 70 17
* 148 112
= 31542 1209
refl 31541
law 31544
subst 31543 70 11262 20558 31545
= 1 31542
spec 24273 1 24274
spec 31521 17 31548
subst 31547 31541 31529 31549 31545
subst 31534 31541 31535 31546 31550
subst 31534 31535 31502 31540 31551
refl 31530
law 31553
subst 31533 31529 31502 31552 31554
* 17 313
= 30504 31556
spec 31522 17 31523
spec 31557 11262 31558
subst 31501 31530 31503 31555 31559
subst 31501 31503 31433 31528 31560
refl 31498
law 31562
subst 31500 31492 31433 31561 31563
+ 1 31495
= 31496 31565
spec 53 2139 3613
refl 31493
law 31568
subst 31566 30477 2139 31567 31569
subst 31497 31498 31490 31564 31570
* 11025 219
+ 31494 30504
= 31572 31573
* 11046 8
* 11046 5
+ 31576 30415
= 31575 31577
all 31578
spec 74 2139 3613
spec 31579 51 31580
spec 31574 11262 31581
subst 31489 31493 31490 31571 31582
subst 31489 31490 31448 31491 31583
refl 31486
law 31585
subst 31488 31480 31448 31584 31586
+ 1 31483
= 31484 31588
= 31482 1
* 51 11262
+ 10821 31591
* 51 1921
+ 10821 31593
= 31594 1
+ 51 31591
+ 51 31593
= 31597 219
spec 56 11262 3613
refl 31596
law 31600
subst 31598 31591 11262 31599 31601
+ 1 31593
= 31594 31603
refl 31592
law 31605
subst 31604 10821 51 10832 31606
subst 31595 31596 31442 31602 31607
spec 10837 11262 10843
subst 31590 31592 31442 31608 31609
refl 31481
law 31611
subst 31589 31479 31442 31610 31612
subst 31485 31486 31449 31587 31613
* 31444 1
+ 55 30504
= 31615 31616
spec 8676 2139 8677
spec 31617 31442 31618
subst 31447 31481 31449 31614 31619
subst 31447 31449 31436 31478 31620
* 31441 648
* 31444 31425
= 31623 31615
= 31425 1
+ 11262 51
+ 1 1921
= 9892 31627
spec 15 11262 3613
spec 31628 51 31629
s 11262
+ 1921 51
= 1 31632
= 31632 1
+ 11262 0
s 31635
+ 1921 0
s 31637
= 31638 193
add0 11262
law 31640
refl 31636
law 31642
subst 31639 31635 11262 31641 31643
addS 11262 0
law 31645
subst 31634 31636 31631 31644 31646
refl 31626
law 31648
subst 31633 31626 31631 31647 31649
= 31425 193
refl 648
law 31652
subst 31651 70 11262 20558 31653
subst 31625 31631 31626 31650 31654
subst 31625 31626 31442 31630 31655
refl 31622
law 31657
subst 31624 648 31442 31656 31658
* 1 31425
= 31438 31660
= 31437 1
+ 2139 51
spec 11154 51 11155
s 2139
+ 11025 51
= 1 31666
= 31666 1
+ 2139 0
s 31669
+ 11025 0
s 31671
= 31672 193
add0 2139
law 31674
refl 31670
law 31676
subst 31673 31669 2139 31675 31677
addS 2139 0
law 31679
subst 31668 31670 31665 31678 31680
refl 31663
law 31682
subst 31667 31663 31665 31681 31683
= 31437 193
refl 653
law 31686
subst 31685 69 2139 11160 31687
subst 31662 31665 31663 31684 31688
subst 31662 31663 31441 31664 31689
refl 654
law 31691
subst 31661 653 31441 31690 31692
subst 31440 31622 31443 31659 31693
subst 31440 31443 31436 31621 31694
subst 31439 654 31436 31695 31692
+ 31435 51
+ 1921 11025
+ 31450 31698
+ 31699 51
= 31700 1
+ 51 31434
+ 31433 31702
+ 31450 219
+ 51 31459
= 31704 31705
* 17 30216
+ 31707 8
+ 31707 1
+ 5 31709
= 31708 31710
all 31711
spec 34 31433 3613
spec 31712 51 31713
spec 31706 31434 31714
+ 31434 51
+ 31433 31716
+ 31698 51
+ 31450 31718
= 31719 31459
= 31718 1
+ 11262 31441
+ 1921 219
= 31723 31474
spec 31466 51 31467
spec 31724 2139 31725
+ 11262 31663
+ 1921 31666
= 31728 9892
refl 31727
law 31730
subst 31729 31663 31441 31664 31731
+ 31698 1
+ 1921 11043
= 31733 31734
+ 24244 5
+ 31736 1
= 31737 31463
all 31738
spec 23 11262 3613
spec 31739 2139 31740
spec 31735 51 31741
subst 31721 31727 31722 31732 31742
subst 31721 31722 31702 31726 31743
refl 31717
law 31745
subst 31720 31716 31702 31744 31746
+ 31699 1
+ 31450 31733
= 31748 31749
+ 31707 5
+ 31751 1
= 31752 31708
all 31753
spec 23 31433 3613
spec 31754 31434 31755
spec 31750 51 31756
subst 31701 31717 31703 31747 31757
subst 31701 31703 31436 31715 31758
s 31435
= 1 31700
+ 31435 0
s 31762
+ 31699 0
s 31764
= 31765 193
add0 31435
law 31767
refl 31763
law 31769
subst 31766 31762 31435 31768 31770
addS 31435 0
law 31772
subst 31701 31763 31760 31771 31773
refl 31697
law 31775
subst 31761 31697 31760 31774 31776
= 31429 193
= 31428 1
* 1 2139
+ 31780 5
+ 1 31781
* 17 31782
* 5 11025
+ 31784 17
+ 5 31785
* 112 31786
= 31787 1
* 17 31781
+ 70 31789
* 112 31785
+ 148 31791
= 31792 1
+ 11262 31789
+ 1921 31791
= 31795 9892
= 31791 1
* 17 31780
+ 31798 69
* 112 31784
+ 31800 279
= 31801 1
+ 31433 69
+ 31450 279
= 31804 31459
refl 31803
law 31806
subst 31805 69 2139 11160 31807
= 31801 11244
= 31800 1
* 17 2139
* 1 31811
* 5 30848
= 31813 59
= 30848 1
* 2139 17
spec 31557 17 31558
* 69 17
= 30854 1209
refl 31818
law 31820
subst 31819 69 2139 11160 31821
= 1 30854
* 279 1
* 112 70
= 31824 31825
spec 24273 5 24274
spec 31826 17 31827
subst 31823 31818 31811 31828 31821
subst 31815 31818 31816 31822 31829
subst 31815 31816 31432 31817 31830
refl 31812
law 31832
subst 31814 31811 31432 31831 31833
* 11262 2139
spec 31538 2139 31539
* 70 2139
* 148 11025
= 31838 30192
refl 31837
law 31840
subst 31839 70 11262 20558 31841
= 1 31838
spec 31521 2139 31548
subst 31843 31837 31798 31844 31841
subst 31810 31837 31835 31842 31845
subst 31810 31835 31812 31836 31846
subst 31810 31812 31433 31834 31847
refl 31799
law 31849
subst 31809 31798 31433 31848 31850
subst 31802 31803 31448 31808 31851
+ 31784 1
* 112 31853
+ 31800 313
= 31854 31855
spec 9968 31780 9969
spec 31856 5 31857
subst 31797 31799 31448 31852 31858
refl 31794
law 31860
subst 31796 31789 31448 31859 31861
+ 1 31791
= 31792 31863
refl 31790
law 31865
subst 31864 70 11262 20558 31866
subst 31793 31794 31454 31862 31867
spec 9968 1 9969
spec 29625 31781 31869
subst 31788 31790 31454 31868 31870
subst 31788 31454 31435 31469 31871
= 31428 313
= 31427 1
+ 31781 1
+ 31785 5
= 31876 1
+ 31780 13
+ 31784 8
+ 5 31853
= 31879 31880
* 17 11046
+ 31882 8
+ 31882 1
+ 5 31884
= 31883 31885
all 31886
spec 34 31780 3613
spec 31887 1 31888
spec 31881 5 31889
+ 31780 8
+ 31784 18
= 31892 31853
refl 31891
law 31894
subst 31893 8 13 29800 31895
+ 31785 1
+ 31784 25
= 31897 31898
+ 31882 5
+ 31900 1
= 31901 31883
all 31902
spec 23 31780 3613
spec 31903 5 31904
spec 31899 1 31905
subst 31877 31891 31878 31896 31906
subst 31877 31878 31782 31890 31907
= 31427 13
= 31426 1
* 5 31442
* 17 31445
= 31912 1
+ 5 31780
spec 18216 31780 18217
* 5 11262
+ 29610 31916
* 17 1921
+ 9943 31918
= 31919 1
+ 5 31916
+ 17 31918
= 31922 25
= 31918 1
* 64 17
spec 30486 17 30487
* 59 17
* 69 112
= 31928 1209
refl 31927
law 31930
subst 31929 59 64 31514 31931
= 1 31928
spec 84 17 31524
subst 31933 31927 31916 31934 31931
subst 31924 31927 31925 31932 31935
subst 31924 31925 31780 31926 31936
refl 31921
law 31938
subst 31923 31916 31780 31937 31939
+ 1 31918
= 31919 31941
refl 31917
law 31943
subst 31942 29610 5 24604 31944
subst 31920 31921 31914 31940 31945
spec 29641 11262 29642
subst 31913 31917 31914 31946 31947
subst 31913 31914 31781 31915 31948
= 31426 70
refl 649
law 31951
subst 31950 648 31442 31656 31952
subst 31910 31911 31781 31949 31953
refl 650
law 31955
subst 31909 649 31781 31954 31956
subst 31874 31875 31782 31908 31957
refl 651
law 31959
subst 31873 650 31782 31958 31960
subst 31779 31783 31435 31872 31961
refl 652
law 31963
subst 31778 651 31435 31962 31964
subst 31430 31760 31697 31777 31965
subst 31430 31697 31436 31759 31966
subst 31430 31436 654 31696 31967
gen 31968
gen 31969
gen 31970
mp 658 31424 31971
intro 31972
* 26709 5
* 27321 1
s 31975
= 31974 31976
imp 31977 89
all 31978
imp 31979 89
imp 31980 89
all 31981
imp 31982 89
= 58 359
imp 31984 89
all 31985
spec 28073 193 3613
spec 229 1 3613
mp 229 31987 31988
imp 848 186
imp 16283 31990
spec 14423 17 14424
spec 31991 112 31992
+ 193 5
= 31994 17
spec 251 5 3613
+ 6 17
= 31997 1
+ 51 13
+ 168 5
= 1 32000
= 32000 1
+ 18192 5
= 32003 1
+ 51 18
= 32005 219
refl 10465
law 32007
subst 32006 8 13 29800 32008
+ 18192 1
+ 51 25
= 32010 32011
spec 10807 5 10808
spec 32012 1 32013
subst 32004 10465 31999 32009 32014
= 32000 13
refl 7
law 32017
subst 32016 6 8672 18234 32018
subst 32002 10805 31999 32015 32019
subst 32001 7 31999 32020 32018
+ 219 5
spec 10806 5 10809
= 31997 42
refl 31994
law 32025
subst 32024 193 219 10884 32026
subst 31998 32022 31999 32023 32027
subst 31998 31999 7 32021 32028
subst 31998 7 17 3613 32029
mp 31995 31996 32030
intro 32031
mp 253 31993 32032
mp 17191 32033 3613
mp 278 31989 32034
* 28210 5
s 31347
= 32036 32037
imp 32038 89
all 32039
imp 32040 89
imp 32041 89
all 32042
imp 32043 89
* 26709 1
* 26708 26708
* 26708 32046
s 32047
= 32045 32048
imp 32049 89
all 32050
= 219 26708
imp 32052 89
all 32053
imp 32054 89
spec 598 626 3613
= 219 365
imp 32057 89
all 32058
imp 32059 89
imp 223 32060
imp 29152 32061
spec 528 168 3613
spec 32062 359 32063
mp 19898 32064 29182
mp 1451 32065 3613
mp 32055 32056 32066
* 360 902
s 32068
* 32069 5
s 31332
= 32070 32071
imp 32072 89
all 32073
imp 32074 89
imp 32075 89
all 32076
imp 32077 89
* 357 17
* 357 28209
* 32079 32080
+ 32081 5
* 28210 32082
= 32083 32037
imp 32084 89
all 32085
imp 32086 89
* 231 26708
* 17498 32088
+ 32089 1
spec 32076 32090 3613
* 26709 32090
* 27321 32089
s 32093
= 32092 32094
spec 32085 32089 3613
= 32083 1
* 26709 32089
+ 32098 32045
* 28210 32081
+ 32100 32036
= 32101 1
+ 32098 32048
* 28209 28209
* 28209 32104
s 32105
+ 32100 32106
= 32107 1
* 751 32089
s 32109
+ 32098 32110
* 27259 32081
s 32112
+ 32100 32113
= 32114 1
+ 26709 751
* 32116 32089
s 32117
+ 28210 27259
* 32119 32081
s 32120
* 1 32081
s 32122
= 32121 32123
= 1 27350
= 27350 1
+ 231 168
* 32127 750
s 32128
+ 357 231
* 32130 757
s 32131
= 32132 1
+ 26708 751
s 32134
= 1 32119
+ 28210 1
+ 28209 1
s 32138
= 32137 32139
spec 11 26708 3613
spec 32140 751 32141
refl 32116
law 32143
subst 32136 32116 32135 32142 32144
= 32132 193
* 32130 1
+ 368 236
= 32147 32148
+ 360 5
* 32150 1
+ 28788 59
= 32151 32152
all 32153
spec 80 231 3613
spec 32154 168 32155
spec 32149 750 32156
refl 32129
law 32158
subst 32146 32128 32134 32157 32159
subst 32133 32135 32116 32145 32160
s 8681
= 27350 32162
+ 231 17
s 32164
= 1 32130
addS 231 17
law 32167
refl 32127
law 32169
subst 32166 32127 32165 32168 32170
= 360 193
+ 357 112
= 1 32173
refl 32164
law 32175
subst 32174 32164 127 3613 32176
refl 357
law 32178
subst 32172 127 32164 32177 32179
subst 29773 32165 32127 32171 32180
refl 27321
law 32182
subst 32163 357 32127 32181 32183
subst 32126 32129 32116 32161 32184
subst 32125 27321 32116 32185 32183
refl 32118
law 32187
subst 32124 32116 27321 32186 32188
+ 32098 32109
s 32190
+ 32100 32112
s 32192
= 32193 193
= 1 32120
* 32119 1
* 28210 1
* 27259 1
+ 32197 32198
= 32196 32199
+ 32069 5
* 32201 1
* 32069 1
+ 32203 59
= 32202 32204
all 32205
spec 80 26709 3613
spec 32206 751 32207
spec 32200 32089 32208
refl 32117
law 32210
subst 32195 32117 32190 32209 32211
refl 32191
law 32213
subst 32194 32190 32117 32212 32214
addS 32098 32109
law 32216
subst 32115 32191 32118 32215 32217
subst 32115 32118 32094 32189 32218
+ 32100 193
= 32107 32220
= 1 32112
= 32112 1
* 168 17498
* 750 32088
* 32224 32225
* 757 32080
* 1 32227
= 32228 32105
* 231 32079
= 1 32230
= 32230 1
* 168 5
* 231 32233
* 231 17
* 357 32235
= 32236 368
refl 32234
law 32238
subst 32237 32233 750 3613 32239
+ 31784 1921
+ 2139 32241
+ 5 32242
= 1 32236
= 32236 1
+ 5 2139
* 10456 32246
* 10459 30196
= 32248 1
+ 32246 32241
+ 30196 1
+ 17 11043
= 32251 32252
spec 29524 2139 29525
spec 32253 32241 32254
* 51 32246
* 112 32246
+ 32256 32257
* 51 30196
* 127 30196
+ 32259 32260
= 32261 1
+ 32246 32257
+ 30196 32260
= 32264 32251
= 32260 1
+ 1921 31784
= 24316 24245
spec 15 1921 3613
spec 32268 31784 32269
* 112 2139
+ 148 32271
* 127 11025
+ 146 32273
= 32274 1
+ 1921 32271
+ 24244 32273
= 32277 24316
= 32273 1
* 5 279
* 17 385
= 32281 70
refl 32280
law 32283
subst 32282 279 11025 30556 32284
* 1921 17
* 24244 1
* 17 9965
= 32287 32288
spec 31522 112 31523
spec 32289 17 32290
* 148 17
* 146 112
= 32293 1209
refl 32292
law 32295
subst 32294 148 1921 30883 32296
= 1 32293
* 146 1
* 127 70
= 32299 32300
spec 24802 5 24803
spec 32301 17 32302
subst 32298 32292 32271 32303 32296
subst 32279 32292 32286 32297 32304
subst 32279 32286 32280 32291 32305
subst 32279 32280 31784 32285 32306
refl 32276
law 32308
subst 32278 32271 31784 32307 32309
+ 1 32273
= 32274 32311
refl 32272
law 32313
subst 32312 148 1921 30883 32314
subst 32275 32276 32267 32310 32315
* 127 25
+ 146 9965
= 32317 32318
* 359 8
+ 16941 18974
= 32320 32321
all 32322
spec 74 112 3613
spec 32323 5 32324
spec 32319 2139 32325
subst 32266 32272 32267 32316 32326
subst 32266 32267 32241 32270 32327
refl 32263
law 32329
subst 32265 32257 32241 32328 32330
+ 1 32260
= 32261 32332
= 32259 1
+ 452 11115
+ 9914 11117
= 32336 1
+ 5 11115
+ 17 11117
= 32339 25
refl 32338
law 32341
subst 32340 11115 2139 11123 32342
= 32336 11127
refl 32335
law 32345
subst 32344 452 5 14140 32346
subst 32337 32338 32246 32343 32347
spec 30945 2139 30946
subst 32334 32335 32246 32348 32349
refl 32258
law 32351
subst 32333 32256 32246 32350 32352
subst 32262 32263 32250 32331 32353
spec 31034 32246 31035
subst 32249 32258 32250 32354 32355
subst 32249 32250 32243 32255 32356
* 10456 32233
* 10459 32235
= 32359 31032
= 32235 1
* 18192 5
* 10456 17
= 32363 1
+ 452 69
+ 9914 279
= 32366 1
+ 5 69
+ 17 279
= 32369 25
refl 32368
law 32371
subst 32370 69 2139 11160 32372
= 32366 11244
refl 32365
law 32375
subst 32374 452 5 14140 32376
subst 32367 32368 32246 32373 32377
= 31014 31017
spec 8676 17 8677
spec 32379 5 32380
subst 32364 32365 32246 32378 32381
= 32235 11262
refl 32233
law 32384
subst 32383 168 18192 24889 32385
subst 32361 32362 32246 32382 32386
refl 32358
law 32388
subst 32360 32233 32246 32387 32389
* 1 32235
= 32236 32391
subst 32392 231 10456 10515 32239
subst 32245 32358 32247 32390 32393
subst 32245 32247 32243 32357 32394
subst 32244 32234 32243 32395 32239
+ 5 1921
* 18192 32397
+ 17 24244
* 10456 32399
= 32400 1
+ 2139 31784
+ 32397 32402
+ 11025 31882
+ 32399 32404
= 32405 1
+ 1921 32402
+ 5 32407
+ 24244 32404
+ 17 32409
= 32410 25
= 32409 1
+ 2139 32267
+ 24244 31882
+ 11025 32414
= 32415 11043
refl 32413
law 32417
subst 32416 32267 32241 32270 32418
+ 24244 11043
+ 11025 24316
= 32420 32421
+ 1009 8
+ 5 24317
= 32423 32424
all 32425
spec 34 1921 3613
spec 32426 2139 32427
spec 32422 31784 32428
subst 32412 32413 32242 32419 32429
refl 32408
law 32431
subst 32411 32407 32242 32430 32432
+ 32399 1
+ 17 24316
= 32434 32435
spec 29524 1921 29525
spec 32436 32402 32437
subst 32406 32408 32243 32433 32438
* 51 32397
* 17 32397
+ 32440 32441
* 51 32399
* 112 32399
+ 32443 32444
= 32445 1
+ 32397 32441
+ 32399 32444
= 32448 32434
= 32444 1
+ 69 31918
* 112 24244
+ 279 32452
= 32453 1
+ 2139 31918
+ 11025 32452
= 32456 11043
= 32452 1
* 2139 112
spec 31557 112 31558
* 279 127
= 32461 23615
refl 31928
law 32463
subst 32462 69 2139 11160 32464
= 1 32461
spec 31826 112 31827
subst 32466 31928 31918 32467 32464
subst 32458 31928 32459 32465 32468
subst 32458 32459 31784 32460 32469
refl 32455
law 32471
subst 32457 31918 31784 32470 32472
+ 1 32452
= 32453 32474
refl 32451
law 32476
subst 32475 69 2139 11160 32477
subst 32454 32455 32402 32473 32478
* 112 25
+ 279 313
= 32480 32481
spec 9968 5 9969
spec 32482 1921 32483
subst 32450 32451 32402 32479 32484
refl 32447
law 32486
subst 32449 32441 32402 32485 32487
+ 1 32444
= 32445 32489
= 32443 1
+ 452 31593
* 51 24244
+ 9914 32493
= 32494 1
+ 5 31593
+ 17 32493
= 32497 25
spec 56 1921 3613
refl 32496
law 32500
subst 32498 31593 1921 32499 32501
+ 1 32493
= 32494 32503
refl 32492
law 32505
subst 32504 452 5 14140 32506
subst 32495 32496 32397 32502 32507
spec 30945 1921 30946
subst 32491 32492 32397 32508 32509
refl 32442
law 32511
subst 32490 32440 32397 32510 32512
subst 32446 32447 32403 32488 32513
spec 32379 32397 32380
subst 32401 32442 32403 32514 32515
subst 32401 32403 32243 32439 32516
* 18192 17498
* 10456 32079
= 32519 31014
= 32079 1
* 10456 5
* 10459 17
= 32523 1
+ 452 148
+ 9914 146
= 32526 1
+ 5 148
+ 17 146
= 32529 25
refl 32528
law 32531
subst 32530 148 1921 30883 32532
+ 1 146
= 32526 32534
refl 32525
law 32536
subst 32535 452 5 14140 32537
subst 32527 32528 32397 32533 32538
spec 31034 5 31035
subst 32524 32525 32397 32539 32540
= 32079 11262
refl 17498
law 32543
subst 32542 231 10456 10515 32544
subst 32521 32522 32397 32541 32545
refl 32518
law 32547
subst 32520 17498 32397 32546 32548
* 1 32079
= 32230 32550
refl 32224
law 32552
subst 32551 168 18192 24889 32553
subst 32232 32518 32398 32549 32554
subst 32232 32398 32243 32517 32555
subst 32232 32243 32234 32396 32556
subst 32232 32234 26708 32240 32557
subst 32231 32224 26708 32558 32553
* 28209 1
= 32560 32105
= 1 32227
= 32227 1
* 750 231
* 32564 26708
* 757 357
* 32566 28209
* 1 28209
= 32567 32568
= 8726 8681
spec 66 750 3613
spec 32570 231 32571
refl 32565
law 32573
subst 32569 32564 26708 32572 32574
= 1 32567
* 32566 1
* 757 368
= 32577 32578
* 8730 1
* 902 59
= 32580 32581
all 32582
spec 86 750 3613
spec 32583 231 32584
spec 32579 26708 32585
subst 32576 32565 32225 32586 32574
subst 32563 32565 32046 32575 32587
refl 32225
law 32589
subst 32562 32225 32046 32588 32590
refl 32047
law 32592
subst 32561 32046 32225 32591 32593
subst 32229 26708 32224 32559 32594
* 32079 1
* 27259 32596
* 32230 8726
= 32597 32598
* 27305 59
* 365 8731
= 32600 32601
all 32602
* 25385 59
* 1182 70
= 32604 32605
all 32606
all 32607
spec 605 168 3613
spec 32608 750 32609
spec 32603 17498 32610
spec 32599 32088 32611
subst 32223 32226 32047 32595 32612
refl 32109
law 32614
subst 32222 32109 32047 32613 32615
refl 32103
law 32617
subst 32221 32047 32109 32616 32618
subst 32108 32111 32094 32219 32619
+ 32100 1
= 32101 32621
refl 32099
law 32623
subst 32622 32045 32048 3613 32624
subst 32102 32103 32094 32620 32625
+ 32081 1
* 28210 32627
+ 32100 32197
= 32628 32629
* 32069 8
+ 32070 32203
= 32631 32632
all 32633
spec 74 26709 3613
spec 32634 32089 32635
spec 32630 1 32636
subst 32097 32099 32094 32626 32637
mp 32095 32096 32638
intro 32639
mp 32087 32091 32640
intro 32641
mp 32078 3613 32642
intro 32643
gen 32644
mp 32051 32067 32645
intro 32646
dne 32647
mp 32044 3613 32648
intro 32649
gen 32650
mp 31986 32035 32651
intro 32652
dne 32653
mp 31983 3613 32654
intro 32655
gen 32656
mp 335 3613 32657
intro 32658
dne 32659
intro 32660
intro 32661
intro 32662
intro 32663
gen 32664
gen 32665
gen 32666
gen 32667
mp 647 31973 32668
intro 32669
* 385 69
= 32671 1
* 112 83
* 112 69
* 127 32674
= 32675 1
* 112 30485
* 146 148
= 1 32678
spec 32301 70 32302
refl 601
law 32681
subst 32679 601 32677 32680 32682
= 32675 9965
= 32674 1
* 17 148
= 1 32686
= 32686 1
= 32686 70
refl 30485
law 32690
subst 32689 70 11262 20558 32691
subst 32688 31916 31780 31937 32692
subst 32687 30485 31780 32693 32691
* 17 64
= 32271 1
* 1 69
= 32280 59
refl 32697
law 32699
subst 32698 69 2139 11160 32700
* 11262 5
spec 31538 5 31539
* 70 5
= 32292 11262
refl 32704
law 32706
subst 32705 70 11262 20558 32707
= 1 32292
spec 31521 5 31548
subst 32709 32704 32695 32710 32707
subst 32696 32704 32702 32708 32711
subst 32696 32702 32697 32703 32712
subst 32696 32697 31780 32701 32713
= 32674 313
refl 83
law 32716
subst 32715 59 64 31514 32717
subst 32685 32695 31780 32714 32718
subst 32685 31780 30485 32694 32719
refl 32673
law 32721
subst 32684 83 30485 32720 32722
subst 32676 32677 601 32683 32723
spec 30863 59 30864
subst 32672 32673 601 32724 32725
gen 32726
gen 32727
gen 32728
gen 32729
mp 606 32670 32730
intro 32731
spec 224 1 3613
mp 223 32733 3613
* 168 1
* 17 31431
s 32736
= 32735 32737
imp 32738 89
all 32739
imp 32740 89
s 59
* 6 32742
= 32743 593
spec 32739 32742 3613
s 64
* 193 32746
* 1 1
* 1 32748
s 32749
= 32747 32750
* 6 5
s 32752
* 19765 32753
= 32754 1
+ 32748 32749
+ 32748 32756
+ 32748 32757
+ 1 32758
+ 1 32759
+ 1 32760
+ 51 32761
+ 51 32762
* 193 193
* 193 32764
s 32765
* 6 6
* 6 32767
s 32768
= 1 32769
= 32769 1
+ 32762 51
+ 591 592
+ 591 32773
+ 591 32774
+ 5 32775
+ 5 32776
+ 5 32777
+ 51 32778
+ 32779 51
= 32780 1
+ 32761 51
+ 51 32782
+ 32778 51
+ 51 32784
= 32785 219
= 32784 1
+ 51 32760
+ 1 32788
spec 10466 32760 10468
+ 32760 51
+ 1 32791
+ 32777 51
+ 5 32793
= 32794 8
= 32793 1
+ 51 32759
+ 1 32797
spec 10466 32759 10468
+ 32759 51
+ 1 32800
+ 32776 51
+ 5 32802
= 32803 8
= 32802 1
+ 51 32758
+ 1 32806
spec 10466 32758 10468
+ 32758 51
+ 1 32809
+ 32775 51
+ 5 32811
= 32812 8
= 32811 1
+ 51 32757
+ 32748 32815
+ 591 219
+ 591 1
+ 51 32818
= 32817 32819
+ 31431 8
+ 31431 1
+ 5 32822
= 32821 32823
all 32824
spec 34 32748 3613
spec 32825 51 32826
spec 32820 32757 32827
+ 32757 51
+ 32748 32829
+ 32774 51
+ 591 32831
= 32832 32818
= 32831 1
+ 51 32756
+ 32748 32835
spec 32820 32756 32827
+ 32756 51
+ 32748 32838
+ 32773 51
+ 591 32840
= 32841 32818
= 32840 1
+ 51 32749
+ 32748 32844
spec 32820 32749 32827
+ 32749 51
+ 32748 32847
+ 592 51
+ 591 32849
= 32850 32818
+ 592 1
+ 1 592
= 32852 32853
spec 15 32749 3613
spec 32854 51 32855
refl 32848
law 32857
subst 32851 32847 32844 32856 32858
+ 32773 1
+ 591 32852
= 32860 32861
+ 31431 5
+ 32863 1
= 32864 32821
all 32865
spec 23 32748 3613
spec 32866 32749 32867
spec 32862 51 32868
subst 32843 32848 32845 32859 32869
subst 32843 32845 32835 32846 32870
refl 32839
law 32872
subst 32842 32838 32835 32871 32873
+ 32774 1
+ 591 32860
= 32875 32876
spec 32866 32756 32867
spec 32877 51 32878
subst 32834 32839 32836 32874 32879
subst 32834 32836 32815 32837 32880
refl 32830
law 32882
subst 32833 32829 32815 32881 32883
+ 32775 1
+ 591 32875
= 32885 32886
spec 32866 32757 32867
spec 32887 51 32888
subst 32814 32830 32816 32884 32889
subst 32814 32816 32806 32828 32890
refl 32810
law 32892
subst 32813 32809 32806 32891 32893
+ 32776 1
+ 5 32885
= 32895 32896
spec 22 32758 10482
spec 32897 51 32898
subst 32805 32810 32807 32894 32899
subst 32805 32807 32797 32808 32900
refl 32801
law 32902
subst 32804 32800 32797 32901 32903
+ 32777 1
+ 5 32895
= 32905 32906
spec 22 32759 10482
spec 32907 51 32908
subst 32796 32801 32798 32904 32909
subst 32796 32798 32788 32799 32910
refl 32792
law 32912
subst 32795 32791 32788 32911 32913
+ 32778 1
+ 5 32905
= 32915 32916
spec 22 32760 10482
spec 32917 51 32918
subst 32787 32792 32789 32914 32919
subst 32787 32789 32762 32790 32920
refl 32783
law 32922
subst 32786 32782 32762 32921 32923
+ 32779 1
+ 51 32915
= 32925 32926
spec 10807 32761 10808
spec 32927 51 32928
subst 32781 32783 32763 32924 32929
s 32762
= 1 32780
+ 32762 0
s 32933
+ 32779 0
s 32935
= 32936 193
add0 32762
law 32938
refl 32934
law 32940
subst 32937 32933 32762 32939 32941
addS 32762 0
law 32943
subst 32781 32934 32931 32942 32944
refl 32772
law 32946
subst 32932 32772 32931 32945 32947
= 32769 193
= 32768 1
+ 1 32748
+ 1 32951
+ 51 32952
* 219 32953
+ 5 591
+ 5 32955
+ 51 32956
* 8672 32957
= 32958 1
+ 1 32757
+ 32953 32960
+ 5 32774
+ 32957 32962
= 32963 1
+ 32952 32960
+ 51 32965
+ 32956 32962
+ 51 32967
= 32968 219
= 32967 1
+ 32951 32960
+ 1 32971
+ 32955 32962
+ 5 32973
= 32974 8
= 32973 1
+ 32748 32960
+ 1 32977
+ 591 32962
+ 5 32979
= 32980 8
+ 591 8
+ 5 32818
= 32982 32983
spec 32825 1 32826
spec 32984 32757 32985
refl 32978
law 32987
subst 32981 32977 32759 32986 32988
+ 32955 1
= 32990 32983
spec 22 32748 10482
spec 32991 32960 32992
subst 32976 32978 32760 32989 32993
refl 32972
law 32995
subst 32975 32971 32760 32994 32996
+ 32956 1
+ 5 32990
= 32998 32999
spec 22 32951 10482
spec 33000 32960 33001
subst 32970 32972 32761 32997 33002
refl 32966
law 33004
subst 32969 32965 32761 33003 33005
+ 32957 1
+ 51 32998
= 33007 33008
spec 10807 32952 10808
spec 33009 32960 33010
subst 32964 32966 32762 33006 33011
* 51 32953
* 1 32953
+ 33013 33014
* 51 32957
* 5 32957
+ 33016 33017
= 33018 1
+ 32953 33014
+ 32957 33017
= 33021 33007
= 33017 1
* 1 32952
+ 52 33024
* 5 32956
+ 29610 33026
= 33027 1
+ 1 33024
+ 5 33026
= 33030 8
= 33026 1
* 1 32951
+ 32748 33033
* 5 32955
+ 591 33035
= 33036 32818
* 5 8
+ 591 59
= 33038 33039
spec 73 1 29662
spec 33040 32748 33041
refl 33034
law 33043
subst 33037 33033 32756 33042 33044
spec 33040 32951 33041
subst 33032 33034 32757 33045 33046
refl 33029
law 33048
subst 33031 33024 32757 33047 33049
+ 1 33026
= 33027 33051
refl 33025
law 33053
subst 33052 52 1 29670 33054
subst 33028 33029 32960 33050 33055
spec 29677 32952 29678
subst 33023 33025 32960 33056 33057
refl 33020
law 33059
subst 33022 33014 32960 33058 33060
+ 1 33017
= 33018 33062
= 33016 1
* 51 32952
+ 10821 33065
* 51 32956
+ 10821 33067
= 33068 1
+ 51 33065
+ 51 33067
= 33071 219
= 33067 1
* 51 32951
+ 55 33074
* 51 32955
+ 452 33076
= 33077 1
+ 1 33074
+ 5 33076
= 33080 8
= 33076 1
* 51 32748
+ 55 33083
* 51 591
+ 452 33085
= 33086 1
+ 1 33083
+ 5 33085
= 33089 8
spec 56 32748 3613
refl 33088
law 33092
subst 33090 33083 32748 33091 33093
+ 1 33085
= 33086 33095
refl 33084
law 33097
subst 33096 55 1 10529 33098
subst 33087 33088 32951 33094 33099
spec 10840 32748 11133
subst 33082 33084 32951 33100 33101
refl 33079
law 33103
subst 33081 33074 32951 33102 33104
+ 1 33076
= 33077 33106
refl 33075
law 33108
subst 33107 55 1 10529 33109
subst 33078 33079 32952 33105 33110
spec 10840 32951 11133
subst 33073 33075 32952 33111 33112
refl 33070
law 33114
subst 33072 33065 32952 33113 33115
+ 1 33067
= 33068 33117
refl 33066
law 33119
subst 33118 10821 51 10832 33120
subst 33069 33070 32953 33116 33121
spec 10837 32952 10843
subst 33064 33066 32953 33122 33123
refl 33015
law 33125
subst 33063 33013 32953 33124 33126
subst 33019 33020 32961 33061 33127
spec 8676 1 8677
spec 8675 32953 33129
subst 32959 33015 32961 33128 33130
subst 32959 32961 32762 33012 33131
* 219 32764
* 8672 32767
= 33134 8673
= 32767 1
* 219 219
* 8672 8672
= 33138 1
+ 219 32951
spec 10806 32951 10809
* 1 219
+ 10812 33142
* 5 8672
+ 10814 33144
= 33145 1
+ 219 33142
+ 8672 33144
= 33148 10805
= 33144 1
+ 52 32748
+ 29610 591
+ 1 591
= 33152 33153
refl 33151
law 33155
subst 33154 52 1 29670 33156
spec 29677 1 29678
subst 33150 33151 32951 33157 33158
refl 33147
law 33160
subst 33149 33142 32951 33159 33161
+ 1 33144
= 33145 33163
refl 33143
law 33165
subst 33164 10812 219 10845 33166
subst 33146 33147 33140 33162 33167
spec 8675 219 33129
subst 33139 33143 33140 33168 33169
subst 33139 33140 32953 33141 33170
* 219 193
* 8672 6
= 33173 8673
refl 33172
law 33175
subst 33174 193 219 10884 33176
= 32767 10888
refl 32764
law 33179
subst 33178 193 219 10884 33180
subst 33136 33172 33137 33177 33181
subst 33136 33137 32953 33171 33182
refl 33133
law 33184
subst 33135 32764 32953 33183 33185
* 1 32767
= 32768 33187
refl 32765
law 33189
subst 33188 193 219 10884 33190
subst 32950 33133 32954 33186 33191
subst 32950 32954 32762 33132 33192
refl 32766
law 33194
subst 32949 32765 32762 33193 33195
subst 32771 32931 32772 32948 33196
subst 32771 32772 32763 32930 33197
subst 32770 32766 32763 33198 33195
+ 51 32951
* 10899 33200
+ 51 32955
* 10901 33202
= 33203 1
+ 1 32960
+ 51 33205
+ 33200 33206
+ 5 32962
+ 51 33208
+ 33202 33209
= 33210 1
+ 32951 33206
+ 51 33212
+ 32955 33209
+ 51 33214
= 33215 219
= 33214 1
+ 32748 33206
+ 1 33218
+ 591 33209
+ 5 33220
= 33221 8
= 33220 1
+ 32748 33205
+ 51 33224
+ 591 33208
+ 51 33226
= 33227 219
= 33226 1
spec 32984 32960 32985
subst 33229 32978 32760 32989 33230
refl 33225
law 33232
subst 33228 33224 32760 33231 33233
spec 32820 33205 32827
subst 33223 33225 32788 33234 33235
refl 33219
law 33237
subst 33222 33218 32788 33236 33238
spec 32991 33206 32992
subst 33217 33219 32789 33239 33240
subst 33217 32789 32762 32790 33241
refl 33213
law 33243
subst 33216 33212 32762 33242 33244
+ 33202 1
+ 51 32990
= 33246 33247
spec 10807 32951 10808
spec 33248 33206 33249
subst 33211 33213 32763 33245 33250
* 51 33200
* 219 33200
+ 33252 33253
* 51 33202
* 8672 33202
+ 33255 33256
= 33257 1
+ 33200 33253
+ 33202 33256
= 33260 33246
= 33256 1
+ 1 32756
+ 33200 33263
+ 5 32773
+ 33202 33265
= 33266 1
+ 32951 33263
+ 51 33268
+ 32955 33265
+ 51 33270
= 33271 219
= 33270 1
+ 32748 33263
+ 1 33274
+ 591 33265
+ 5 33276
= 33277 8
spec 32984 32756 32985
refl 33275
law 33280
subst 33278 33274 32960 33279 33281
spec 32991 33263 32992
subst 33273 33275 33205 33282 33283
refl 33269
law 33285
subst 33272 33268 33205 33284 33286
spec 33248 33263 33249
subst 33267 33269 33206 33287 33288
* 1 33200
+ 33252 33290
* 5 33202
+ 33255 33292
= 33293 1
+ 33200 33290
+ 33202 33292
= 33296 33246
= 33292 1
+ 52 33033
+ 29610 33035
= 33300 1
+ 1 33033
+ 5 33035
= 33303 8
refl 33302
law 33305
subst 33304 33033 32756 33042 33306
+ 1 33035
= 33300 33308
refl 33299
law 33310
subst 33309 52 1 29670 33311
subst 33301 33302 33263 33307 33312
spec 29677 32951 29678
subst 33298 33299 33263 33313 33314
refl 33295
law 33316
subst 33297 33290 33263 33315 33317
+ 1 33292
= 33293 33319
= 33255 1
+ 10821 33074
+ 10821 33076
= 33323 1
+ 51 33074
+ 51 33076
= 33326 219
refl 33325
law 33328
subst 33327 33074 32951 33102 33329
= 33323 33106
refl 33322
law 33332
subst 33331 10821 51 10832 33333
subst 33324 33325 33200 33330 33334
spec 10837 32951 10843
subst 33321 33322 33200 33335 33336
refl 33291
law 33338
subst 33320 33252 33200 33337 33339
subst 33294 33295 33264 33318 33340
spec 8675 33200 33129
subst 33262 33291 33264 33341 33342
subst 33262 33264 33206 33289 33343
refl 33259
law 33345
subst 33261 33253 33206 33344 33346
+ 1 33256
= 33257 33348
refl 33254
law 33350
subst 33349 33252 33200 33337 33351
subst 33258 33259 33207 33347 33352
* 10901 1
+ 55 8673
= 33354 33355
spec 8676 219 8677
spec 33356 33200 33357
subst 33204 33254 33207 33353 33358
subst 33204 33207 32763 33251 33359
* 193 1
s 33361
* 10899 33362
* 10901 32753
= 33364 33354
= 32753 1
+ 32951 51
+ 32955 51
= 33368 1
+ 51 32748
+ 1 33370
spec 10466 32748 10468
+ 32748 51
+ 1 33373
+ 591 51
+ 5 33375
= 33376 8
= 32818 33153
spec 15 32748 3613
spec 33378 51 33379
refl 33374
law 33381
subst 33377 33373 33370 33380 33382
spec 32991 51 32992
subst 33369 33374 33371 33383 33384
subst 33369 33371 33200 33372 33385
s 32951
= 1 33368
+ 32951 0
s 33389
+ 32955 0
s 33391
= 33392 193
add0 32951
law 33394
refl 33390
law 33396
subst 33393 33389 32951 33395 33397
addS 32951 0
law 33399
subst 33369 33390 33387 33398 33400
refl 33367
law 33402
subst 33388 33367 33387 33401 33403
= 32753 193
= 32752 1
* 219 1
* 8672 5
= 33408 1
+ 55 32748
+ 452 591
= 33411 33153
refl 33410
law 33413
subst 33412 55 1 10529 33414
spec 8675 1 33129
subst 33409 33410 32951 33415 33416
= 32752 64
refl 33361
law 33419
subst 33418 193 219 10884 33420
subst 33406 33407 32951 33417 33421
refl 33362
law 33423
subst 33405 33361 32951 33422 33424
subst 33366 33387 33367 33404 33425
subst 33366 33367 33200 33386 33426
refl 33363
law 33428
subst 33365 33362 33200 33427 33429
* 1 32753
= 32754 33431
s 193
= 19765 1
+ 219 51
+ 8672 51
= 33436 1
spec 10806 51 10809
subst 33437 10912 10899 10917 33438
s 219
= 1 33436
+ 219 0
s 33442
+ 8672 0
s 33444
= 33445 193
add0 219
law 33447
refl 33443
law 33449
subst 33446 33442 219 33448 33450
addS 219 0
law 33452
subst 33437 33443 33440 33451 33453
refl 33435
law 33455
subst 33441 33435 33440 33454 33456
= 19765 193
refl 33433
law 33459
subst 33458 193 219 10884 33460
subst 33434 33440 33435 33457 33461
subst 33434 33435 10899 33439 33462
* 33433 33362
refl 33464
law 33465
subst 33432 33433 10899 33463 33466
subst 32755 33363 33201 33430 33467
subst 32755 33201 32763 33360 33468
subst 32755 32763 32766 33199 33469
subst 32751 193 5 19614 33470
mp 32744 32745 33471
intro 33472
mp 32741 3613 33473
intro 33474
gen 33475
mp 196 32734 33476
intro 33477
dne 33478
intro 33479
gen 33480
mp 599 32732 33481
intro 33482
imp 579 89
all 33484
= 28587 17
imp 33486 89
all 33487
imp 33488 89
imp 33489 89
imp 829 33490
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
* 193 5
spec 248 33496 3613
spec 33495 17 33497
imp 837 89
all 33499
imp 33500 89
spec 33499 1 3613
imp 28594 837
* 627 1
+ 33504 5
= 33505 750
imp 33506 89
all 33507
imp 33508 89
imp 33509 89
imp 26441 33510
imp 33511 89
imp 33512 26450
all 33513
= 572 757
imp 33515 89
all 33516
imp 33517 89
imp 33518 89
imp 476 33519
imp 33520 89
= 757 478
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
imp 476 33526
imp 33527 89
imp 33521 33528
all 33529
all 33530
spec 583 112 3613
spec 33531 17 33532
spec 33514 5 33533
spec 33503 1 33534
mp 579 33535 3613
mp 485 33502 33536
intro 33537
mp 33501 3613 33538
intro 33539
gen 33540
mp 33485 33498 33541
intro 33542
dne 33543
gen 33544
gen 33545
gen 33546
mp 590 33483 33547
intro 33548
mp 578 3613 28733
intro 33550
dne 33551
mp 476 3613 33552
mp 576 3613 3613
intro 33554
intro 33555
mp 578 3613 33556
intro 33557
dne 33558
spec 706 1 3613
= 1 28746
subst 33561 572 127 3613 28754
subst 9827 572 478 28755 33562
mp 479 33560 33563
intro 33564
mp 708 3613 33565
intro 33566
gen 33567
mp 575 33559 33568
intro 33569
dne 33570
mp 482 33553 33571
intro 33572
intro 33573
gen 33574
gen 33575
gen 33576
gen 33577
mp 584 33549 33578
intro 33579
imp 2095 556
imp 223 33581
all 33582
imp 33583 560
imp 33584 89
imp 33585 89
imp 223 33586
imp 33587 89
imp 33588 89
all 33589
imp 33590 89
imp 568 33591
all 33592
imp 2138 556
imp 223 33594
all 33595
imp 33596 200
imp 33597 89
imp 33598 89
imp 223 33599
imp 33600 89
imp 33601 89
all 33602
imp 33603 89
ind 568
= 59 168
imp 33606 89
all 33607
imp 33608 89
imp 2138 33609
imp 223 33610
all 33611
imp 102 89
imp 33612 33613
imp 33614 89
imp 33615 89
imp 229 33616
imp 33617 89
spec 33602 193 3613
mp 229 3613 31988
spec 17804 0 18490
mp 223 33621 3613
mp 2138 33622 3613
mp 2134 19741 33623
intro 33624
dne 33625
intro 33626
intro 33627
gen 33628
mp 33612 3613 33629
mp 102 33630 28569
intro 33631
mp 33615 33620 33632
intro 33633
mp 33618 33619 33634
intro 33635
mp 33604 33605 33636
imp 19904 556
imp 223 33638
all 33639
imp 33640 19641
imp 33641 89
imp 33642 89
imp 223 33643
imp 33644 89
imp 33645 89
all 33646
imp 33647 89
* 5 168
= 219 33649
imp 33650 89
all 33651
imp 33652 89
* 17 231
= 59 33654
imp 33655 89
all 33656
imp 33657 89
imp 2095 33658
imp 223 33659
all 33660
= 113 33649
imp 33662 89
all 33663
imp 33664 89
imp 33665 89
imp 33661 33666
imp 33667 89
imp 33668 89
imp 33653 33669
imp 33670 89
spec 33646 10888 3613
spec 527 6 23658
mp 223 33673 3613
mp 2091 33674 19938
mp 33653 3613 33675
= 1 168
imp 33677 89
= 70 112
imp 33679 89
all 33680
imp 33681 89
= 70 148
imp 33683 89
all 33684
imp 33685 89
imp 33682 33686
spec 540 1 3613
spec 539 5 33688
spec 33687 168 33689
imp 614 662
imp 223 33691
spec 33692 1 3613
mp 223 33693 3613
spec 216 17 31313
spec 209 168 31311
mp 2095 33696 3613
mp 33678 33697 3613
mp 235 33695 33698
mp 552 33694 33699
mp 556 33690 33700
mp 33658 3613 33701
intro 33702
= 64 33649
spec 33656 5 3613
= 11262 33654
subst 1748 1 168 3613 11645
* 1 231
= 236 33708
spec 66 168 3613
spec 33709 5 33710
subst 33706 168 1 33707 33711
mp 33704 33705 33712
intro 33713
mp 33658 3613 33714
intro 33715
mp 33678 33703 33716
intro 33717
dne 33718
intro 33719
intro 33720
gen 33721
mp 33661 3613 33722
= 8 33649
imp 33724 89
all 33725
imp 33726 89
spec 17069 1 17070
spec 17639 10888 33728
mp 121 33729 3613
spec 547 1 3613
spec 546 6 33731
mp 2091 33732 19938
mp 33727 33730 33733
mp 33665 33723 33734
intro 33735
mp 33668 33676 33736
intro 33737
mp 33671 33672 33738
intro 33739
intro 33740
mp 121 3613 3613
intro 33742
intro 33743
mp 561 3613 33744
intro 33745
dne 33746
mp 121 33741 33747
intro 33748
mp 559 3613 3613
intro 33750
intro 33751
mp 561 3613 33752
intro 33753
dne 33754
mp 559 33749 33755
intro 33756
mp 562 3613 3613
intro 33758
intro 33759
mp 564 3613 33760
intro 33761
dne 33762
mp 562 33757 33763
intro 33764
mp 564 3613 27907
intro 33766
dne 33767
mp 223 33765 33768
intro 33769
mp 565 33770 3613
mp 33648 3613 33771
intro 33772
gen 33773
mp 567 3613 33774
intro 33775
dne 33776
intro 33777
gen 33778
mp 33593 33637 33779
gen 33780
mp 570 33580 33781
intro 33782
+ 9943 1
= 33784 69
imp 33785 89
all 33786
imp 33787 89
= 25 9943
imp 33789 89
all 33790
imp 33791 89
= 113 9945
imp 33793 89
all 33794
imp 33795 89
= 16988 5
imp 33797 89
all 33798
imp 33799 89
imp 33800 121
imp 33796 33801
spec 17640 29610 17641
spec 33802 59 33803
= 5 29610
imp 402 121
spec 110 5 3613
spec 33806 29610 33807
= 1 9943
refl 29610
law 33810
subst 33809 29610 5 24604 33811
mp 33805 33808 33812
mp 33792 33804 33813
= 16988 148
imp 33815 89
all 33816
imp 33817 89
imp 223 33818
imp 17908 33819
all 17914
= 2244 112
imp 33822 89
all 33823
imp 33824 89
= 16433 148
imp 33826 89
all 33827
imp 33828 89
imp 108 33829
imp 33825 33830
all 33831
all 33832
spec 157 5 3613
spec 33833 5 33834
spec 33821 51 33835
spec 33820 1 33836
mp 27938 33837 27940
mp 223 33838 3613
mp 33788 33814 33839
intro 33840
gen 33841
gen 33842
mp 548 33783 33843
intro 33844
= 9965 279
imp 33846 89
all 33847
imp 33848 89
* 112 64
= 33850 69
spec 33847 64 3613
* 127 2139
= 33853 1
* 313 5
* 395 17
= 33856 11262
refl 33855
law 33858
subst 33857 313 17 3613 33859
= 1 33856
spec 24272 5 24804
subst 33861 33855 33850 33862 33859
subst 33854 33855 69 33860 33863
mp 33851 33852 33864
intro 33865
mp 33849 3613 33866
intro 33867
gen 33868
mp 532 3613 33869
intro 33870
dne 33871
intro 33872
gen 33873
gen 33874
gen 33875
mp 541 33845 33876
intro 33877
+ 10821 1
= 33879 69
imp 33880 89
all 33881
imp 33882 89
= 219 10821
imp 33884 89
all 33885
imp 33886 89
= 33879 5
imp 33888 89
all 33889
imp 33890 89
imp 33891 223
imp 33887 33892
spec 17805 10821 17806
spec 33893 59 33894
= 51 10821
= 51 1
imp 33897 223
spec 110 51 3613
spec 33898 10821 33899
= 1 10821
refl 10821
law 33902
subst 33901 10821 51 10832 33903
mp 33896 33900 33904
mp 33887 33895 33905
= 33879 148
imp 33907 89
all 33908
imp 33909 89
imp 223 33910
imp 274 33911
= 11944 395
imp 33913 89
all 33914
imp 33915 89
imp 108 33916
imp 610 33917
all 33918
spec 29177 5 29178
spec 33919 51 33920
spec 33912 1 33921
mp 301 33922 3613
mp 223 33923 3613
mp 33883 33906 33924
intro 33925
intro 33926
gen 33927
gen 33928
mp 529 33878 33929
intro 33930
= 51 459
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
imp 457 33936
imp 33937 89
= 51 478
imp 33939 89
all 33940
imp 33941 89
imp 33942 89
imp 476 33943
imp 33944 89
s 1969
+ 33946 1
= 33947 491
imp 33948 89
all 33949
imp 33950 89
+ 496 1969
= 51 33952
imp 33953 89
all 33954
imp 33955 89
imp 33956 89
imp 33951 33957
imp 33958 89
imp 33945 33959
imp 470 33960
all 33961
all 33962
imp 33938 89
imp 33963 33964
imp 33965 89
imp 33966 89
imp 33938 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
spec 518 51 3613
s 10821
= 451 33974
imp 33975 89
all 33976
imp 33977 89
* 1 33974
+ 33979 51
= 51 33980
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
imp 33978 33985
imp 33986 89
* 168 51
s 33988
= 7 33989
imp 33990 89
all 33991
imp 33992 89
* 1 33989
+ 33994 5
= 51 33995
imp 33996 89
all 33997
imp 33998 89
imp 33999 89
imp 33993 34000
imp 34001 89
s 1921
+ 34003 1
* 489 51
s 34005
= 34004 34006
imp 34007 89
all 34008
imp 34009 89
* 1 34006
+ 34011 1921
= 51 34012
imp 34013 89
all 34014
imp 34015 89
imp 34016 89
imp 34010 34017
imp 34018 89
imp 34002 34019
imp 470 34020
all 34021
all 34022
imp 33987 89
imp 34023 34024
imp 34025 89
imp 34026 89
imp 33987 34027
imp 34028 89
spec 33970 51 3613
+ 450 0
= 34031 33974
spec 33976 0 3613
= 34031 1
= 1 33974
= 33974 1
= 33974 193
refl 33974
law 34038
subst 34037 10821 51 10832 34039
subst 34036 450 8647 8698 34040
subst 34035 33974 8647 34041 34039
+ 8647 0
add0 8647
law 34044
= 34031 10868
refl 34031
law 34047
subst 34046 450 8647 8698 34048
subst 34034 34043 8647 34045 34049
subst 34034 8647 33974 34042 34050
mp 34032 34033 34051
intro 34052
mp 33978 3613 34053
* 0 33974
+ 34055 51
= 51 34056
spec 33982 0 3613
= 1 34056
= 34056 1
= 34056 10862
= 34055 1
* 0 8647
spec 49 8647 3613
= 34055 48
refl 34055
law 34066
subst 34065 33974 8647 34041 34067
subst 34062 34063 0 34064 34068
refl 34056
law 34070
subst 34061 34055 0 34069 34071
subst 34060 19544 51 19545 34072
subst 34059 34056 51 34073 34071
mp 34057 34058 34074
intro 34075
mp 33984 34054 34076
intro 34077
mp 33987 3613 34078
mp 34023 3613 28002
mp 33987 34080 34078
intro 34081
mp 34026 34079 34082
intro 34083
mp 34029 34030 34084
intro 34085
mp 33972 33973 34086
intro 34087
gen 34088
mp 521 33931 34089
intro 34090
imp 325 89
all 34092
spec 5753 5 5754
spec 282 1 3613
imp 1328 2569
= 16296 359
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
imp 278 34101
imp 34102 89
imp 610 34103
imp 34104 89
imp 34096 34105
imp 34106 89
imp 34107 281
imp 1518 34108
= 16433 750
imp 34110 89
imp 15760 34111
imp 34112 89
imp 34113 89
all 34114
imp 34115 89
imp 2230 34116
imp 34117 89
imp 16431 34118
imp 34119 89
imp 1446 2566
= 23764 750
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
imp 394 34126
imp 34127 89
imp 2230 34128
imp 34129 89
imp 34121 34130
imp 34131 89
imp 34132 397
imp 34120 34133
all 34134
imp 268 2563
= 314 757
imp 34137 89
all 34138
imp 34139 89
imp 34140 89
imp 253 34141
imp 34142 89
imp 274 34143
imp 34144 89
imp 34136 34145
imp 34146 89
imp 34147 17948
imp 3329 34148
all 34149
all 34150
spec 425 112 3613
spec 34151 17 34152
spec 34135 5 34153
spec 34109 1 34154
mp 291 34155 3613
mp 325 34156 3613
mp 255 34095 34157
intro 34158
mp 17871 3613 34159
intro 34160
gen 34161
mp 34093 34094 34162
intro 34163
dne 34164
intro 34165
gen 34166
gen 34167
gen 34168
mp 449 34091 34169
intro 34170
+ 32079 1
= 34172 148
imp 34173 89
all 34174
imp 34175 89
= 432 32079
imp 34177 89
all 34178
imp 34179 89
= 1291 27611
imp 34181 89
all 34182
imp 34183 89
+ 27611 1
= 34185 5
imp 34186 89
all 34187
imp 34188 89
= 1291 5
imp 34190 89
all 34191
imp 34192 89
imp 34189 34193
imp 34184 34194
= 24705 17
imp 34196 89
all 34197
imp 34198 89
= 24705 5
imp 34200 89
all 34201
imp 34202 89
imp 108 34203
imp 34199 34204
all 34205
spec 125 31425 3613
spec 34206 17498 34207
spec 34195 70 34208
+ 146 51
+ 34210 1
= 34211 32079
imp 34212 89
all 34213
imp 34214 89
= 432 34210
imp 34216 89
all 34217
imp 34218 89
+ 1289 51
= 1291 34220
imp 34221 89
all 34222
imp 34223 89
+ 34220 1
= 34225 5
imp 34226 89
all 34227
imp 34228 89
imp 34229 34193
imp 34224 34230
+ 148 51
spec 34206 34232 34207
spec 34231 17498 34233
= 31425 34232
= 431 1
imp 34236 34193
spec 110 31425 3613
spec 34237 34232 34238
= 1 34210
= 34210 1
spec 32268 51 32269
= 34210 10862
refl 34232
law 34244
subst 34243 148 1921 30883 34245
subst 34241 31632 31445 34242 34246
subst 34240 34232 31445 34247 34245
+ 24244 51
= 1 34249
= 34249 1
+ 24244 0
s 34252
= 34253 193
add0 1921
law 34255
refl 31638
law 34257
subst 34254 31637 1921 34256 34258
addS 1921 0
law 34260
subst 34251 31638 34003 34259 34261
refl 31632
law 34263
subst 34250 31632 34003 34262 34264
= 431 193
refl 31425
law 34267
subst 34266 148 1921 30883 34268
subst 34236 34003 31632 34265 34269
subst 34236 31632 31445 34242 34270
subst 34236 31445 34232 34248 34271
mp 34235 34239 34272
mp 34219 34234 34273
+ 146 17
+ 34275 1
= 34276 32079
imp 34277 89
all 34278
imp 34279 89
= 34211 34275
imp 34281 89
all 34282
imp 34283 89
+ 1289 112
= 34225 34285
imp 34286 89
all 34287
imp 34288 89
+ 34285 1
= 34290 5
imp 34291 89
all 34292
imp 34293 89
imp 34294 34229
imp 34289 34295
+ 23412 51
+ 34297 1
= 34298 17
imp 34299 89
all 34300
imp 34301 89
= 34298 5
imp 34303 89
all 34304
imp 34305 89
imp 108 34306
imp 34302 34307
all 34308
+ 148 5
spec 125 34232 3613
spec 34309 34310 34311
spec 34296 17498 34312
= 147 146
imp 34314 89
all 34315
imp 34316 89
= 17890 1289
imp 34318 89
all 34319
imp 34320 89
= 34225 24201
imp 34322 89
all 34323
imp 34324 89
imp 223 34325
imp 34321 34326
+ 23412 1
= 34328 23412
imp 34329 89
all 34330
imp 34331 89
+ 23412 17
+ 34333 1
+ 23412 5
= 34334 34335
imp 34336 89
all 34337
imp 34338 89
imp 108 34339
imp 34332 34340
all 34341
= 2751 112
imp 34343 89
all 34344
imp 34345 89
+ 2750 17
+ 34347 1
= 34348 135
imp 34349 89
all 34350
imp 34351 89
imp 108 34352
imp 34346 34353
all 34354
all 34355
spec 144 148 3613
spec 34356 148 34357
spec 34342 51 34358
spec 34327 5 34359
spec 92 148 3613
mp 34317 34360 34361
mp 301 34362 3613
mp 34284 34313 34363
= 34310 17498
= 34275 1
imp 34366 34294
spec 110 34310 3613
spec 34367 17498 34368
= 1 32079
subst 34370 17498 32397 32546 32544
+ 1921 5
spec 32268 5 32269
= 34275 42
refl 34310
law 34375
subst 34374 148 1921 30883 34376
subst 34366 34372 32397 34373 34377
subst 34366 32397 17498 34371 34378
mp 34365 34369 34379
mp 34280 34364 34380
mp 34215 34274 34381
mp 34180 34209 34382
= 34185 395
imp 34384 89
all 34385
imp 34386 89
imp 121 34387
imp 18337 34388
* 1001 17
+ 34390 1
= 34391 16941
imp 34392 89
all 34393
imp 34394 89
imp 108 34395
imp 18347 34396
all 34397
* 3148 17
+ 34399 1
= 34400 148
imp 34401 89
all 34402
imp 34403 89
imp 108 34404
imp 18360 34405
all 34406
all 34407
spec 157 231 3613
spec 34408 17 34409
spec 34398 5 34410
spec 34389 1 34411
mp 430 34412 3613
mp 108 34413 3613
mp 34176 34383 34414
intro 34415
intro 34416
intro 34417
gen 34418
gen 34419
gen 34420
gen 34421
mp 443 34171 34422
intro 34423
imp 34107 284
imp 1518 34425
imp 610 34426
imp 34132 400
imp 34120 34428
imp 2230 34429
all 34430
imp 34147 17951
imp 3329 34432
imp 274 34433
all 34434
all 34435
spec 419 112 3613
spec 34436 17 34437
spec 34431 5 34438
spec 34427 1 34439
mp 274 34440 11706
mp 291 34441 3613
mp 325 34442 3613
mp 257 34443 18248
intro 34444
dne 34445
mp 255 3613 34446
intro 34447
spec 3 1 3613
= 279 1
* 0 5
spec 49 5 3613
= 279 11262
refl 69
law 34454
subst 34453 17 0 3613 34455
subst 34450 34451 0 34452 34456
subst 11157 69 0 34457 11162
subst 11151 2 1 34449 34458
subst 11151 1 112 26302 34459
mp 255 3613 34460
intro 34461
mp 11609 34448 34462
intro 34463
dne 34464
intro 34465
intro 34466
gen 34467
gen 34468
gen 34469
gen 34470
mp 426 34424 34471
intro 34472
mp 274 25970 3613
= 687 127
imp 34475 89
imp 16283 34476
imp 34477 89
= 15761 750
imp 34479 89
imp 15760 34480
imp 34481 89
imp 15701 89
imp 1766 34483
imp 23404 26204
imp 25987 34485
spec 26015 1 26065
spec 34486 17 34487
mp 25978 34488 3613
mp 26157 34489 3613
mp 15701 3613 3613
intro 34491
intro 34492
mp 34484 34490 34493
intro 34494
dne 34495
subst 34482 5 17 34496 3613
intro 34497
mp 26157 34498 26221
mp 390 3613 34499
intro 34500
gen 34501
mp 26151 3613 34502
intro 34503
dne 34504
intro 34505
mp 26152 34506 26235
intro 34507
mp 16283 34508 26243
intro 34509
mp 610 26255 3613
mp 26155 34510 34511
intro 34512
mp 281 34513 26094
intro 34514
mp 278 34515 26102
intro 34516
mp 284 34517 3613
mp 34478 3613 34518
intro 34519
gen 34520
mp 286 34474 34521
intro 34522
dne 34523
intro 34524
intro 34525
intro 34526
gen 34527
gen 34528
gen 34529
gen 34530
mp 420 34473 34531
intro 34532
= 359 193
imp 34534 89
all 34535
spec 224 127 3613
imp 2325 223
imp 29152 34538
spec 17805 168 17806
spec 34539 127 34540
imp 97 229
spec 175 0 3613
spec 34542 17 34543
mp 11693 34544 11699
mp 19898 34541 34545
intro 26219
intro 34547
mp 389 3613 34548
intro 34549
dne 34550
mp 384 34546 34551
mp 2230 34537 34552
imp 401 89
imp 9703 34554
imp 34555 89
* 193 127
+ 34557 112
= 34558 750
imp 34559 89
imp 7558 34560
imp 34561 89
* 193 17
+ 34563 5
= 34564 750
imp 34565 89
imp 173 34566
imp 34567 89
imp 16456 9827
imp 17060 34569
spec 214 127 3613
spec 34570 17 34571
= 380 168
imp 34573 89
all 34574
imp 34575 89
+ 31089 17
= 34577 757
+ 58 127
= 34579 757
imp 34580 614
imp 34578 34581
imp 34576 34582
= 358 231
imp 34584 89
all 34585
imp 34586 89
+ 32233 112
= 34588 902
+ 32735 359
= 34590 902
imp 34591 204
imp 34589 34592
imp 34587 34593
all 34594
= 1589 357
imp 34596 89
all 34597
imp 34598 89
+ 17498 127
= 34600 935
= 800 935
imp 34602 204
imp 34601 34603
imp 34599 34604
all 34605
all 34606
= 366 1469
= 369 1469
imp 34609 204
imp 34608 34610
imp 364 34611
all 34612
all 34613
all 34614
all 34615
spec 378 750 3613
spec 34616 1 34617
spec 28857 5 34618
spec 34607 112 34619
spec 34595 17 34620
spec 34583 127 34621
mp 173 34622 3613
mp 34565 34623 3613
mp 34559 34624 3613
mp 33825 34572 34625
= 1589 168
imp 34627 89
all 34628
imp 34629 89
+ 28999 127
= 34631 757
+ 58 17
= 34633 757
imp 34634 16456
imp 34632 34635
imp 34630 34636
= 1477 231
imp 34638 89
all 34639
imp 34640 89
+ 32233 359
= 34642 902
+ 32735 112
= 34644 902
imp 34645 204
imp 34643 34646
imp 34641 34647
all 34648
= 15731 357
imp 34650 89
all 34651
imp 34652 89
+ 17498 750
= 34654 935
imp 34655 34603
imp 34653 34656
all 34657
all 34658
spec 28857 112 34618
spec 34659 5 34660
spec 34649 127 34661
spec 34637 17 34662
mp 7558 34663 3613
mp 34559 34664 3613
mp 34565 34665 3613
mp 17009 34626 34666
mp 9703 3613 34667
+ 34557 5
= 34558 34669
= 10492 42
imp 34671 9703
spec 28782 5 28783
spec 34672 34557 34673
= 34631 1
= 34577 34633
subst 2566 127 17 34667 17127
refl 34564
law 34678
subst 34676 17 127 34677 34679
= 1 34577
subst 34681 34564 750 3613 34679
subst 20896 34564 34669 34680 34682
subst 34675 750 34669 34683 3613
mp 34670 34674 34684
mp 401 34668 34685
intro 34686
intro 34687
mp 34565 3613 3613
intro 34689
intro 34690
mp 34567 3613 34691
intro 34692
dne 34693
mp 34565 34688 34694
intro 34695
mp 173 3613 3613
intro 34697
intro 34698
mp 34567 3613 34699
intro 34700
dne 34701
mp 173 34696 34702
intro 34703
+ 1209 17
= 34705 757
imp 34706 89
imp 14420 34707
imp 34708 89
subst 34709 359 193 3613 3613
mp 34568 34704 34710
intro 34711
mp 34559 3613 3613
intro 34713
intro 34714
mp 34561 3613 34715
intro 34716
dne 34717
mp 34559 34712 34718
intro 34719
mp 7558 3613 3613
intro 34721
intro 34722
mp 34561 3613 34723
intro 34724
dne 34725
mp 7558 34720 34726
intro 34727
+ 18541 127
= 34729 757
imp 34730 89
imp 10690 34731
imp 34732 89
subst 34733 359 193 3613 3613
mp 34562 34728 34734
mp 34556 3613 34735
intro 34736
gen 34737
mp 34536 34553 34738
intro 34739
dne 34740
intro 34741
intro 34742
gen 34743
gen 34744
gen 34745
gen 34746
gen 34747
gen 34748
mp 413 34533 34749
intro 34750
s 28786
+ 34752 1
= 34753 28786
imp 34754 89
all 34755
imp 34756 89
spec 181 366 3613
+ 28801 1
= 34759 28786
imp 34760 89
all 34761
imp 34762 89
= 34753 28801
imp 34764 89
all 34765
imp 34766 89
+ 25738 359
s 34768
+ 34769 1
+ 34390 127
= 34770 34771
imp 34772 89
all 34773
imp 34774 89
+ 34771 1
= 34776 5
imp 34777 89
all 34778
imp 34779 89
= 34770 5
imp 34781 89
all 34782
imp 34783 89
imp 34780 34784
imp 34775 34785
* 3148 127
+ 34787 750
s 34788
+ 34789 1
= 34790 17
imp 34791 89
all 34792
imp 34793 89
= 34790 5
imp 34795 89
all 34796
imp 34797 89
imp 108 34798
imp 34794 34799
all 34800
s 366
spec 125 34802 3613
spec 34801 369 34803
spec 34786 366 34804
+ 25385 360
+ 34806 1
= 34807 28801
imp 34808 89
all 34809
imp 34810 89
= 34753 34806
imp 34812 89
all 34813
imp 34814 89
+ 25738 1001
= 34770 34816
imp 34817 89
all 34818
imp 34819 89
+ 34816 1
= 34821 5
imp 34822 89
all 34823
imp 34824 89
imp 34825 34784
imp 34820 34826
+ 365 357
spec 34801 34828 34803
spec 34827 369 34829
+ 25385 357
+ 34831 1
= 34832 34806
imp 34833 89
all 34834
imp 34835 89
= 34753 34831
imp 34837 89
all 34838
imp 34839 89
+ 25738 360
= 34770 34841
imp 34842 89
all 34843
imp 34844 89
+ 34841 1
= 34846 5
imp 34847 89
all 34848
imp 34849 89
imp 34850 34784
imp 34845 34851
+ 365 231
spec 34801 34853 34803
spec 34852 34828 34854
= 34802 34853
= 34752 1
imp 34857 34784
spec 110 34802 3613
spec 34858 34853 34859
= 1 34831
addS 365 112
law 34862
refl 34853
law 34864
subst 34861 34853 34802 34863 34865
mp 34856 34860 34866
mp 34840 34855 34867
+ 25385 1
= 34869 25385
imp 34870 89
all 34871
imp 34872 89
+ 25738 1
= 34874 25738
imp 34875 89
all 34876
imp 34877 89
+ 25738 5
= 34846 34879
imp 34880 89
all 34881
imp 34882 89
imp 10690 34883
imp 34878 34884
+ 34787 1
= 34886 34787
imp 34887 89
all 34888
imp 34889 89
+ 34787 17
+ 34891 1
+ 34787 5
= 34892 34893
imp 34894 89
all 34895
imp 34896 89
imp 108 34897
imp 34890 34898
all 34899
+ 27099 1
= 34901 112
imp 34902 89
all 34903
imp 34904 89
+ 27099 17
+ 34906 1
= 34907 135
imp 34908 89
all 34909
imp 34910 89
imp 108 34911
imp 34905 34912
all 34913
all 34914
spec 144 365 3613
spec 34915 365 34916
spec 34900 231 34917
spec 34885 357 34918
spec 92 365 3613
mp 34873 34919 34920
mp 364 34921 3613
mp 34836 34868 34922
mp 34815 34830 34923
+ 1182 1
= 34925 28801
imp 34926 89
all 34927
imp 34928 89
= 34807 1182
imp 34930 89
all 34931
imp 34932 89
= 34821 34390
imp 34934 89
all 34935
imp 34936 89
= 34391 5
imp 34938 89
all 34939
imp 34940 89
imp 34941 34825
imp 34937 34942
+ 34787 3148
+ 34944 1
= 34945 17
imp 34946 89
all 34947
imp 34948 89
= 34945 5
imp 34950 89
all 34951
imp 34952 89
imp 108 34953
imp 34949 34954
all 34955
spec 125 34828 3613
spec 34956 368 34957
spec 34943 369 34958
* 360 168
+ 34960 1
= 34961 1182
imp 34962 89
all 34963
imp 34964 89
= 34807 34960
imp 34966 89
all 34967
imp 34968 89
* 1001 231
= 34821 34970
imp 34971 89
all 34972
imp 34973 89
+ 34970 1
= 34975 5
imp 34976 89
all 34977
imp 34978 89
imp 34979 34825
imp 34974 34980
* 357 6
spec 34956 34982 34957
spec 34981 368 34983
= 34828 34982
= 34806 1
imp 34986 34825
spec 110 34828 3613
spec 34987 34982 34988
= 1 34960
mulS 357 5
law 34991
refl 34982
law 34993
subst 34990 34982 34828 34992 34994
mp 34985 34989 34995
mp 34969 34984 34996
= 34975 1590
imp 34998 89
all 34999
imp 35000 89
imp 14420 35001
imp 25737 35002
= 15731 3148
imp 35004 89
all 35005
imp 35006 89
= 34400 15585
imp 35008 89
all 35009
imp 35010 89
imp 108 35011
imp 35007 35012
all 35013
= 1415 112
imp 35015 89
all 35016
imp 35017 89
* 1414 17
+ 35019 1
= 35020 148
imp 35021 89
all 35022
imp 35023 89
imp 108 35024
imp 35018 35025
all 35026
all 35027
spec 157 357 3613
spec 35028 357 35029
spec 35014 6 35030
spec 35003 1 35031
mp 16703 35032 25771
mp 186 35033 3613
mp 34965 34997 35034
mp 34933 34959 35035
= 369 369
spec 34927 17 3613
mp 35037 35038 28915
intro 35039
mp 34929 35036 35040
mp 34811 34924 35041
mp 34767 34805 35042
= 369 366
= 28801 1
imp 35045 34780
spec 110 369 3613
spec 35046 366 35047
= 1 28786
refl 366
law 35050
subst 35049 366 359 3613 35051
subst 35045 359 366 35052 3613
mp 35044 35048 35053
mp 34763 35043 35054
mp 34757 34758 35055
intro 35056
mp 186 35057 18043
intro 35058
dne 35059
intro 35060
intro 35061
intro 35062
gen 35063
gen 35064
gen 35065
gen 35066
gen 35067
gen 35068
mp 379 34751 35069
intro 35070
imp 1748 89
spec 209 5 31311
imp 560 552
spec 206 5 3613
spec 35074 1 35075
mp 200 35076 3613
mp 204 35073 35077
spec 33806 1 33807
subst 1748 1 5 3613 11645
mp 104 35079 35080
mp 108 3613 35081
intro 35082
mp 35072 35078 35083
intro 35084
gen 35085
gen 35086
mp 356 35071 35087
intro 35088
imp 3197 89
all 35090
imp 35091 89
imp 223 35092
spec 266 5 3613
spec 35093 1 35094
mp 223 35095 19407
imp 34093 89
imp 34107 89
all 35098
imp 35099 89
spec 35098 1 3613
imp 284 34107
imp 400 34132
all 35103
imp 17951 34147
all 35105
all 35106
spec 329 112 3613
spec 35107 17 35108
spec 35104 5 35109
spec 35102 1 35110
mp 258 35111 3613
mp 325 35101 35112
intro 35113
mp 35100 3613 35114
intro 35115
gen 35116
mp 260 3613 35117
intro 35118
dne 35119
mp 35097 3613 35120
intro 35121
gen 35122
mp 263 35096 35123
intro 35124
dne 35125
mp 351 3613 35126
intro 35127
= 5 5
imp 191 35129
+ 59 17
= 35131 17
imp 35132 89
all 35133
imp 35134 89
imp 35135 89
imp 186 35136
imp 35137 89
imp 223 35138
imp 35139 89
imp 35130 35140
imp 35141 89
spec 349 5 3613
intro 15444
mp 35130 3613 35144
mp 223 18941 3613
mp 2531 35146 18948
intro 35147
dne 35148
intro 35149
mp 35139 35145 35150
intro 35151
mp 35142 35143 35152
intro 35153
mp 351 3613 35154
intro 35155
mp 192 35128 35156
intro 35157
dne 35158
gen 35159
gen 35160
mp 353 35089 35161
intro 35162
spec 16355 17 16356
imp 186 223
imp 2091 35165
spec 17805 193 17806
spec 35166 17 35167
spec 34542 1 34543
mp 97 35169 14428
mp 229 35168 35170
mp 253 35171 18256
mp 274 35164 35172
subst 311 17 0 3613 25282
mp 11688 35173 35174
intro 35175
dne 35176
intro 35177
mp 312 3613 35178
mp 253 3613 18256
spec 316 5 3613
mp 255 35181 18251
intro 35182
mp 318 35180 35183
intro 35184
intro 35185
mp 322 35179 35186
intro 35187
intro 35188
gen 35189
gen 35190
gen 35191
gen 35192
mp 330 35163 35193
intro 35194
imp 1081 89
all 35196
imp 35197 89
imp 17944 89
all 35199
imp 35200 89
spec 35199 5 3613
imp 284 1518
imp 400 34120
all 35204
imp 17951 3329
all 35206
all 35207
spec 295 112 3613
spec 35208 17 35209
spec 35205 5 35210
spec 35203 1 35211
mp 258 35212 3613
mp 291 35202 35213
intro 35214
mp 35201 3613 35215
intro 35216
gen 35217
mp 260 3613 35218
intro 35219
dne 35220
mp 35198 3613 35221
intro 35222
gen 35223
mp 263 35096 35224
intro 35225
dne 35226
mp 308 3613 35227
intro 35228
+ 16211 1
= 35230 17
imp 35231 89
imp 336 35232
imp 35233 89
imp 35234 89
all 35235
imp 35236 89
imp 223 35237
imp 35238 89
imp 1902 35239
imp 35240 89
spec 306 0 3613
mp 35238 19713 35150
intro 35243
mp 35241 35242 35244
intro 35245
mp 308 3613 35246
intro 35247
mp 192 35229 35248
intro 35249
dne 35250
gen 35251
gen 35252
mp 310 35195 35253
intro 35254
mp 270 3613 35178
spec 285 1 3613
mp 258 35257 3613
intro 35258
intro 35259
mp 288 35256 35260
intro 35261
intro 35262
gen 35263
gen 35264
gen 35265
gen 35266
mp 296 35255 35267
intro 35268
imp 1077 89
all 35270
imp 35271 89
imp 16344 89
all 35273
imp 35274 89
+ 32735 5
= 35276 127
imp 35277 89
all 35278
imp 35279 89
imp 35280 89
imp 14396 35281
imp 35282 89
imp 35283 89
all 35284
spec 248 1 3613
spec 247 17 35286
+ 17498 1
= 35288 359
imp 35289 89
imp 31112 35290
imp 35291 89
imp 35292 89
all 35293
imp 35294 89
imp 35295 89
all 35296
imp 35297 89
+ 365 1
= 35299 750
imp 35300 89
imp 31194 35301
imp 35302 89
imp 35303 89
all 35304
imp 35305 89
imp 35306 89
all 35307
imp 35308 89
spec 35307 1 3613
imp 799 35278
imp 35311 89
spec 35293 5 3613
mp 35277 28959 3613
intro 35314
mp 35312 35313 35315
intro 35316
mp 35295 35310 35317
intro 35318
mp 35309 3613 35319
intro 35320
gen 35321
mp 35279 3613 35322
intro 35323
dne 35324
intro 35325
mp 35280 3613 3613
intro 35327
intro 35328
mp 35282 3613 35329
intro 35330
dne 35331
mp 35280 35326 35332
intro 35333
mp 14396 3613 3613
intro 35335
intro 35336
mp 35282 3613 35337
intro 35338
dne 35339
mp 14396 35334 35340
intro 35341
mp 35283 35342 3613
mp 35298 3613 35343
intro 35344
gen 35345
mp 35285 35287 35346
intro 35347
dne 35348
subst 35275 193 5 19614 35349
mp 35272 3613 35350
intro 35351
gen 35352
mp 196 32734 35353
intro 35354
dne 35355
intro 35356
gen 35357
gen 35358
mp 267 35269 35359
intro 35360
= 237 168
imp 35362 89
all 35363
imp 35364 89
imp 35365 89
imp 235 35366
imp 35367 89
imp 35368 89
all 35369
imp 35370 89
imp 247 35371
all 35372
= 35276 0
imp 35374 89
all 35375
imp 35376 89
imp 35377 89
imp 14396 35378
imp 35379 89
imp 35380 89
all 35381
imp 35382 89
ind 247
+ 58 0
= 35385 0
imp 35386 89
all 35387
imp 35388 89
imp 35389 89
imp 229 35390
imp 35391 89
spec 35381 0 3613
* 193 0
+ 35394 0
= 35395 0
spec 35387 0 3613
* 6 0
+ 35398 0
= 35399 1
mul0 193
law 35401
add0 35394
law 35403
subst 35400 35394 0 35402 35404
mp 35396 35397 35405
intro 35406
mp 35389 33620 35407
intro 35408
mp 35392 35393 35409
intro 35410
mp 35383 35384 35411
+ 368 5
= 35413 231
imp 35414 89
all 35415
imp 35416 89
imp 35417 89
imp 31112 35418
imp 35419 89
imp 35420 89
all 35421
imp 35422 89
mp 241 3613 3613
intro 35424
intro 35425
mp 243 3613 35426
intro 35427
dne 35428
+ 28788 5
= 35430 357
imp 35431 89
all 35432
imp 35433 89
imp 35434 89
imp 31194 35435
imp 35436 89
imp 35437 89
all 35438
imp 35439 89
= 6 231
imp 35441 89
= 26652 357
imp 35443 89
all 35444
imp 35445 89
+ 368 168
= 35447 231
imp 35448 89
all 35449
imp 35450 89
imp 35451 89
imp 35446 35452
imp 35453 89
spec 35438 6 3613
imp 18215 89
= 2097 5
imp 35457 89
all 35458
imp 35459 89
imp 35456 35460
imp 14420 35461
spec 210 6 3613
spec 35462 231 35463
mp 27946 35464 3613
mp 35442 35465 3613
mp 35446 3613 35466
+ 236 6
= 35468 168
spec 35449 1 3613
+ 365 168
= 35471 1
s 237
s 28776
= 35474 193
refl 35473
law 35476
subst 35475 237 17 3613 35477
addS 236 5
law 35479
subst 35472 35473 168 35478 35480
mp 35469 35470 35481
intro 35482
mp 35451 35467 35483
intro 35484
mp 35454 35455 35485
intro 35486
mp 35440 3613 35487
intro 35488
+ 368 0
= 35490 231
imp 35491 89
all 35492
imp 35493 89
imp 35494 89
imp 29152 35495
imp 35496 89
spec 35438 0 3613
spec 229 112 3613
mp 29152 3613 35499
* 231 193
+ 35501 0
= 35502 168
spec 35492 193 3613
+ 34982 0
= 35505 1
+ 236 231
= 34828 1
+ 64 1
+ 64 168
= 35509 35510
= 1 357
refl 6
law 35513
subst 33677 6 231 3613 35514
subst 35512 231 6 35515 18111
+ 58 6
refl 35517
law 35518
subst 35511 6 231 35516 35519
subst 35508 35468 168 35481 35520
mulS 231 1
law 35522
add0 35501
law 35524
subst 35506 35501 35507 35523 35525
subst 35506 35507 168 35521 35526
mp 35503 35504 35527
intro 35528
mp 35494 35500 35529
intro 35530
mp 35497 35498 35531
intro 35532
mp 35440 3613 35533
intro 35534
mp 35442 35489 35535
intro 35536
dne 35537
mp 35440 3613 35538
intro 35539
gen 35540
mp 240 35429 35541
intro 35542
dne 35543
intro 35544
mp 243 3613 28943
intro 35546
dne 35547
mp 235 35545 35548
mp 35423 3613 35549
intro 35550
gen 35551
mp 246 3613 35552
intro 35553
dne 35554
intro 35555
gen 35556
mp 35373 35412 35557
gen 35558
mp 249 35361 35559
intro 35560
gen 35170
mp 230 35561 35562
intro 35563
mp 192 19570 35148
intro 35565
gen 35566
mp 225 35564 35567
intro 35568
+ 18219 1
= 35570 10865
imp 35571 89
all 35572
imp 35573 89
= 24920 18
imp 35575 89
all 35576
imp 35577 89
imp 35578 17637
all 35579
spec 166 5 3613
spec 35580 1 35581
spec 164 51 35582
= 169 10865
imp 35584 89
all 35585
imp 35586 89
= 35570 168
imp 35588 89
all 35589
imp 35590 89
+ 10491 1
= 35592 231
imp 35593 89
all 35594
imp 35595 89
= 35592 5
imp 35597 89
all 35598
imp 35599 89
imp 14420 35600
imp 35596 35601
+ 10496 1
= 35603 17
imp 35604 89
all 35605
imp 35606 89
= 35603 5
imp 35608 89
all 35609
imp 35610 89
imp 108 35611
imp 35607 35612
all 35613
spec 125 10865 3613
spec 35614 6 35615
spec 35602 10862 35616
= 10865 6
imp 18221 35600
spec 110 10865 3613
spec 35619 6 35620
subst 33677 6 8672 18234 35514
subst 18221 8672 6 35622 18218
mp 35618 35621 35623
mp 35591 35617 35624
= 7 10865
imp 35626 89
all 35627
imp 35628 89
imp 186 14420
imp 34576 35630
spec 25584 193 25585
spec 35631 10862 35632
mp 173 35633 3613
= 193 10862
spec 20490 10862 20491
subst 10866 10862 219 10864 10882
subst 10861 219 10862 35637 10884
mp 35635 35636 35638
mp 35629 35634 35639
mp 35587 35625 35640
mp 35574 35583 35641
intro 35642
gen 35643
gen 35644
mp 218 35569 35645
intro 35646
spec 25584 1 25585
spec 14422 5 35648
spec 26929 1 26930
mp 108 35650 3613
mp 187 35651 3613
mp 186 35649 35652
mp 204 35653 3613
mp 27983 27984 35654
intro 35655
dne 35656
intro 35657
intro 35658
gen 35659
gen 35660
mp 215 35647 35661
intro 35662
spec 428 1 3613
+ 357 5
= 35665 1
= 1 133
refl 135
law 35668
subst 35667 135 17 3613 35669
subst 311 17 135 35670 25282
= 35665 128
+ 112 193
+ 127 6
= 1 35674
= 35674 1
+ 127 8672
= 35677 1
+ 51 11253
= 35679 219
spec 10493 1 10494
refl 24901
law 35682
subst 35680 113 10450 35681 35683
+ 127 219
+ 51 128
= 35685 35686
spec 29997 51 29998
spec 35687 1 35688
subst 35678 24901 10462 35684 35689
= 35674 128
refl 35673
law 35692
subst 35691 193 219 10884 35693
subst 35676 24900 10462 35690 35694
subst 35675 35673 10462 35695 35693
+ 10456 1
+ 10459 5
= 35698 1
+ 10459 1
= 35700 35686
spec 10807 112 10808
spec 35701 1 35702
subst 35699 24901 10462 35684 35703
= 35665 13
refl 380
law 35706
subst 35705 231 10456 10515 35707
subst 35666 35697 10462 35704 35708
subst 35666 10462 35673 35696 35709
subst 35672 193 5 19614 35710
subst 35666 135 17 35671 35711
mp 2318 35664 35712
intro 35713
mp 430 3613 35714
intro 35715
gen 35716
mp 196 19571 35717
intro 35718
dne 35719
mp 2321 3613 35720
intro 35721
= 112 113
subst 35723 0 1 18948 24641
subst 1766 25 5 3613 35724
mp 37 3613 35725
intro 35726
dne 35727
mp 2321 3613 35728
intro 35729
mp 192 35722 35730
intro 35731
dne 35732
mp 2321 3613 35733
intro 35734
gen 35735
mp 107 3613 35736
intro 35737
dne 35738
intro 35739
intro 35740
gen 35741
gen 35742
mp 211 35663 35743
intro 35744
= 8 168
imp 35746 89
all 35747
imp 35748 89
imp 1997 35749
all 35750
imp 206 35751
all 35752
imp 97 89
imp 35754 2138
all 35755
ind 206
mp 97 3613 14428
intro 35758
dne 35759
intro 35760
gen 35761
mp 35756 35757 35762
= 25 231
imp 35764 89
all 35765
imp 35766 89
spec 175 1 3613
spec 174 17 35768
imp 19641 614
spec 35770 1 3613
spec 14020 1 14021
mp 121 35772 3613
subst 2325 193 5 19614 35773
mp 2321 3613 35774
intro 35775
mp 560 35771 35776
mp 552 35769 35777
subst 19904 193 5 19614 35778
mp 35767 3613 35779
intro 35780
gen 35781
mp 196 19571 35782
intro 35783
dne 35784
mp 35749 3613 35785
intro 35786
spec 97 6 3613
subst 2095 0 1 18948 35788
mp 35749 3613 35789
intro 35790
mp 192 35787 35791
intro 35792
dne 35793
intro 35794
gen 35795
intro 35796
gen 35797
mp 35753 35763 35798
mp 207 35745 35799
intro 35800
= 193 0
imp 35802 89
= 6 193
imp 35804 89
all 35805
imp 35806 89
imp 35803 35807
imp 198 35808
all 35809
imp 1900 89
= 0 193
imp 35812 89
all 35813
imp 35814 89
imp 35811 35815
ind 198
mp 1900 3613 11702
intro 35818
dne 35819
intro 35820
mp 35816 35817 35821
= 193 193
spec 35805 1 3613
refl 193
law 35825
mp 35823 35824 35826
intro 35827
intro 35828
intro 35829
gen 35830
mp 35810 35822 35831
mp 199 35801 35832
intro 35833
mp 186 35649 3613
spec 110 1 3613
spec 109 5 35836
subst 331 5 1 3613 15444
mp 1748 35837 35838
mp 204 35835 35839
mp 27983 27984 35840
intro 35841
intro 35842
gen 35843
gen 35844
mp 190 35834 35845
intro 35846
nz 1
law 35848
+ 5 193
= 35850 10870
+ 1 6
= 35852 10868
imp 35853 2086
= 23932 13
= 168 5
imp 35855 35856
all 35857
spec 46 193 3613
spec 35858 0 35859
spec 35854 5 35860
+ 17 6
= 35862 1
= 1 18222
refl 10870
law 35865
subst 35864 10870 5 14138 35866
subst 32002 5 10870 35867 3613
+ 17 8672
= 35869 1
+ 17 219
= 35871 32011
spec 29841 51 29842
spec 35872 1 35873
subst 35870 10465 31999 32009 35874
= 35862 25
refl 35850
law 35877
subst 35876 193 219 10884 35878
subst 35863 10464 31999 35875 35879
subst 35863 31999 7 32021 35880
subst 35863 7 10870 35868 35881
mp 35851 35861 35882
mp 35802 35849 35883
mp 89 3613 35884
intro 35885
gen 35886
mp 179 3613 35887
intro 35888
dne 35889
intro 35890
gen 35891
mp 182 35847 35892
intro 35893
spec 34574 1 3613
= 18314 193
= 1 135
refl 25
law 35898
subst 35897 25 5 3613 35899
subst 331 5 25 35900 15444
= 18314 1
+ 51 42
s 25
= 1 18315
= 18315 1
+ 42 51
+ 5 112
+ 35908 51
= 35909 1
+ 1 18192
spec 10466 17 10468
+ 1 18219
+ 5 10491
= 35914 8
refl 35913
law 35916
subst 35915 18219 18192 24876 35917
+ 35908 1
= 35919 29839
spec 22 17 10482
spec 35920 51 35921
subst 35910 35913 35911 35918 35922
subst 35910 35911 35903 35912 35923
s 42
= 1 35909
+ 42 0
s 35927
+ 35908 0
s 35929
= 35930 193
add0 42
law 35932
refl 35928
law 35934
subst 35931 35927 42 35933 35935
addS 42 0
law 35937
subst 35910 35928 35925 35936 35938
refl 35907
law 35940
subst 35926 35907 35925 35939 35941
= 18315 193
spec 18196 1 18197
refl 35904
law 35945
subst 35943 25 42 35944 35946
subst 35906 35925 35907 35942 35947
subst 35906 35907 35903 35924 35948
subst 35905 35904 35903 35949 35946
+ 10456 5
= 35951 1
+ 51 135
= 35953 219
refl 32011
law 35955
subst 35954 25 42 35944 35956
= 35697 24901
spec 10807 17 10808
spec 35958 1 35959
subst 35952 32011 35903 35957 35960
= 18314 13
refl 169
law 35963
subst 35962 168 18192 24889 35964
subst 35902 32010 35903 35961 35965
subst 35902 35903 35904 35950 35966
subst 35896 25 5 35901 35967
mp 170 35895 35968
intro 35969
mp 34576 3613 35970
intro 35971
gen 35972
mp 107 3613 35973
intro 35974
dne 35975
intro 35976
gen 35977
gen 35978
mp 176 35894 35979
intro 35980
spec 130 1 3613
+ 113 5
= 35983 18
= 24920 113
= 11253 112
imp 35985 35986
= 27467 8
= 27466 5
imp 35988 35989
all 35990
spec 40 113 3613
spec 35991 17 35992
spec 35987 5 35993
+ 11253 17
= 35995 1
+ 1 35908
+ 133 5
= 1 35998
= 35998 1
+ 24845 5
= 36001 1
+ 5 10450
spec 32 112 29857
+ 17 11253
= 36005 25
refl 29839
law 36007
subst 36006 113 10450 35681 36008
+ 24845 1
+ 17 128
= 36010 36011
spec 29524 112 29525
spec 36012 1 36013
subst 36002 29839 36003 36009 36014
subst 36002 36003 35997 36004 36015
= 35998 13
spec 10493 5 10494
refl 159
law 36019
subst 36017 135 35908 36018 36020
subst 36000 35919 35997 36016 36021
subst 35999 159 35997 36022 36020
+ 10450 5
+ 10553 17
= 36025 1
+ 1 135
+ 5 133
= 36028 8
refl 36027
law 36030
subst 36029 135 35908 36018 36031
spec 10571 5 10572
subst 36026 36027 35997 36032 36033
= 35995 42
refl 35983
law 36036
subst 36035 113 10450 35681 36037
subst 35996 36024 35997 36034 36038
subst 35996 35997 159 36023 36039
subst 35996 159 18 3613 36040
mp 35984 35994 36041
mp 114 35982 36042
intro 36043
mp 132 3613 36044
intro 36045
gen 36046
mp 162 3613 36047
intro 36048
dne 36049
intro 36050
gen 36051
gen 36052
gen 36053
mp 167 35981 36054
intro 36055
= 17890 146
imp 36057 89
all 36058
imp 36059 89
= 34328 1289
imp 36061 89
all 36062
imp 36063 89
+ 1921 9965
+ 1289 36065
= 36066 146
spec 36062 36065 3613
+ 24244 64
+ 23412 36069
= 36070 1209
= 1 29418
refl 717
law 36073
subst 36072 717 127 3613 36074
subst 2566 127 717 36075 17127
* 29418 5
+ 24244 36077
+ 23412 36078
* 29418 1
= 36079 36080
= 1 11253
refl 113
law 36083
subst 36082 113 17 3613 36084
subst 311 17 113 36085 25282
= 36079 1
+ 1921 1009
+ 18541 36088
+ 64 36089
* 717 113
* 29418 11253
= 1 36092
= 36092 1
+ 5 359
* 36095 10450
+ 17 750
* 36097 10553
= 36098 1
+ 64 1921
+ 18541 1009
+ 36100 36101
+ 2139 24244
+ 1088 11311
+ 36103 36104
= 36105 1
+ 1921 36101
+ 64 36107
+ 24244 36104
+ 2139 36109
= 36110 11152
+ 24244 9016
+ 1088 24316
= 36112 36113
spec 32426 18541 32427
spec 36114 1009 36115
refl 36108
law 36117
subst 36111 36107 36089 36116 36118
+ 36103 1
+ 2139 24316
= 36120 36121
spec 30333 1921 30334
spec 36122 36101 36123
subst 36106 36108 36090 36119 36124
* 5 10450
* 359 10450
+ 36126 36127
* 17 10553
* 750 10553
+ 36129 36130
= 36131 1
+ 36100 36127
+ 36103 36130
= 36134 36120
= 36130 1
+ 18974 1289
+ 23451 23412
= 36138 1
+ 18541 1289
+ 1088 23412
= 36141 9016
spec 23936 112 23937
refl 36140
law 36144
subst 36142 1289 1009 36143 36145
+ 1 23412
= 36138 36147
refl 36137
law 36149
subst 36148 18974 18541 23938 36150
subst 36139 36140 36101 36146 36151
spec 24310 112 24311
subst 36136 36137 36101 36152 36153
refl 36133
law 36155
subst 36135 36127 36101 36154 36156
+ 1 36130
= 36131 36158
= 36129 1
+ 59 1921
+ 69 24244
= 36162 24245
refl 36161
law 36164
subst 36163 59 64 31514 36165
spec 29626 1 29627
spec 72 112 36167
subst 36160 36161 36100 36166 36168
refl 36128
law 36170
subst 36159 36126 36100 36169 36171
subst 36132 36133 36102 36157 36172
* 36097 1
+ 70 23934
= 36174 36175
* 135 1
+ 313 59
= 36177 36178
all 36179
spec 80 5 3613
spec 36180 359 36181
spec 36176 10450 36182
subst 36099 36128 36102 36173 36183
subst 36099 36102 36090 36125 36184
* 36095 113
* 36097 11253
= 36187 36174
refl 36186
law 36189
subst 36188 113 10450 35681 36190
* 1 11253
= 36092 36192
spec 24105 5 24106
refl 36091
law 36195
subst 36193 717 36095 36194 36196
subst 36094 36186 36096 36191 36197
subst 36094 36096 36090 36185 36198
subst 36093 36091 36090 36199 36196
+ 18541 1921
+ 64 36201
+ 1009 36202
+ 1088 24244
+ 2139 36204
+ 11311 36205
= 36206 1
+ 1009 36201
+ 64 36208
+ 11311 36204
+ 2139 36210
= 36211 11152
= 36210 1
+ 1009 1921
+ 18541 36214
+ 11311 24244
+ 1088 36216
= 36217 9016
+ 11311 1
+ 1 11311
= 36219 36220
spec 15 1009 3613
spec 36221 1921 36222
refl 36215
law 36224
subst 36218 36214 36088 36223 36225
+ 11311 9016
+ 1088 36219
= 36227 36228
+ 26411 8
+ 26411 1
+ 5 36231
= 36230 36232
all 36233
spec 34 1009 3613
spec 36234 18541 36235
spec 36229 1921 36236
subst 36213 36215 36089 36226 36237
refl 36209
law 36239
subst 36212 36208 36089 36238 36240
+ 11311 11152
+ 2139 36219
= 36242 36243
spec 36234 64 36235
spec 36244 36201 36245
subst 36207 36209 36090 36241 36246
* 717 1
+ 1921 36248
+ 1009 36249
+ 11311 36078
= 36251 36219
= 36078 1
+ 64 18541
+ 1921 36254
+ 2139 1088
+ 24244 36256
= 36257 1
+ 1921 18541
+ 64 36259
+ 24244 1088
+ 2139 36261
= 36262 11152
spec 32268 18541 32269
refl 36260
law 36265
subst 36263 36259 36201 36264 36266
+ 24244 11152
= 36268 36121
spec 32426 64 32427
spec 36269 18541 36270
subst 36258 36260 36202 36267 36271
= 36078 24316
= 36077 1
* 36095 1
* 36097 5
= 36276 1
+ 59 18974
+ 69 23451
= 36279 1
+ 64 18974
+ 2139 23451
= 36282 11152
refl 36281
law 36284
subst 36283 18974 18541 23938 36285
= 36279 24117
refl 36278
law 36288
subst 36287 59 64 31514 36289
subst 36280 36281 36254 36286 36290
spec 36176 1 36182
subst 36277 36278 36254 36291 36292
= 36077 64
refl 36248
law 36295
subst 36294 717 36095 36194 36296
subst 36274 36275 36254 36293 36297
refl 36249
law 36299
subst 36273 36248 36254 36298 36300
subst 36253 36255 36202 36272 36301
refl 36250
law 36303
subst 36252 36249 36202 36302 36304
+ 1 36078
= 36079 36306
+ 1289 36249
refl 36308
law 36309
subst 36307 1289 1009 36143 36310
subst 36087 36250 36203 36305 36311
subst 36087 36203 36090 36247 36312
subst 36087 36090 36091 36200 36313
subst 36081 113 17 36086 36314
subst 36071 717 127 36076 36315
mp 36067 36068 36316
intro 36317
mp 36064 3613 36318
intro 36319
gen 36320
mp 116 3613 36321
intro 36322
dne 36323
mp 36060 3613 36324
intro 36325
gen 36326
mp 131 3613 36327
intro 36328
dne 36329
intro 36330
intro 36331
gen 36332
gen 36333
gen 36334
gen 36335
mp 158 36056 36336
intro 36337
+ 18283 1
= 36339 133
imp 36340 89
all 36341
imp 36342 89
+ 1292 1
= 36344 18283
imp 36345 89
all 36346
imp 36347 89
+ 18283 8
= 36349 133
spec 36346 8 3613
+ 1292 18
= 36352 10450
+ 29418 1
= 36352 36354
= 36352 1
+ 5 24896
+ 1 36357
+ 717 113
+ 29418 11253
= 1 36360
= 36360 1
+ 36095 10450
+ 36097 10553
= 36364 1
+ 1 24896
+ 5 36366
spec 32 24896 29857
+ 359 10450
+ 5 36369
+ 750 10553
+ 17 36371
= 36372 25
= 36371 1
+ 1 18283
+ 5 1292
= 36376 8
spec 24105 112 24106
refl 36375
law 36379
subst 36377 18283 24896 36378 36380
+ 757 8
+ 5 4912
= 36382 36383
all 36384
spec 34 359 3613
spec 36385 1 36386
spec 24868 112 36387
subst 36374 36375 36366 36381 36388
refl 36370
law 36390
subst 36373 36369 36366 36389 36391
+ 36097 1
+ 17 4844
= 36393 36394
spec 29524 359 29525
spec 36395 10450 36396
subst 36365 36370 36367 36392 36397
subst 36365 36367 36358 36368 36398
+ 36095 113
+ 36097 11253
= 36401 36393
refl 36400
law 36403
subst 36402 113 10450 35681 36404
+ 1 11253
= 36360 36406
refl 36359
law 36408
subst 36407 717 36095 36194 36409
subst 36362 36400 36363 36405 36410
subst 36362 36363 36358 36399 36411
subst 36361 36359 36358 36412 36409
+ 24896 13
+ 127 750
+ 36415 29568
= 36416 1
+ 1 36095
+ 112 36418
+ 5 36097
+ 127 36420
= 36421 1
+ 112 36095
+ 1 36423
+ 127 36097
+ 5 36425
= 36426 8
+ 127 25
= 36428 36011
spec 29997 5 29998
spec 36429 359 36430
refl 36424
law 36432
subst 36427 36423 36357 36431 36433
spec 24904 36095 30005
subst 36422 36424 36358 36434 36435
+ 359 13
+ 112 36437
+ 750 29568
+ 127 36439
= 36440 128
= 36439 1
+ 1 717
+ 5 29418
= 36444 8
refl 36443
law 36446
subst 36445 717 36095 36194 36447
spec 24868 5 36387
subst 36442 36443 36418 36448 36449
refl 36438
law 36451
subst 36441 36437 36418 36450 36452
+ 36415 1
+ 127 4844
= 36454 36455
+ 717 1
= 36457 29994
all 36458
spec 23 112 3613
spec 36459 359 36460
spec 36456 13 36461
subst 36417 36438 36419 36453 36462
subst 36417 36419 36358 36436 36463
+ 24896 8
+ 36415 18
= 36466 36454
refl 36465
law 36468
subst 36467 8 13 29800 36469
+ 1 18
= 36352 36471
refl 36349
law 36473
subst 36472 18283 24896 36378 36474
subst 36356 36465 36414 36470 36475
subst 36356 36414 36358 36464 36476
subst 36356 36358 36359 36413 36477
subst 36355 113 17 36086 36478
subst 36353 717 127 36076 36479
mp 36350 36351 36480
intro 36481
mp 36348 3613 36482
intro 36483
gen 36484
mp 116 3613 36485
intro 36486
dne 36487
mp 36343 3613 36488
intro 36489
gen 36490
mp 131 3613 36491
intro 36492
dne 36493
intro 36494
intro 36495
gen 36496
gen 36497
gen 36498
gen 36499
mp 145 36338 36500
intro 36501
= 24903 17
spec 33823 8 3613
+ 359 18
= 36505 1
= 36505 13
= 1 27466
subst 36508 11253 112 3613 27592
subst 2569 112 11253 36509 14758
+ 1 10553
+ 27466 5
= 1 36512
= 36512 1
+ 27756 5
= 36515 1
+ 5 10492
spec 32 127 29857
+ 17 717
= 36519 25
spec 24857 1 24858
refl 10570
law 36522
subst 36520 128 10492 36521 36523
+ 27756 1
+ 17 2244
= 36525 36526
spec 29524 127 29525
spec 36527 1 36528
subst 36516 10570 36517 36524 36529
subst 36516 36517 36511 36518 36530
= 36512 13
spec 24857 5 24858
refl 24920
law 36534
subst 36532 11253 10553 36533 36535
subst 36514 10569 36511 36531 36536
subst 36513 24920 36511 36537 36535
+ 127 13
+ 359 29568
= 36540 1
+ 5 27466
= 36542 8
refl 36406
law 36544
subst 36543 11253 10553 36533 36545
spec 24869 1 24870
spec 29996 5 36547
subst 36541 36406 36511 36546 36548
= 36505 2244
refl 24903
law 36551
subst 36550 8 13 29800 36552
subst 36506 36539 36511 36549 36553
subst 36506 36511 24920 36538 36554
subst 36507 11253 112 36510 36555
subst 36506 113 17 36086 36556
mp 36503 36504 36557
intro 36558
mp 33825 3613 36559
intro 36560
gen 36561
mp 116 3613 36562
intro 36563
dne 36564
mp 17637 3613 36565
intro 36566
gen 36567
mp 116 3613 36568
intro 36569
dne 36570
intro 36571
intro 36572
gen 36573
gen 36574
gen 36575
mp 126 36502 36576
intro 36577
= 10870 1
spec 106 0 3613
= 18222 1
subst 36581 5 1 3613 14138
mp 36579 36580 36582
intro 36583
intro 36584
gen 36585
gen 36586
mp 111 36578 36587
intro 36588
= 10862 193
spec 100 51 3613
= 1 6
subst 36592 193 219 10884 35826
subst 10867 219 193 36593 10864
mp 36590 36591 36594
intro 36595
gen 36596
mp 103 36589 36597
intro 36598
spec 95 1 3613
mp 3 36600 34449
intro 36601
gen 36602
mp 98 36599 36603
intro 36604
= 10868 1
spec 90 0 3613
mp 36606 36607 10874
intro 36608
gen 36609
mp 93 36605 36610
intro 36611
* 69 193
* 5 193
* 17 36614
= 36613 36615
imp 84 36616
all 36617
* 59 0
* 5 19551
= 36619 36620
ind 84
* 69 0
= 36623 1
= 16162 70
= 1 16211
mul0 1
law 36627
refl 19551
law 36629
subst 36626 19551 0 36628 36630
refl 16211
law 36632
subst 36625 0 19551 36631 36633
= 1 16162
subst 36635 16211 0 16226 36633
subst 2531 16211 36620 36634 36636
mul0 59
law 36638
subst 36624 0 36620 36637 36639
mp 36621 36622 36640
* 279 6
= 36642 1
+ 82 69
* 279 5
+ 36645 279
= 36646 1
+ 83 69
+ 32674 279
= 36649 1
+ 59 5
* 17 36651
+ 69 17
* 112 36653
= 36654 313
= 1 2363
mulS 5 1
law 36657
refl 36614
law 36659
subst 36656 36614 36651 36658 36660
refl 36652
law 36662
subst 36655 36651 36614 36661 36663
= 1 36654
* 112 254
+ 32674 313
= 36666 36667
spec 9968 59 9969
spec 36668 5 36669
subst 36665 36652 36648 36670 36663
subst 36650 36652 36615 36664 36671
= 36646 11244
refl 36644
law 36674
subst 36673 82 83 3613 36675
subst 36647 36648 36615 36672 36676
mulS 69 1
law 36678
subst 36643 36644 36615 36677 36679
intro 36680
gen 36681
mp 36618 36641 36682
gen 36683
gen 36684
mp 87 36612 36685
intro 36686
* 18165 5
= 36688 1
* 1 18
* 5 18165
= 36691 1
+ 11262 64
+ 1921 2139
= 36694 1
+ 70 64
+ 148 2139
= 36697 1070
spec 66 1 3613
spec 65 5 36699
refl 36696
law 36701
subst 36698 64 59 36700 36702
= 36694 11075
spec 65 17 36699
refl 36693
law 36706
subst 36704 11262 70 36705 36707
subst 36695 36696 77 36703 36708
* 5 113
+ 1921 59
= 36710 36711
spec 73 17 29662
spec 36712 5 36713
subst 36692 36693 77 36709 36714
* 18165 1
* 1 18165
= 36716 36717
spec 66 18 3613
spec 36718 1 36719
subst 36689 36690 77 36715 36720
gen 36721
gen 36722
gen 36723
mp 81 36687 36724
intro 36725
* 17 35850
* 17 193
+ 69 36728
= 36727 36729
imp 72 36730
all 36731
* 5 10868
+ 59 16211
= 36733 36734
ind 72
* 17 10870
= 36737 1
= 69 1
+ 59 0
+ 69 0
= 36741 254
refl 36740
law 36743
subst 36742 0 16211 36636 36744
= 1 36741
add0 59
law 36747
subst 36746 36740 59 36748 36744
subst 36739 36740 36734 36745 36749
= 36737 70
refl 36733
law 36752
subst 36751 10868 1 10874 36753
subst 36738 59 36734 36750 36754
mp 36735 36736 36755
* 112 35862
= 36757 1
* 17 9
s 18
* 112 36760
= 36761 1
+ 68 17
* 112 18
+ 36764 112
= 36765 1
+ 71 17
+ 279 148
+ 36768 112
= 36769 1
+ 70 17
+ 69 36771
+ 148 112
+ 279 36773
= 36774 280
* 112 6
= 1 36776
mulS 17 1
law 36778
refl 36728
law 36780
subst 36777 36728 36771 36779 36781
refl 36772
law 36783
subst 36775 36771 36728 36782 36784
+ 36768 1
+ 279 1070
= 36786 36787
+ 25974 1
+ 385 8
= 36789 36790
all 36791
spec 23 69 3613
spec 36792 70 36793
spec 36788 17 36794
subst 36770 36772 36729 36785 36795
= 36765 10450
refl 36763
law 36798
subst 36797 68 71 3613 36799
subst 36766 36767 36729 36796 36800
mulS 17 8
law 36802
subst 36762 36763 36729 36801 36803
= 36757 313
addS 5 1
law 36806
refl 36727
law 36808
subst 36805 35850 9 36807 36809
subst 36758 36759 36729 36804 36810
intro 36811
gen 36812
mp 36732 36756 36813
gen 36814
gen 36815
mp 75 36726 36816
intro 36817
= 36614 33496
imp 65 36819
all 36820
= 19551 48
ind 65
= 16211 1
= 1 34451
spec 49 1 3613
refl 48
law 36827
subst 36825 48 0 36826 36828
subst 36824 0 48 36829 36628
mp 36822 36823 36830
= 2363 1
= 36653 1
+ 64 5
* 6 17
= 1 36835
spec 62 1 3613
spec 61 5 36837
refl 33496
law 36839
subst 36836 33496 36834 36838 36840
= 36653 42
refl 36651
law 36843
subst 36842 59 64 3613 36844
subst 36833 36834 33496 36841 36845
subst 36832 36651 33496 36846 36658
intro 36847
gen 36848
mp 36821 36831 36849
gen 36850
mp 67 36818 36851
intro 36852
* 6 193
+ 36614 193
= 36854 36855
imp 61 36856
all 36857
+ 19551 0
= 35394 36859
ind 61
= 35398 1
= 1 16212
add0 19551
law 36864
refl 36859
law 36866
subst 36863 36859 19551 36865 36867
subst 2531 19551 36859 36868 36631
subst 36862 0 36859 36869 35402
mp 36860 36861 36870
* 168 6
= 36872 1
+ 32233 168
= 36874 1
+ 60 6
+ 69 5
+ 36877 168
= 36878 1
+ 60 5
s 36880
+ 36877 17
s 36882
= 36883 1
+ 36651 1
s 36885
+ 36653 5
s 36887
= 36888 1
+ 36651 193
+ 36653 6
= 36891 35852
refl 36890
law 36893
subst 36892 36651 36614 36661 36894
= 1 36891
addS 36651 1
law 36897
subst 36896 36890 36886 36898 36894
subst 36889 36890 36855 36895 36899
= 36883 193
+ 36877 1
+ 254 5
= 36902 36903
+ 687 1
+ 280 5
= 36905 36906
all 36907
spec 29 59 3613
spec 36908 1 36909
spec 36904 5 36910
refl 36881
law 36912
subst 36901 36880 36885 36911 36913
subst 36884 36886 36855 36900 36914
addS 60 5
law 36916
subst 36879 36881 36855 36915 36917
= 36874 23932
subst 36919 58 60 3613 35519
subst 36875 36876 36855 36918 36920
mulS 6 1
law 36922
subst 36873 35517 36855 36921 36923
intro 36924
gen 36925
mp 36858 36871 36926
gen 36927
mp 63 36853 36928
intro 36929
* 51 193
= 36931 193
imp 56 36932
all 36933
* 51 0
= 36935 0
ind 56
mul0 51
law 36938
mp 36936 36937 36939
* 51 6
= 36941 1
+ 55 51
+ 452 51
= 36944 1
+ 55 0
s 36946
s 14107
= 36948 1
subst 20495 55 1 3613 20497
= 36948 193
add0 55
law 36952
refl 36947
law 36954
subst 36951 36946 55 36953 36955
subst 36949 20486 193 36950 36956
addS 55 0
law 36958
subst 36945 36947 193 36957 36959
mulS 51 1
law 36961
subst 36942 36943 193 36960 36962
intro 36963
gen 36964
mp 36934 36940 36965
mp 57 36930 36966
intro 36967
= 29610 1
+ 19551 1
+ 16211 5
= 36971 1
= 36971 13
refl 36970
law 36974
subst 36973 19551 0 36628 36975
subst 36972 2 1 34449 36976
mulS 1 0
law 36978
subst 36969 36970 1 36977 36979
gen 36980
mp 54 36968 36981
intro 36982
* 0 193
= 36984 0
imp 49 36985
all 36986
* 0 0
= 36988 0
ind 49
mul0 0
law 36991
mp 36989 36990 36992
* 0 6
= 36994 1
+ 48 0
+ 34451 0
= 36997 1
add0 48
law 36999
subst 36998 48 0 3613 37000
mulS 0 1
law 37002
subst 36995 36996 0 37001 37003
intro 37004
gen 37005
mp 36987 36993 37006
mp 50 36983 37007
intro 37008
= 113 25
imp 37010 14455
= 128 8
imp 37012 5675
all 37013
spec 40 17 3613
spec 37014 5 37015
spec 37011 1 37016
= 135 1
= 35908 1
spec 14 5 10863
subst 37019 13 8 37020 3613
subst 37018 42 8 37021 35944
mp 36 37017 37022
intro 37023
gen 37024
gen 37025
gen 37026
mp 47 37009 37027
intro 37028
+ 17 193
= 37030 35850
imp 37031 37
imp 38 37032
all 37033
= 10870 10868
imp 37035 104
ind 38
subst 36581 10868 1 10874 3613
subst 402 10870 1 37038 35867
intro 37039
mp 37036 37037 37040
= 35904 9
inj 25 8
law 37043
+ 112 6
= 37045 1
subst 37046 35850 9 36807 3613
= 1 37045
addS 17 1
law 37049
refl 37030
law 37051
subst 37048 37030 35904 37050 37052
subst 35906 37030 9 37047 37053
mp 37042 37044 37054
mp 36 3613 37055
intro 37056
intro 37057
gen 37058
mp 37034 37041 37059
gen 37060
gen 37061
mp 41 37029 37062
intro 37063
+ 112 18
= 37065 1
+ 18165 5
= 37067 1
+ 29568 1
+ 17 112
+ 37070 1
= 37071 30254
spec 29524 17 29525
spec 37072 1 37073
= 37067 13
spec 18196 5 18197
refl 19
law 37077
subst 37075 18 29568 37076 37078
subst 37068 37069 31 37074 37079
= 1 37067
+ 18165 1
= 37082 30253
spec 24922 5 24923
spec 37083 1 37084
subst 37081 19 20 37085 37078
subst 37066 19 31 37080 37086
gen 37087
gen 37088
gen 37089
mp 35 37064 37090
intro 37091
+ 17 13
+ 135 17
= 1 37094
spec 24922 1 24923
spec 29523 5 37096
refl 26
law 37098
subst 37095 26 37093 37097 37099
= 37065 113
refl 20
law 37102
subst 37101 8 13 29800 37103
subst 37066 37093 26 37100 37104
subst 37068 20 26 37105 37085
gen 37106
gen 37107
gen 37108
mp 30 37092 37109
intro 37110
+ 18 193
+ 17 35850
= 37112 37113
imp 21 37114
all 37115
+ 8 0
+ 5 10868
= 37117 37118
ind 21
+ 18 0
= 37121 1
= 18 25
= 1 10870
refl 10868
law 37125
subst 37124 10868 1 10874 37126
refl 8
law 37128
subst 37123 1 10868 37127 37129
add0 8
law 37131
subst 37122 8 37118 37130 37132
mp 37119 37120 37133
+ 18165 6
= 37135 1
s 19
s 37067
= 37138 1
s 20
s 37065
= 37141 1
+ 17 9
+ 112 36760
= 37144 113
= 1 35862
subst 37146 35850 9 36807 35878
refl 37143
law 37148
subst 37145 9 35850 37147 37149
= 1 37144
addS 17 8
law 37152
subst 37151 37143 37140 37153 37149
subst 37142 37143 37113 37150 37154
= 37138 193
refl 37137
law 37157
subst 37156 19 20 3613 37158
subst 37139 37140 37113 37155 37159
addS 18 1
law 37161
subst 37136 37137 37113 37160 37162
intro 37163
gen 37164
mp 37116 37134 37165
gen 37166
gen 37167
mp 24 37111 37168
intro 37169
= 35850 31994
imp 14 37171
all 37172
= 10868 2
ind 14
+ 0 5
= 1 37176
refl 2
law 37178
subst 37177 2 1 34449 37179
subst 36579 1 2 37180 10874
mp 37174 37175 37181
= 36760 1
s 13
= 1 31997
spec 11 1 3613
spec 10 5 37186
subst 37185 31994 37184 37187 32026
= 36760 193
refl 9
law 37190
subst 37189 8 13 3613 37191
subst 37183 37184 31994 37188 37192
subst 35863 9 31994 37193 36807
intro 37194
gen 37195
mp 37173 37182 37196
gen 37197
mp 16 37170 37198
intro 37199
+ 6 193
s 35850
= 37201 37202
imp 10 37203
all 37204
+ 193 0
= 37206 10869
ind 10
+ 6 0
= 37209 1
subst 35804 1 10868 37127 35826
add0 193
law 37212
subst 37210 193 10869 37211 37213
mp 37207 37208 37214
+ 168 6
= 37216 1
s 7
s 32000
= 37219 1
s 9
s 36760
= 37222 193
refl 37221
law 37224
subst 37223 9 35850 37147 37225
= 37219 193
refl 37218
law 37228
subst 37227 7 9 3613 37229
subst 37220 37221 37202 37226 37230
addS 6 1
law 37232
subst 37217 37218 37202 37231 37233
intro 37234
gen 37235
mp 37205 37215 37236
gen 37237
mp 12 37200 37238
intro 37239
+ 0 193
= 37241 193
imp 3 37242
all 37243
= 16221 0
ind 3
mp 37245 37246 16223
+ 0 6
= 37248 1
s 2
s 37176
= 37251 193
refl 37250
law 37253
subst 37252 2 1 3613 37254
addS 0 1
law 37256
subst 37249 37250 193 37255 37257
intro 37258
gen 37259
mp 37244 37247 37260
mp 4 37240 37261"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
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
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 1 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = (Nat.succ 0)) → False)) → False) → (((∀ n11 : Nat, (((n9 + n11) = (Nat.succ 0)) → False)) → False) → (((∀ n11 : Nat, (((n10 + n11) = (Nat.succ 0)) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n12 = 0) → (n13 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n13) + n19) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n14 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n14) + n19) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n15 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n15) + n19) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((n13 = 0) → (n18 = (n1 * n17))) → (((((n14 = 0) → (n18 = (n2 * n16))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) → ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n12 = 0) → (n13 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n13) + n19) = (((Nat.succ (Nat.succ 0)) * n4) + n8)) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n14 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n14) + n19) = (((Nat.succ (Nat.succ 0)) * n5) + n9)) → False)) → False) → False)) → False)) → False)) → False) → (((((n12 = 0) → (n15 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n12) → False)) → False) → ((((n12 * n15) + n19) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((n13 = 0) → (n18 = (n1 * n17))) → (((((n14 = 0) → (n18 = (n2 * n16))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) → ((((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) → ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((((((Nat.succ (Nat.succ 0)) * n4) + n8) = 0) → False) → ((((((Nat.succ (Nat.succ 0)) * n5) + n9) = 0) → False) → (((((n8 = 0) → ((n9 = 0) → (n10 = n0))) → (((((n8 = 0) → ((n9 = (Nat.succ 0)) → (n10 = n1))) → (((((n8 = (Nat.succ 0)) → ((n9 = 0) → (n10 = n2))) → (((n8 = (Nat.succ 0)) → ((n9 = (Nat.succ 0)) → (n10 = n3))) → False)) → False) → False)) → False) → False)) → False) → (n7 = (((Nat.succ (Nat.succ 0)) * n6) + n10))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = (Nat.succ 0))) → ((∃ n11 : Nat, ((n9 + n11) = (Nat.succ 0))) → ((∃ n11 : Nat, ((n10 + n11) = (Nat.succ 0))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)))))))) → ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n13) + n19) = n4))))) → ((((n12 = 0) → (n14 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n14) + n19) = n5))))) → ((((n12 = 0) → (n15 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n15) + n19) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15))))) → (((n13 = 0) → (n18 = (n1 * n17))) ∧ (((n14 = 0) → (n18 = (n2 * n16))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) ∧ (((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))))))))))))))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * (Nat.succ (Nat.succ 0)))) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n12)))))))) → ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n13) + n19) = (((Nat.succ (Nat.succ 0)) * n4) + n8)))))) → ((((n12 = 0) → (n14 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n14) + n19) = (((Nat.succ (Nat.succ 0)) * n5) + n9)))))) → ((((n12 = 0) → (n15 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n12)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n12)) ∧ (((n12 * n15) + n19) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n16 = n13)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n16) = n13))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n17 = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n17) = n14))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n18 = n15)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ (Nat.succ 0)))) → ((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n19 : Nat, ((((Nat.succ (Nat.succ 0)) * n19) + n18) = n15))))) → (((n13 = 0) → (n18 = (n1 * n17))) ∧ (((n14 = 0) → (n18 = (n2 * n16))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = 0) → (n18 = n0))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = 0) → ((n17 = (Nat.succ 0)) → (n18 = n1))))) ∧ ((((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = 0) → (n18 = n2))))) ∧ (((n13 = 0) → False) → (((n14 = 0) → False) → ((n16 = (Nat.succ 0)) → ((n17 = (Nat.succ 0)) → (n18 = n3))))))))))))))))))))))))) → ((((((Nat.succ (Nat.succ 0)) * n4) + n8) = 0) → False) → ((((((Nat.succ (Nat.succ 0)) * n5) + n9) = 0) → False) → ((((n8 = 0) → ((n9 = 0) → (n10 = n0))) ∧ (((n8 = 0) → ((n9 = (Nat.succ 0)) → (n10 = n1))) ∧ (((n8 = (Nat.succ 0)) → ((n9 = 0) → (n10 = n2))) ∧ ((n8 = (Nat.succ 0)) → ((n9 = (Nat.succ 0)) → (n10 = n3)))))) → (n7 = (((Nat.succ (Nat.succ 0)) * n6) + n10))))))))))))))))))))) :=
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
