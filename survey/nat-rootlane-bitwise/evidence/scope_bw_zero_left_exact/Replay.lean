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
= 121 0
imp 122 9
imp 119 123
imp 124 9
imp 125 9
all 126
imp 127 9
imp 114 128
imp 129 9
imp 108 130
imp 131 9
= 39 0
imp 105 133
* 110 106
+ 135 3
= 136 75
imp 137 9
imp 119 138
imp 139 9
imp 140 9
all 141
imp 142 9
imp 114 143
imp 144 9
imp 134 145
imp 146 9
= 32 0
imp 105 148
* 110 39
+ 150 3
= 151 72
imp 152 9
imp 119 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 114 158
imp 159 9
imp 149 160
imp 161 9
= 2 0
= 13 106
imp 163 164
= 109 2
imp 166 9
all 167
imp 168 9
s 32
+ 170 3
= 171 2
imp 172 9
all 173
imp 174 9
* 2 3
+ 176 32
= 177 104
imp 178 9
all 179
imp 180 9
imp 181 9
imp 175 182
imp 183 9
imp 169 184
imp 185 9
imp 165 186
imp 187 9
= 5 39
imp 163 189
= 24 2
imp 191 9
all 192
imp 193 9
+ 176 13
= 195 106
imp 196 9
all 197
imp 198 9
imp 199 9
imp 194 200
imp 201 9
imp 169 202
imp 203 9
imp 190 204
imp 205 9
= 3 32
imp 163 207
= 31 2
imp 209 9
all 210
imp 211 9
+ 176 5
= 213 39
imp 214 9
all 215
imp 216 9
imp 217 9
imp 212 218
imp 219 9
imp 169 220
imp 221 9
imp 208 222
imp 223 9
* 25 5
= 3 225
imp 107 226
v n11
* 228 13
= 3 229
imp 133 230
imp 107 9
imp 133 9
= 13 0
= 5 0
v n13
= 3 236
imp 235 237
imp 234 238
imp 233 239
imp 232 240
= 5 1
= 3 25
imp 242 243
imp 234 244
imp 233 245
imp 232 246
= 13 1
= 3 228
imp 235 249
imp 248 250
imp 233 251
imp 232 252
= 3 75
imp 242 254
imp 248 255
imp 233 256
imp 232 257
imp 258 9
imp 253 259
imp 260 9
imp 261 9
imp 247 262
imp 263 9
imp 264 9
imp 241 265
imp 266 9
imp 267 9
imp 231 268
imp 269 9
imp 270 9
imp 227 271
imp 272 9
imp 224 273
imp 206 274
imp 188 275
imp 162 276
imp 147 277
imp 132 278
imp 103 279
all 280
all 281
all 282
all 283
all 284
all 285
all 286
all 287
= 3 0
imp 133 289
= 39 1
= 3 5
imp 291 292
imp 293 9
imp 290 294
imp 295 9
imp 288 296
all 297
all 298
all 299
all 300
all 301
all 302"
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
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
imp 831 89
all 1338
imp 1339 89
all 1340
all 1341
+ 69 1
= 1343 112
imp 1344 89
imp 1000 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 308 1353
all 1354
all 1355
= 7 127
imp 1357 89
all 1358
imp 1359 89
+ 934 1
= 1361 127
imp 1362 89
imp 1360 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 499 1368
imp 1369 89
imp 506 1370
imp 1371 89
imp 1347 1372
all 1373
all 1374
all 1375
all 1376
imp 387 1350
imp 1378 89
imp 394 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
all 1384
all 1385
= 1 112
imp 505 1387
+ 882 5
= 1389 127
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1000 1394
imp 1395 89
imp 499 1396
imp 1397 89
imp 1388 1398
imp 1399 89
imp 1347 1400
all 1401
all 1402
all 1403
all 1404
= 1 17
imp 393 1406
+ 70 5
= 1408 112
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 292 1413
imp 1414 89
imp 387 1415
imp 1416 89
imp 1407 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
all 1422
all 1423
= 330 252
imp 1425 89
all 1426
imp 1427 89
* 127 112
+ 1429 17
= 1430 252
imp 1431 89
imp 1428 1432
imp 1433 89
= 7 252
imp 1435 89
all 1436
imp 1437 89
* 127 5
+ 1439 1
= 1440 252
imp 1441 89
imp 1438 1442
imp 1443 89
= 112 5
= 17 1
imp 1446 89
imp 1445 1447
imp 1448 89
imp 1444 1449
imp 1434 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
= 5 112
imp 505 1458
+ 882 17
= 1460 127
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1201 1465
imp 1466 89
imp 499 1467
imp 1468 89
imp 1459 1469
imp 1470 89
imp 1400 104
imp 1471 1472
all 1473
all 1474
all 1475
all 1476
= 216 0
imp 1478 721
= 304 216
imp 1480 89
all 1481
imp 1482 89
= 7 216
imp 1484 89
all 1485
imp 1486 89
* 216 1
+ 1488 5
= 1489 51
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1483 1496
imp 1497 89
imp 1479 1498
imp 1499 89
imp 1500 721
all 1501
= 70 5
imp 1503 89
all 1504
imp 1505 89
imp 192 108
imp 1506 1507
all 1508
all 1509
= 563 533
imp 1511 89
all 1512
imp 1513 89
+ 538 127
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 1522 89
imp 786 1523
imp 1524 89
imp 1525 89
imp 232 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 797 104
imp 1534 1535
all 1536
all 1537
all 1538
all 1539
imp 399 527
all 1541
all 1542
imp 1543 436
imp 1544 89
imp 1545 89
imp 232 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
+ 400 395
= 169 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 527
all 1560
all 1561
* 252 112
s 1563
+ 1564 1
+ 395 127
s 1566
* 1567 5
s 1568
= 1565 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 1563
= 17 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 89
imp 1562 1583
imp 1584 89
imp 1585 89
imp 232 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1554 1594
all 1595
all 1596
imp 831 1597
all 1598
all 1599
all 1600
= 169 400
imp 1602 89
all 1603
imp 1604 89
imp 1605 527
all 1606
all 1607
* 748 5
s 1609
= 563 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 127
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1608 1624
imp 1625 89
imp 1626 89
imp 232 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 558 1506
imp 1635 1636
imp 132 1637
all 1638
all 1639
all 1640
all 1641
all 1642
= 304 252
imp 1644 89
all 1645
imp 1646 89
imp 558 108
imp 1635 1648
imp 132 1649
imp 1647 1650
all 1651
all 1652
all 1653
all 1654
all 1655
= 217 252
imp 1657 89
all 1658
imp 1659 89
+ 252 1
= 1661 51
imp 1662 89
all 1663
imp 1664 89
imp 1665 505
= 112 0
imp 1667 505
v n10
* 5 1669
s 1670
+ 1671 1
= 1672 258
imp 1673 89
all 1674
imp 1675 89
+ 263 1670
= 127 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 251 1684
imp 1605 1685
all 1686
all 1687
= 330 1610
imp 1689 89
all 1690
imp 1691 89
+ 1615 112
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1688 1701
imp 1702 89
imp 1703 89
imp 232 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
= 8 252
imp 1713 89
all 1714
imp 1715 89
+ 531 1
= 1717 691
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 945 1730
imp 1660 1731
imp 1732 89
imp 1668 1733
imp 1734 89
imp 1735 89
imp 1666 1736
imp 1737 89
= 330 17
imp 1739 89
all 1740
imp 1741 89
= 563 5
imp 1743 89
all 1744
imp 1745 89
imp 1554 1746
imp 1742 1747
imp 1738 1748
imp 945 1749
imp 1660 1750
all 1751
all 1752
all 1753
all 1754
all 1755
imp 562 956
imp 1554 1757
imp 1738 1758
imp 1660 1759
all 1760
all 1761
all 1762
all 1763
all 1764
imp 1660 1749
all 1766
all 1767
all 1768
all 1769
all 1770
imp 1400 1347
imp 1372 1772
imp 499 1773
all 1774
all 1775
all 1776
all 1777
imp 1400 1344
imp 1372 1779
all 1780
all 1781
all 1782
all 1783
all 1345
imp 1785 89
imp 1381 1786
all 1787
all 1788
all 1789
s 133
+ 1791 1
= 1792 135
imp 1793 89
all 1794
imp 1795 89
imp 108 1796
imp 840 1797
all 1798
all 1799
all 1800
all 1801
* 17 6
= 330 1803
imp 1804 89
all 1805
imp 1806 89
imp 1381 1807
imp 387 1808
all 1809
all 1810
all 1811
+ 148 1
= 1813 127
imp 1814 89
all 1815
imp 1816 89
imp 204 1817
imp 1817 204
imp 1819 89
imp 1818 1820
imp 1821 89
imp 1372 1822
imp 499 1823
all 1824
all 1825
all 1826
all 1827
imp 1554 562
imp 956 1829
imp 1738 1830
imp 945 1831
imp 1660 1832
all 1833
all 1834
all 1835
all 1836
all 1837
imp 1306 191
all 1839
imp 473 191
imp 391 1841
all 1842
all 1843
all 1844
all 1832
all 1846
all 1847
all 1848
all 1849
imp 393 89
= 217 51
imp 1852 89
all 1853
imp 1854 89
imp 1855 191
= 217 216
imp 1857 89
all 1858
imp 1859 89
* 5 216
s 1861
+ 1862 1
= 1863 258
imp 1864 89
all 1865
imp 1866 89
+ 263 1861
= 127 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 251 1875
imp 399 1876
all 1877
all 1878
imp 1879 436
imp 1880 89
imp 1881 89
imp 232 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 330 1861
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 451 1895
imp 1896 89
imp 1897 89
imp 1890 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 387 1903
imp 1860 1904
imp 1905 89
imp 394 1906
imp 1907 89
imp 1908 89
imp 1856 1909
imp 1910 89
imp 1605 1876
all 1912
all 1913
= 1717 1610
imp 1915 89
all 1916
imp 1917 89
+ 1615 252
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1914 1927
imp 1928 89
imp 1929 89
imp 232 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 1361 252
imp 1939 89
imp 1360 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 499 1945
imp 1946 89
imp 506 1947
imp 1948 89
= 1 5
imp 1478 1950
= 1489 17
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1487 1956
imp 1957 89
imp 1483 1958
imp 1959 89
imp 1951 1960
imp 1961 89
imp 1962 721
imp 1949 1963
imp 1938 1964
all 1965
all 1966
all 1967
imp 1911 1968
imp 1851 1969
all 1970
all 1971
imp 1962 191
imp 1949 1973
imp 1938 1974
all 1975
all 1976
all 1977
all 1978
imp 1979 191
all 1980
imp 505 191
imp 1360 1815
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 499 1987
imp 1988 89
imp 1982 1989
imp 1990 89
imp 1991 104
imp 1372 1992
all 1993
all 1994
all 1995
all 1996
= 1343 0
imp 1998 89
imp 1000 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 387 2004
imp 2005 89
imp 394 2006
imp 2007 89
imp 2008 191
all 2009
all 2010
v n12
= 169 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1876
all 2017
all 2018
s 511
+ 2020 1
s 1669
* 2022 5
s 2023
= 2021 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 511
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 232 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 395 0
= 252 0
imp 2050 2051
= 304 309
imp 2053 89
all 2054
imp 2055 89
= 7 400
imp 2057 89
all 2058
imp 2059 89
* 309 395
+ 2061 1
= 2062 0
imp 2063 89
imp 2060 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2056 2069
imp 2070 89
imp 2052 2071
imp 2072 89
= 127 0
imp 2050 2074
* 309 252
+ 2076 1
= 2077 1669
imp 2078 89
imp 2060 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2056 2084
imp 2085 89
imp 2075 2086
imp 2087 89
imp 2050 1667
* 309 127
+ 2090 1
= 2091 511
imp 2092 89
imp 2060 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2056 2098
imp 2099 89
imp 2089 2100
imp 2101 89
= 17 252
imp 1478 2103
= 330 216
imp 2105 89
all 2106
imp 2107 89
+ 1488 112
= 2109 395
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
imp 1483 2116
imp 2117 89
imp 2104 2118
imp 2119 89
= 5 127
imp 1478 2121
= 169 216
imp 2123 89
all 2124
imp 2125 89
+ 1488 17
= 2127 252
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 1483 2134
imp 2135 89
imp 2122 2136
imp 2137 89
imp 1478 1387
= 1489 127
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 1487 2144
imp 2145 89
imp 1483 2146
imp 2147 89
imp 2139 2148
imp 2149 89
* 2012 5
= 1 2151
imp 2051 2152
v n11
* 2154 17
= 1 2155
imp 2074 2156
imp 2051 89
imp 2074 89
v n13
= 1 2160
imp 393 2161
imp 505 2162
imp 2159 2163
imp 2158 2164
= 5 51
= 1 2012
imp 2166 2167
imp 505 2168
imp 2159 2169
imp 2158 2170
= 17 51
= 1 2154
imp 393 2173
imp 2172 2174
imp 2159 2175
imp 2158 2176
= 1 1669
imp 2166 2178
imp 2172 2179
imp 2159 2180
imp 2158 2181
imp 2182 89
imp 2177 2183
imp 2184 89
imp 2185 89
imp 2171 2186
imp 2187 89
imp 2188 89
imp 2165 2189
imp 2190 89
imp 2191 89
imp 2157 2192
imp 2193 89
imp 2194 89
imp 2153 2195
imp 2196 89
imp 2150 2197
imp 2138 2198
imp 2120 2199
imp 2102 2200
imp 2088 2201
imp 2073 2202
imp 2049 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
all 2211
imp 2074 191
imp 2212 2213
all 2214
all 2215
all 2216
all 2217
all 2218
all 2219
imp 1667 393
= 147 252
imp 2222 89
imp 1438 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 945 2228
imp 2229 89
imp 2221 2230
imp 2231 89
= 1813 17
imp 2233 89
imp 1360 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 499 2239
imp 2240 89
imp 1982 2241
imp 2242 89
= 934 0
imp 2244 191
= 304 1429
imp 2246 89
all 2247
imp 2248 89
* 252 127
= 7 2250
imp 2251 89
all 2252
imp 2253 89
* 1429 5
+ 2255 1
= 2256 252
imp 2257 89
imp 2254 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2249 2263
imp 2264 89
imp 2245 2265
imp 2266 89
imp 2243 2267
imp 2232 2268
imp 499 2269
imp 945 2270
all 2271
all 2272
all 2273
all 2274
all 2275
s 400
+ 2277 1
= 2278 2024
imp 2279 89
all 2280
imp 2281 89
+ 2029 400
= 17 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
imp 2290 89
imp 2019 2291
imp 2292 89
imp 2293 89
imp 232 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2051 2074
= 304 395
imp 2304 89
all 2305
imp 2306 89
= 7 309
imp 2308 89
all 2309
imp 2310 89
* 395 252
+ 2312 1
= 2313 511
imp 2314 89
imp 2311 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2307 2320
imp 2321 89
imp 2303 2322
imp 2323 89
= 169 2154
imp 2325 89
all 2326
imp 2327 89
imp 2328 1876
all 2329
all 2330
+ 748 1
* 2020 5
s 2333
= 2332 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 395
= 17 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
imp 2347 89
imp 2331 2348
imp 2349 89
imp 2350 89
imp 232 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
+ 1429 1
= 2360 252
imp 2361 89
imp 1438 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 945 2367
imp 2368 89
imp 1668 2369
imp 2370 89
+ 2012 2154
= 169 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 1876
all 2377
all 2378
+ 1669 511
s 2380
* 2381 5
s 2382
= 563 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 127
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2379 2397
imp 2398 89
imp 2399 89
imp 232 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
= 1343 511
imp 2409 89
imp 1000 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 387 2415
imp 2416 89
imp 394 2417
imp 2418 89
imp 2419 1446
imp 2408 2420
imp 2371 2421
imp 2359 2422
imp 2324 2423
imp 2302 2424
all 2425
all 2426
all 2427
all 2428
all 2429
all 2430
all 2431
all 2432
all 2433
= 1361 395
imp 2435 89
imp 1360 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 499 2441
imp 2442 89
imp 506 2443
imp 2444 89
= 1813 252
imp 2446 89
imp 1360 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 499 2452
imp 2453 89
imp 1982 2454
imp 2455 89
v n15
+ 2457 2154
= 169 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 1876
all 2463
all 2464
+ 2160 511
s 2466
* 2467 5
s 2468
= 2278 2469
imp 2470 89
all 2471
imp 2472 89
* 1 2469
+ 2474 400
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2473 2480
imp 2481 89
imp 2482 89
imp 2465 2483
imp 2484 89
imp 2485 89
imp 232 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
= 2313 2160
imp 2495 89
imp 2311 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2307 2501
imp 2502 89
imp 2303 2503
imp 2504 89
= 112 127
imp 1478 2506
= 563 216
imp 2508 89
all 2509
imp 2510 89
+ 1488 127
= 2512 252
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 1483 2519
imp 2520 89
imp 2507 2521
imp 2522 89
= 1717 2469
imp 2524 89
all 2525
imp 2526 89
+ 2474 252
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 2465 2536
imp 2537 89
imp 2538 89
imp 232 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
= 1361 2012
imp 2548 89
imp 1360 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 499 2554
imp 2555 89
imp 506 2556
imp 2557 89
= 112 1
imp 1962 2559
imp 2558 2560
imp 2547 2561
imp 2523 2562
imp 2505 2563
imp 2494 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
= 2278 2334
imp 2573 89
all 2574
imp 2575 89
+ 2339 400
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 2331 2585
imp 2586 89
imp 2587 89
imp 232 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
= 1717 2334
imp 2597 89
all 2598
imp 2599 89
+ 2339 252
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 2331 2609
imp 2610 89
imp 2611 89
imp 232 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
= 1361 400
imp 2621 89
imp 1360 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 499 2627
imp 2628 89
imp 506 2629
imp 2630 89
imp 2631 2560
imp 2620 2632
imp 2523 2633
imp 2324 2634
imp 2596 2635
all 2636
all 2637
all 2638
all 2639
all 2640
all 2641
all 2642
imp 2572 2643
imp 2456 2644
imp 2445 2645
imp 1938 2646
all 2647
all 2648
all 2649
all 2650
all 2651
all 2652
= 169 51
imp 2654 89
all 2655
imp 2656 89
imp 2657 272
all 2658
all 2659
* 216 5
s 2661
= 330 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 112
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
imp 2675 89
imp 2660 2676
imp 2677 89
imp 2678 89
imp 232 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
all 2687
= 1408 0
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 292 2693
imp 2694 89
imp 387 2695
imp 2696 89
imp 394 2697
imp 2698 89
imp 2699 191
all 2700
all 2701
= 2313 0
imp 2703 89
imp 2311 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2307 2709
imp 2710 89
imp 2303 2711
imp 2712 89
imp 2713 2634
imp 2596 2714
all 2715
all 2716
all 2717
all 2718
all 2719
all 2720
all 2721
= 0 1
imp 2722 2723
all 2724
imp 2643 104
all 2726
all 2727
= 127 51
imp 2729 1950
imp 2212 2730
all 2731
all 2732
all 2733
all 2734
all 2735
all 2736
hyp
= 2077 2154
imp 2739 89
imp 2060 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2056 2745
imp 2746 89
imp 2075 2747
imp 2748 89
* 2160 5
= 1 2750
imp 2051 2751
* 2012 17
= 1 2753
imp 2074 2754
v n14
= 1 2756
imp 393 2757
imp 505 2758
imp 2159 2759
imp 2158 2760
imp 2166 2161
imp 505 2762
imp 2159 2763
imp 2158 2764
imp 393 2167
imp 2172 2766
imp 2159 2767
imp 2158 2768
imp 2166 2173
imp 2172 2770
imp 2159 2771
imp 2158 2772
imp 2773 89
imp 2769 2774
imp 2775 89
imp 2776 89
imp 2765 2777
imp 2778 89
imp 2779 89
imp 2761 2780
imp 2781 89
imp 2782 89
imp 2755 2783
imp 2784 89
imp 2785 89
imp 2752 2786
imp 2787 89
imp 2150 2788
imp 2138 2789
imp 2120 2790
imp 2102 2791
imp 2749 2792
imp 2073 2793
imp 2049 2794
all 2795
all 2796
all 2797
all 2798
all 2799
all 2800
all 2801
all 2802
imp 2051 191
imp 2803 2804
* 2756 5
= 1 2806
imp 2051 2807
* 2160 17
= 1 2809
imp 2074 2810
= 1 2457
imp 393 2812
imp 505 2813
imp 2159 2814
imp 2158 2815
imp 2166 2757
imp 505 2817
imp 2159 2818
imp 2158 2819
imp 2172 2162
imp 2159 2821
imp 2158 2822
imp 2172 2168
imp 2159 2824
imp 2158 2825
imp 2826 89
imp 2823 2827
imp 2828 89
imp 2829 89
imp 2820 2830
imp 2831 89
imp 2832 89
imp 2816 2833
imp 2834 89
imp 2835 89
imp 2811 2836
imp 2837 89
imp 2838 89
imp 2808 2839
imp 2840 89
imp 2150 2841
imp 2138 2842
imp 2120 2843
imp 2102 2844
imp 2088 2845
imp 2073 2846
imp 2049 2847
all 2848
all 2849
all 2850
all 2851
all 2852
all 2853
all 2854
all 2855
imp 2050 191
imp 2856 2857
all 2858
* 2457 5
= 1 2860
imp 2051 2861
* 2756 17
= 1 2863
imp 2074 2864
v n16
= 1 2866
imp 393 2867
imp 505 2868
imp 2159 2869
imp 2158 2870
imp 2166 2812
imp 505 2872
imp 2159 2873
imp 2158 2874
imp 2172 2758
imp 2159 2876
imp 2158 2877
imp 2878 2183
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2871 2884
imp 2885 89
imp 2886 89
imp 2865 2887
imp 2888 89
imp 2889 89
imp 2862 2890
imp 2891 89
imp 2150 2892
imp 2138 2893
imp 2120 2894
imp 2102 2895
imp 2088 2896
imp 2073 2897
imp 2049 2898
all 2899
all 2900
all 2901
all 2902
all 2903
all 2904
all 2905
all 2906
= 309 0
imp 2908 191
imp 2907 2909
all 2910
all 2911
* 2866 5
= 1 2913
imp 2051 2914
v n17
= 1 2916
imp 393 2917
imp 505 2918
imp 2159 2919
imp 2158 2920
imp 2166 2867
imp 505 2922
imp 2159 2923
imp 2158 2924
imp 2925 2186
imp 2926 89
imp 2927 89
imp 2921 2928
imp 2929 89
imp 2930 89
imp 2157 2931
imp 2932 89
imp 2933 89
imp 2915 2934
imp 2935 89
imp 2150 2936
imp 2138 2937
imp 2120 2938
imp 2102 2939
imp 2088 2940
imp 2073 2941
imp 2049 2942
all 2943
all 2944
all 2945
all 2946
all 2947
all 2948
all 2949
all 2950
= 400 0
imp 2952 191
imp 2951 2953
all 2954
all 2955
all 2956
v n18
= 1 2958
imp 393 2959
imp 505 2960
imp 2159 2961
imp 2158 2962
imp 2963 2189
imp 2964 89
imp 2965 89
imp 2157 2966
imp 2967 89
imp 2968 89
imp 2153 2969
imp 2970 89
imp 2150 2971
imp 2138 2972
imp 2120 2973
imp 2102 2974
imp 2088 2975
imp 2073 2976
imp 2049 2977
all 2978
all 2979
all 2980
all 2981
all 2982
all 2983
all 2984
all 2985
imp 2986 2213
all 2987
all 2988
all 2989
all 2990
spec 2219 252 2738
spec 2991 127 2992
spec 2957 112 2993
spec 2912 17 2994
spec 2859 5 2995
spec 2805 1 2996
mp 2212 2997 2738
mp 2074 2998 2738
intro 2999
mp 2213 2738 3000
= 252 51
imp 3002 1406
imp 2803 3003
= 395 51
imp 3005 1950
imp 2856 3006
all 3007
= 309 51
imp 3009 1950
imp 2907 3010
all 3011
all 3012
= 400 51
imp 3014 1950
imp 2951 3015
all 3016
all 3017
all 3018
imp 2986 2730
all 3020
all 3021
all 3022
all 3023
spec 2736 252 2738
spec 3024 127 3025
spec 3019 112 3026
spec 3013 17 3027
spec 3008 5 3028
spec 3004 1 3029
mp 2212 3030 2738
mp 2729 3031 2738
intro 3032
mp 2730 3001 3033
intro 3034
intro 3035
gen 3036
gen 3037
gen 3038
gen 3039
gen 3040
gen 3041
intro 3042
= 2313 400
imp 3044 89
imp 2311 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2307 3050
imp 3051 89
imp 2303 3052
imp 3053 89
= 1361 511
imp 3055 89
imp 1360 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 499 3061
imp 3062 89
imp 506 3063
imp 3064 89
imp 3065 2560
imp 2620 3066
imp 2523 3067
imp 3054 3068
imp 2596 3069
all 3070
all 3071
all 3072
all 3073
all 3074
all 3075
all 3076
spec 2727 1 2738
spec 2726 5 3078
* 309 5
+ 3080 1
= 3081 0
imp 3082 89
imp 2060 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 2056 3088
imp 3089 89
imp 2857 3090
imp 3091 89
imp 3092 89
all 3093
imp 2008 89
all 3095
imp 3096 89
spec 1385 0 2738
spec 3097 252 3098
= 127 5
imp 1962 89
all 3101
spec 1423 1 2738
spec 1422 216 3103
= 252 17
= 395 1
= 798 112
refl 2160
law 3108
subst 2757 2160 51 2738 3109
spec 56 17 2738
subst 3107 51 2160 3110 3111
= 252 2809
imp 393 3113
* 2012 1
= 252 3115
imp 1667 3116
imp 1667 89
= 252 2756
imp 505 3119
imp 191 3120
imp 3118 3121
imp 1851 3122
= 252 2160
imp 2172 3124
imp 191 3125
imp 3118 3126
imp 1851 3127
= 252 2012
imp 505 3129
imp 721 3130
imp 3118 3131
imp 1851 3132
= 252 2154
imp 2172 3134
imp 721 3135
imp 3118 3136
imp 1851 3137
imp 3138 89
imp 3133 3139
imp 3140 89
imp 3141 89
imp 3128 3142
imp 3143 89
imp 3144 89
imp 3123 3145
imp 3146 89
imp 3147 89
imp 3117 3148
imp 3149 89
imp 3150 89
imp 3114 3151
= 252 395
imp 1478 3153
= 2332 216
imp 3155 89
all 3156
imp 3157 89
+ 1488 395
= 3159 309
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 1483 3166
imp 3167 89
imp 3154 3168
imp 3169 89
= 17 112
imp 1478 3171
= 2109 127
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 2108 3177
imp 3178 89
imp 1483 3179
imp 3180 89
imp 3172 3181
imp 3182 89
imp 2908 2050
= 304 400
imp 3185 89
all 3186
imp 3187 89
= 7 511
imp 3189 89
all 3190
imp 3191 89
* 400 309
+ 3193 1
= 3194 1669
imp 3195 89
imp 3192 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3188 3201
imp 3202 89
imp 3184 3203
imp 3204 89
imp 2908 1667
* 400 127
+ 3207 1
= 3208 2154
imp 3209 89
imp 3192 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3188 3215
imp 3216 89
imp 3206 3217
imp 3218 89
imp 2908 393
* 400 17
+ 3221 1
= 3222 0
imp 3223 89
imp 3192 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3188 3229
imp 3230 89
imp 3220 3231
imp 3232 89
= 169 2160
imp 3234 89
all 3235
imp 3236 89
imp 3237 1876
all 3238
all 3239
+ 2022 1
s 2154
* 3242 5
s 3243
= 3241 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 1669
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
imp 3257 89
imp 3240 3258
imp 3259 89
imp 3260 89
imp 232 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
= 169 2756
imp 3270 89
all 3271
imp 3272 89
imp 3273 1876
all 3274
all 3275
+ 3242 1
s 2012
* 3278 5
s 3279
= 3277 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 2154
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3276 3294
imp 3295 89
imp 3296 89
imp 232 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 2952 505
= 304 511
imp 3307 89
all 3308
imp 3309 89
= 7 1669
imp 3311 89
all 3312
imp 3313 89
* 511 112
+ 3315 1
= 3316 0
imp 3317 89
imp 3314 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3310 3323
imp 3324 89
imp 3306 3325
imp 3326 89
imp 2952 2074
* 511 252
+ 3329 1
= 3330 2012
imp 3331 89
imp 3314 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3310 3337
imp 3338 89
imp 3328 3339
imp 3340 89
imp 2952 2908
* 511 400
+ 3343 1
= 3344 2154
imp 3345 89
imp 3314 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3310 3351
imp 3352 89
imp 3342 3353
imp 3354 89
= 5 17
imp 1478 3356
= 2127 112
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 2126 3362
imp 3363 89
imp 1483 3364
imp 3365 89
imp 3357 3366
imp 3367 89
= 1 309
imp 1478 3369
= 1489 400
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 1487 3375
imp 3376 89
imp 1483 3377
imp 3378 89
imp 3370 3379
imp 3380 89
* 2756 112
= 1 3382
imp 505 3383
imp 2074 2751
imp 505 89
imp 1667 2812
imp 393 3387
imp 2159 3388
imp 3386 3389
= 112 51
imp 3391 2757
imp 393 3392
imp 2159 3393
imp 3386 3394
imp 1667 2161
imp 2166 3396
imp 2159 3397
imp 3386 3398
imp 3391 2167
imp 2166 3400
imp 2159 3401
imp 3386 3402
imp 3403 89
imp 3399 3404
imp 3405 89
imp 3406 89
imp 3395 3407
imp 3408 89
imp 3409 89
imp 3390 3410
imp 3411 89
imp 3412 89
imp 3385 3413
imp 3414 89
imp 3415 89
imp 3384 3416
imp 3417 89
imp 3381 3418
imp 2523 3419
imp 3368 3420
imp 3355 3421
imp 3341 3422
imp 3327 3423
imp 3305 3424
= 169 2457
imp 3426 89
all 3427
imp 3428 89
imp 3429 1876
all 3430
all 3431
+ 3278 1
s 2160
* 3434 5
s 3435
= 3433 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 2012
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
imp 3449 89
imp 3432 3450
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
= 511 0
imp 3462 1667
= 304 1669
imp 3464 89
all 3465
imp 3466 89
= 7 2154
imp 3468 89
all 3469
imp 3470 89
* 1669 127
+ 3472 1
= 3473 0
imp 3474 89
imp 3471 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3467 3480
imp 3481 89
imp 3463 3482
imp 3483 89
imp 3462 2051
* 1669 395
+ 3486 1
= 3487 2160
imp 3488 89
imp 3471 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3467 3494
imp 3495 89
imp 3485 3496
imp 3497 89
imp 3462 2952
* 1669 511
+ 3500 1
= 3501 2012
imp 3502 89
imp 3471 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3467 3508
imp 3509 89
imp 3499 3510
imp 3511 89
= 5 252
imp 1478 3513
= 2127 395
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 2126 3519
imp 3520 89
imp 1483 3521
imp 3522 89
imp 3514 3523
imp 3524 89
= 1 400
imp 1478 3526
= 1489 511
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 1487 3532
imp 3533 89
imp 1483 3534
imp 3535 89
imp 3527 3536
imp 3537 89
imp 1667 2861
imp 2051 2864
imp 2158 2869
imp 3118 3541
imp 2158 2873
imp 3118 3543
imp 2158 2876
imp 3118 3545
imp 2172 2762
imp 2158 3547
imp 3118 3548
imp 3549 89
imp 3546 3550
imp 3551 89
imp 3552 89
imp 3544 3553
imp 3554 89
imp 3555 89
imp 3542 3556
imp 3557 89
imp 3558 89
imp 3540 3559
imp 3560 89
imp 3561 89
imp 3539 3562
imp 3563 89
imp 3538 3564
imp 3525 3565
imp 3183 3566
imp 3512 3567
imp 3498 3568
imp 3484 3569
imp 3461 3570
all 3571
= 169 2866
imp 3573 89
all 3574
imp 3575 89
imp 3576 1876
all 3577
all 3578
+ 3434 1
s 2756
* 3581 5
s 3582
= 3580 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 2160
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
imp 3596 89
imp 3579 3597
imp 3598 89
imp 3599 89
imp 232 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
= 1669 0
imp 3609 2074
= 304 2154
imp 3611 89
all 3612
imp 3613 89
= 7 2012
imp 3615 89
all 3616
imp 3617 89
* 2154 252
+ 3619 1
= 3620 0
imp 3621 89
imp 3618 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3614 3627
imp 3628 89
imp 3610 3629
imp 3630 89
imp 3609 2050
* 2154 309
+ 3633 1
= 3634 2756
imp 3635 89
imp 3618 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3614 3641
imp 3642 89
imp 3632 3643
imp 3644 89
imp 3609 3462
* 2154 1669
+ 3647 1
= 3648 2160
imp 3649 89
imp 3618 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3614 3655
imp 3656 89
imp 3646 3657
imp 3658 89
= 17 127
imp 1478 3660
= 2109 252
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 2108 3666
imp 3667 89
imp 1483 3668
imp 3669 89
imp 3661 3670
imp 3671 89
= 5 395
imp 1478 3673
= 2127 309
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 2126 3679
imp 3680 89
imp 1483 3681
imp 3682 89
imp 3674 3683
imp 3684 89
= 1 511
imp 1478 3686
= 1489 1669
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 1487 3692
imp 3693 89
imp 1483 3694
imp 3695 89
imp 3687 3696
imp 3697 89
imp 2074 2914
* 2457 17
= 1 3700
imp 2050 3701
imp 2050 89
imp 3703 2919
imp 2159 3704
imp 3703 2923
imp 2159 3706
imp 2172 2813
imp 3703 3708
imp 2159 3709
imp 2172 2817
imp 3703 3711
imp 2159 3712
imp 3713 89
imp 3710 3714
imp 3715 89
imp 3716 89
imp 3707 3717
imp 3718 89
imp 3719 89
imp 3705 3720
imp 3721 89
imp 3722 89
imp 3702 3723
imp 3724 89
imp 3725 89
imp 3699 3726
imp 3727 89
imp 3698 3728
imp 3685 3729
imp 3672 3730
imp 3659 3731
imp 3645 3732
imp 3631 3733
imp 3608 3734
all 3735
all 3736
= 169 2916
imp 3738 89
all 3739
imp 3740 89
imp 3741 1876
all 3742
all 3743
+ 3581 1
s 2457
* 3746 5
s 3747
= 3745 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 2756
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 89
imp 3744 3762
imp 3763 89
imp 3764 89
imp 232 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
= 2154 0
imp 3774 2051
= 304 2012
imp 3776 89
all 3777
imp 3778 89
= 7 2160
imp 3780 89
all 3781
imp 3782 89
* 2012 395
+ 3784 1
= 3785 0
imp 3786 89
imp 3783 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3779 3792
imp 3793 89
imp 3775 3794
imp 3795 89
imp 3774 2908
* 2012 400
+ 3798 1
= 3799 2457
imp 3800 89
imp 3783 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3779 3806
imp 3807 89
imp 3797 3808
imp 3809 89
imp 3774 1667
* 2012 127
+ 3812 1
= 3813 2756
imp 3814 89
imp 3783 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3779 3820
imp 3821 89
imp 3811 3822
imp 3823 89
= 5 309
imp 1478 3825
= 2127 400
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 2126 3831
imp 3832 89
imp 1483 3833
imp 3834 89
imp 3826 3835
imp 3836 89
* 2916 5
= 1 3838
imp 2051 3839
* 2866 17
= 1 3841
imp 2908 3842
imp 2908 89
imp 3844 2961
imp 2158 3845
imp 2166 2917
imp 505 3847
imp 3844 3848
imp 2158 3849
imp 2172 2868
imp 3844 3851
imp 2158 3852
imp 2172 2872
imp 3844 3854
imp 2158 3855
imp 3856 89
imp 3853 3857
imp 3858 89
imp 3859 89
imp 3850 3860
imp 3861 89
imp 3862 89
imp 3846 3863
imp 3864 89
imp 3865 89
imp 3843 3866
imp 3867 89
imp 3868 89
imp 3840 3869
imp 3870 89
imp 2150 3871
imp 3837 3872
imp 2120 3873
imp 3824 3874
imp 3810 3875
imp 3796 3876
imp 3773 3877
all 3878
all 3879
all 3880
= 169 2958
imp 3882 89
all 3883
imp 3884 89
imp 3885 1876
all 3886
all 3887
+ 3746 1
s 2866
* 3890 5
s 3891
= 3889 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 2457
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3888 3906
imp 3907 89
imp 3908 89
imp 232 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
= 2012 0
imp 3918 2050
= 304 2160
imp 3920 89
all 3921
imp 3922 89
= 7 2756
imp 3924 89
all 3925
imp 3926 89
* 2160 309
+ 3928 1
= 3929 0
imp 3930 89
imp 3927 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3923 3936
imp 3937 89
imp 3919 3938
imp 3939 89
imp 3918 2074
* 2160 252
+ 3942 1
= 3943 2866
imp 3944 89
imp 3927 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3923 3950
imp 3951 89
imp 3941 3952
imp 3953 89
imp 3918 1667
* 2160 127
+ 3956 1
= 3957 2457
imp 3958 89
imp 3927 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3923 3964
imp 3965 89
imp 3955 3966
imp 3967 89
= 17 395
imp 1478 3969
= 2109 309
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 2108 3975
imp 3976 89
imp 1483 3977
imp 3978 89
imp 3970 3979
imp 3980 89
* 2958 5
= 1 3982
imp 2050 3983
* 2916 17
= 1 3985
imp 2074 3986
v n19
= 1 3988
imp 393 3989
imp 505 3990
imp 2159 3991
imp 3703 3992
imp 2166 2959
imp 505 3994
imp 2159 3995
imp 3703 3996
imp 2172 2918
imp 2159 3998
imp 3703 3999
imp 2172 2922
imp 2159 4001
imp 3703 4002
imp 4003 89
imp 4000 4004
imp 4005 89
imp 4006 89
imp 3997 4007
imp 4008 89
imp 4009 89
imp 3993 4010
imp 4011 89
imp 4012 89
imp 3987 4013
imp 4014 89
imp 4015 89
imp 3984 4016
imp 4017 89
imp 2150 4018
imp 2138 4019
imp 3981 4020
imp 3968 4021
imp 3954 4022
imp 3940 4023
imp 3917 4024
all 4025
all 4026
all 4027
all 4028
= 169 3988
imp 4030 89
all 4031
imp 4032 89
imp 4033 1876
all 4034
all 4035
+ 3890 1
s 2916
* 4038 5
s 4039
= 4037 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 2866
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4036 4054
imp 4055 89
imp 4056 89
imp 232 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
= 2160 0
imp 4066 2051
= 304 2756
imp 4068 89
all 4069
imp 4070 89
= 7 2457
imp 4072 89
all 4073
imp 4074 89
* 2756 395
+ 4076 1
= 4077 0
imp 4078 89
imp 4075 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4071 4084
imp 4085 89
imp 4067 4086
imp 4087 89
imp 4066 2074
* 2756 252
+ 4090 1
= 4091 2916
imp 4092 89
imp 4075 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4071 4098
imp 4099 89
imp 4089 4100
imp 4101 89
imp 4066 1667
* 2756 127
+ 4104 1
= 4105 2866
imp 4106 89
imp 4075 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4071 4112
imp 4113 89
imp 4103 4114
imp 4115 89
* 3988 5
= 1 4117
imp 2051 4118
* 2958 17
= 1 4120
imp 2074 4121
v n20
= 1 4123
imp 393 4124
imp 505 4125
imp 2159 4126
imp 2158 4127
imp 2166 3989
imp 505 4129
imp 2159 4130
imp 2158 4131
imp 2172 2960
imp 2159 4133
imp 2158 4134
imp 2172 3847
imp 2159 4136
imp 2158 4137
imp 4138 89
imp 4135 4139
imp 4140 89
imp 4141 89
imp 4132 4142
imp 4143 89
imp 4144 89
imp 4128 4145
imp 4146 89
imp 4147 89
imp 4122 4148
imp 4149 89
imp 4150 89
imp 4119 4151
imp 4152 89
imp 2150 4153
imp 2138 4154
imp 2120 4155
imp 4116 4156
imp 4102 4157
imp 4088 4158
imp 4065 4159
all 4160
all 4161
all 4162
all 4163
all 4164
= 169 4123
imp 4166 89
all 4167
imp 4168 89
imp 4169 1876
all 4170
all 4171
s 2958
* 4173 5
s 4174
= 2021 4175
imp 4176 89
all 4177
imp 4178 89
* 1 4175
+ 4180 511
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
imp 4188 89
imp 4172 4189
imp 4190 89
imp 4191 89
imp 232 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
= 2077 2958
imp 4201 89
imp 2060 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 2056 4207
imp 4208 89
imp 2075 4209
imp 4210 89
= 2091 2916
imp 4212 89
imp 2060 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 2056 4218
imp 4219 89
imp 2089 4220
imp 4221 89
* 4123 5
= 1 4223
imp 2051 4224
* 3988 17
= 1 4226
imp 2074 4227
v n21
= 1 4229
imp 393 4230
imp 505 4231
imp 2159 4232
imp 2158 4233
imp 2166 4124
imp 505 4235
imp 2159 4236
imp 2158 4237
imp 2172 3990
imp 2159 4239
imp 2158 4240
imp 2172 3994
imp 2159 4242
imp 2158 4243
imp 4244 89
imp 4241 4245
imp 4246 89
imp 4247 89
imp 4238 4248
imp 4249 89
imp 4250 89
imp 4234 4251
imp 4252 89
imp 4253 89
imp 4228 4254
imp 4255 89
imp 4256 89
imp 4225 4257
imp 4258 89
imp 2150 4259
imp 2138 4260
imp 2120 4261
imp 4222 4262
imp 4211 4263
imp 2073 4264
imp 4200 4265
all 4266
all 4267
all 4268
all 4269
all 4270
all 4271
= 2077 3988
imp 4273 89
imp 2060 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 2056 4279
imp 4280 89
imp 2075 4281
imp 4282 89
= 2091 2958
imp 4284 89
imp 2060 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 2056 4290
imp 4291 89
imp 2089 4292
imp 4293 89
* 4229 5
= 1 4295
imp 2051 4296
* 4123 17
= 1 4298
imp 2074 4299
v n22
= 1 4301
imp 393 4302
imp 505 4303
imp 2159 4304
imp 2158 4305
imp 2166 4230
imp 505 4307
imp 2159 4308
imp 2158 4309
imp 2172 4125
imp 2159 4311
imp 2158 4312
imp 2172 4129
imp 2159 4314
imp 2158 4315
imp 4316 89
imp 4313 4317
imp 4318 89
imp 4319 89
imp 4310 4320
imp 4321 89
imp 4322 89
imp 4306 4323
imp 4324 89
imp 4325 89
imp 4300 4326
imp 4327 89
imp 4328 89
imp 4297 4329
imp 4330 89
imp 2150 4331
imp 2138 4332
imp 2120 4333
imp 4294 4334
imp 4283 4335
imp 2073 4336
imp 2049 4337
all 4338
all 4339
all 4340
all 4341
all 4342
all 4343
all 4344
spec 4345 400 2738
spec 4272 309 4346
spec 4165 5 4347
spec 4029 112 4348
spec 3881 395 4349
spec 3737 1 4350
spec 3572 17 4351
spec 3425 252 4352
mp 3269 4353 2738
mp 3233 4354 2738
imp 191 2074
+ 253 1
= 4357 2012
imp 4358 89
imp 292 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 308 4364
imp 4365 89
imp 4356 4366
imp 4367 89
s 309
+ 4369 1
= 4370 3244
imp 4371 89
all 4372
imp 4373 89
+ 3249 309
= 17 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4374 4380
imp 4381 89
imp 4382 89
imp 3240 4383
imp 4384 89
imp 4385 89
imp 232 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
= 2278 3280
imp 4395 89
all 4396
imp 4397 89
+ 3285 400
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 3276 4407
imp 4408 89
imp 4409 89
imp 232 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
= 330 3280
imp 4419 89
all 4420
imp 4421 89
+ 3285 112
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 4430 89
imp 3276 4431
imp 4432 89
imp 4433 89
imp 232 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
= 252 1
imp 4442 4443
imp 4418 4444
= 563 3436
imp 4446 89
all 4447
imp 4448 89
+ 3441 127
= 17 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
imp 4457 89
imp 3432 4458
imp 4459 89
imp 4460 89
imp 232 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 330 3436
imp 4470 89
all 4471
imp 4472 89
+ 3441 112
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 89
imp 3432 4482
imp 4483 89
imp 4484 89
imp 232 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 104
imp 4469 4494
all 4495
imp 510 1876
all 4497
all 4498
imp 4499 1523
imp 4500 89
imp 4501 89
imp 232 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4499 547
imp 4511 89
imp 4512 89
imp 232 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 104
imp 4510 4522
all 4523
all 4524
spec 1539 216 2738
spec 4525 400 4526
spec 4496 127 4527
spec 4445 309 4528
mp 4394 4529 2738
mp 3269 4530 2738
subst 4368 127 309 4531 2738
mp 3219 4355 4532
mp 3205 4533 2738
mp 1962 4534 2738
mp 3183 4535 2738
mp 3170 4536 2738
mp 3114 2738 2738
intro 4538
intro 4539
mp 3152 4537 4540
intro 4541
dne 4542
* 511 5
+ 4544 1
= 4545 0
imp 4546 89
imp 3314 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 3310 4552
imp 4553 89
imp 2953 4554
imp 4555 89
imp 4556 191
spec 2010 309 2738
spec 4557 5 4558
mp 3233 4559 2738
mp 393 4543 4560
subst 3106 2809 17 3112 4561
mp 3105 2738 4562
intro 4563
gen 4564
mp 3102 3104 4565
intro 4566
dne 4567
mp 3100 2738 4568
intro 4569
gen 4570
mp 3094 3099 4571
intro 4572
dne 4573
intro 4574
intro 4575
intro 4576
intro 4577
intro 4578
intro 4579
gen 4580
gen 4581
gen 4582
gen 4583
gen 4584
gen 4585
gen 4586
mp 3077 3079 4587
intro 4588
intro 4589
gen 4590
gen 4591
gen 4592
gen 4593
gen 4594
gen 4595
mp 2737 3043 4596
intro 4597
imp 292 2727
all 4599
all 4600
= 7 6
imp 4602 89
all 4603
imp 4604 89
= 7 168
imp 4606 89
all 4607
imp 4608 89
imp 4609 2727
spec 4600 193 2738
spec 4610 1 4611
spec 92 193 2738
mp 4605 4612 4613
gen 4614
intro 4615
all 4610
imp 4600 4617
all 4618
= 7 0
imp 4620 89
all 4621
imp 4622 89
imp 4623 2727
all 4624
ind 4600
spec 181 1 2738
imp 97 186
imp 236 4628
= 330 5
imp 4630 89
all 4631
imp 4632 89
imp 108 4633
imp 1742 4634
all 4635
spec 125 193 2738
spec 4636 0 4637
spec 4629 1 4638
mp 4623 4639 2738
spec 97 1 2738
mp 97 4640 4641
mp 180 4627 4642
intro 4643
dne 4644
intro 4645
gen 4646
mp 4625 4626 4647
imp 1478 191
+ 2661 1
= 4650 112
imp 4651 89
imp 1487 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 1483 4657
imp 4658 89
imp 4649 4659
imp 4660 89
imp 4661 89
all 4662
= 1343 127
imp 4664 89
imp 1000 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 387 4670
imp 4671 89
imp 394 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
spec 1385 5 2738
spec 4677 216 4678
= 112 17
= 1 127
imp 1478 4681
= 1489 252
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 1487 4687
imp 4688 89
imp 1483 4689
imp 4690 89
imp 4682 4691
imp 4692 89
imp 4693 89
all 4694
= 1 252
imp 393 4696
= 1408 395
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 292 4702
imp 4703 89
imp 387 4704
imp 4705 89
imp 4697 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
spec 1423 112 2738
spec 4711 216 4712
= 127 112
= 252 127
* 216 112
+ 4716 5
* 216 127
+ 4718 17
= 4719 1
* 216 17
+ 4721 1
imp 1478 505
+ 4716 1
= 4724 252
imp 4725 89
imp 1487 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 1483 4731
imp 4732 89
imp 4723 4733
imp 4734 89
imp 1478 1667
+ 4718 1
= 4737 395
imp 4738 89
imp 1487 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 1483 4744
imp 4745 89
imp 4736 4746
imp 4747 89
imp 1478 4696
= 1489 395
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 1487 4754
imp 4755 89
imp 1483 4756
imp 4757 89
imp 4749 4758
imp 4759 89
imp 4760 4725
imp 4748 4761
imp 1478 393
= 4722 309
imp 4764 89
imp 1487 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 1483 4770
imp 4771 89
imp 4763 4772
imp 4773 89
= 1 395
imp 1478 4775
= 1489 309
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 1487 4781
imp 4782 89
imp 1483 4783
imp 4784 89
imp 4776 4785
imp 4786 89
= 4650 395
imp 4787 4788
imp 4774 4789
all 4790
imp 505 3369
= 1389 400
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 1000 4797
imp 4798 89
imp 499 4799
imp 4800 89
imp 4792 4801
imp 4802 89
= 1343 309
imp 4803 4804
imp 2631 4805
all 4806
all 4807
spec 1783 127 2738
spec 4808 216 4809
spec 4791 17 4810
spec 4762 1 4811
mp 4735 4812 2738
mp 4693 4813 2738
= 2127 4717
= 2313 2154
imp 4816 89
imp 2311 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 2307 4822
imp 4823 89
imp 2303 4824
imp 4825 89
= 1361 1669
imp 4827 89
imp 1360 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 499 4833
imp 4834 89
imp 506 4835
imp 4836 89
imp 4837 2560
imp 2620 4838
imp 2523 4839
imp 4826 4840
imp 2596 4841
all 4842
all 4843
all 4844
all 4845
all 4846
all 4847
all 4848
= 2313 2012
imp 4850 89
imp 2311 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 2307 4856
imp 4857 89
imp 2303 4858
imp 4859 89
imp 4860 2634
imp 2596 4861
all 4862
all 4863
all 4864
all 4865
all 4866
all 4867
all 4868
= 127 1
imp 4869 4870
= 563 395
imp 4872 89
all 4873
imp 4874 89
imp 2311 2727
spec 4876 112 2738
all 4739
imp 4878 89
= 563 4718
imp 4880 89
all 4881
imp 4882 89
* 216 252
= 1717 4884
imp 4885 89
all 4886
imp 4887 89
+ 4884 1
= 4889 5
imp 4890 89
all 4891
imp 4892 89
= 1717 5
imp 4894 89
all 4895
imp 4896 89
imp 4893 4897
imp 4888 4898
= 2332 17
imp 4900 89
all 4901
imp 4902 89
= 2332 5
imp 4904 89
all 4905
imp 4906 89
imp 108 4907
imp 4903 4908
all 4909
spec 125 329 2738
spec 4910 4716 4911
spec 4899 252 4912
* 51 127
s 4914
+ 4915 1
= 4916 4718
imp 4917 89
all 4918
imp 4919 89
= 563 4915
imp 4921 89
all 4922
imp 4923 89
* 51 252
s 4925
= 1717 4926
imp 4927 89
all 4928
imp 4929 89
+ 4926 1
= 4931 5
imp 4932 89
all 4933
imp 4934 89
imp 4935 4897
imp 4930 4936
* 51 112
s 4938
spec 4910 4939 4911
spec 4937 4716 4940
= 329 4939
= 420 1
imp 4943 4897
spec 110 329 2738
spec 4944 4939 4945
+ 51 112
= 1 4915
= 4915 1
+ 112 51
+ 1 127
= 128 4951
spec 15 112 2738
spec 4952 51 4953
+ 127 51
= 1 4955
= 4955 1
+ 112 0
s 4958
+ 127 0
s 4960
= 4961 193
add0 112
law 4963
refl 4959
law 4965
subst 4962 4958 112 4964 4966
addS 112 0
law 4968
subst 4957 4959 329 4967 4969
refl 4950
law 4971
subst 4956 4950 329 4970 4972
= 4915 193
spec 56 112 2738
refl 4939
law 4976
subst 4974 4938 112 4975 4977
subst 4949 329 4950 4973 4978
subst 4949 4950 4947 4954 4979
subst 4948 4939 4947 4980 4977
subst 4943 4950 4947 4954 4973
subst 4943 4947 4939 4981 4982
mp 4942 4946 4983
mp 4924 4941 4984
= 4737 4718
imp 4986 89
all 4987
imp 4988 89
= 4931 4884
imp 4990 89
all 4991
imp 4992 89
imp 4893 4935
imp 4993 4994
* 51 395
s 4996
+ 4997 1
= 4998 17
imp 4999 89
all 5000
imp 5001 89
= 4998 5
imp 5003 89
all 5004
imp 5005 89
imp 108 5006
imp 5002 5007
all 5008
spec 125 4939 2738
spec 5009 4716 5010
spec 4995 4716 5011
= 128 127
imp 5013 89
all 5014
imp 5015 89
= 1661 5
imp 5017 89
all 5018
imp 5019 89
= 4931 2661
imp 5021 89
all 5022
imp 5023 89
imp 5020 5024
imp 1647 5025
imp 1860 5026
* 51 17
s 5028
+ 5029 1
= 5030 2661
imp 5031 89
all 5032
imp 5033 89
imp 108 5034
imp 387 5035
imp 1860 5036
all 5037
= 5030 148
imp 5039 89
all 5040
imp 5041 89
imp 108 5042
imp 387 5043
imp 383 5044
all 5045
all 5046
spec 852 51 2738
spec 5047 216 5048
spec 5038 112 5049
spec 5027 112 5050
spec 92 216 2738
mp 1860 5051 5052
= 0 112
imp 5054 89
= 2 127
imp 5056 89
all 5057
imp 5058 89
imp 2723 89
imp 5060 308
imp 97 5061
spec 210 0 2738
spec 5062 112 5063
spec 97 112 2738
mp 5059 5064 5065
refl 0
law 5067
subst 191 0 112 2738 5068
mp 1667 2738 5069
intro 5070
mp 5055 5066 5071
mp 945 5053 5072
spec 92 112 2738
mp 5016 5073 5074
mp 4920 5012 5075
= 4716 4716
= 4718 1
imp 5078 4893
spec 110 4716 2738
spec 5079 4716 5080
refl 4716
law 5082
mp 5077 5081 5083
mp 4989 5076 5084
mp 4920 4985 5085
mp 4883 4913 5086
= 4650 309
imp 5088 89
imp 1487 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 1483 5094
imp 5095 89
imp 4649 5096
imp 5097 89
all 5089
imp 5099 89
imp 5098 5100
= 1343 400
imp 5102 89
imp 1000 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 387 5108
imp 5109 89
imp 394 5110
imp 5111 89
all 5103
imp 5113 89
imp 5112 5114
all 5115
spec 1789 252 2738
spec 5116 216 5117
spec 5101 112 5118
mp 4748 5119 2738
mp 4879 5087 5120
mp 4875 2738 5121
intro 5122
refl 112
law 5124
subst 4681 112 0 2738 5125
= 0 252
imp 5127 89
= 2 395
imp 5129 89
all 5130
imp 5131 89
spec 5062 252 5063
spec 97 252 2738
mp 5132 5133 5134
subst 191 0 252 2738 5068
mp 2051 2738 5136
intro 5137
mp 5128 5135 5138
subst 2311 0 112 5126 5139
mp 4875 2738 5140
intro 5141
mp 3118 5123 5142
intro 5143
dne 5144
mp 4875 4877 5145
spec 4871 17 5146
+ 51 2154
= 169 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 1876
all 5153
all 5154
+ 51 511
s 5156
* 5157 5
s 5158
= 2278 5159
imp 5160 89
all 5161
imp 5162 89
* 1 5159
+ 5164 400
= 17 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5163 5170
imp 5171 89
imp 5172 89
imp 5155 5173
imp 5174 89
imp 5175 89
imp 232 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 1717 5159
imp 5185 89
all 5186
imp 5187 89
+ 5164 252
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 5155 5197
imp 5198 89
imp 5199 89
imp 232 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 2561
imp 2523 5209
imp 2505 5210
imp 5184 5211
all 5212
all 5213
all 5214
all 5215
all 5216
all 5217
all 5218
imp 2657 1876
all 5220
all 5221
s 216
+ 5223 1
= 5224 2662
imp 5225 89
all 5226
imp 5227 89
+ 2667 216
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 5222 5237
imp 5238 89
imp 5239 89
imp 232 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 1478 2074
= 4889 309
imp 5250 89
imp 1487 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 1483 5256
imp 5257 89
imp 5249 5258
imp 5259 89
imp 4788 89
imp 1487 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 1483 5266
imp 5267 89
imp 4649 5268
imp 5269 89
= 2313 2756
imp 5271 89
imp 2311 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 2307 5277
imp 5278 89
imp 2303 5279
imp 5280 89
= 1361 2160
imp 5282 89
imp 1360 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 499 5288
imp 5289 89
imp 506 5290
imp 5291 89
imp 5292 2560
imp 5208 5293
imp 2523 5294
imp 5281 5295
imp 5184 5296
all 5297
all 5298
all 5299
all 5300
all 5301
all 5302
all 5303
imp 5304 4869
imp 5270 5305
imp 5260 5306
imp 5248 5307
= 4722 400
imp 5309 89
imp 1487 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 1483 5315
imp 5316 89
imp 4763 5317
imp 5318 89
= 2313 2457
imp 5320 89
imp 2311 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 2307 5326
imp 5327 89
imp 2303 5328
imp 5329 89
= 1361 2756
imp 5331 89
imp 1360 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 499 5337
imp 5338 89
imp 506 5339
imp 5340 89
imp 5341 2560
imp 5208 5342
imp 2523 5343
imp 5330 5344
imp 5184 5345
all 5346
all 5347
all 5348
all 5349
all 5350
all 5351
all 5352
imp 5353 2643
imp 5098 5354
imp 5319 5355
imp 5248 5356
all 5357
= 1717 2662
imp 5359 89
all 5360
imp 5361 89
+ 2667 252
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 89
imp 5222 5371
imp 5372 89
imp 5373 89
imp 232 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
= 1813 400
imp 5383 89
imp 1360 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 499 5389
imp 5390 89
imp 1982 5391
imp 5392 89
= 2313 2866
imp 5394 89
imp 2311 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 2307 5400
imp 5401 89
imp 2303 5402
imp 5403 89
= 1361 2457
imp 5405 89
imp 1360 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 499 5411
imp 5412 89
imp 506 5413
imp 5414 89
imp 5415 2560
imp 5208 5416
imp 2523 5417
imp 5404 5418
imp 5184 5419
all 5420
all 5421
all 5422
all 5423
all 5424
all 5425
all 5426
imp 5427 2643
imp 5393 5428
imp 3065 5429
imp 5382 5430
all 5431
all 5432
= 1813 511
imp 5434 89
imp 1360 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 499 5440
imp 5441 89
imp 1982 5442
imp 5443 89
= 2313 2916
imp 5445 89
imp 2311 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 2307 5451
imp 5452 89
imp 2303 5453
imp 5454 89
= 1361 2866
imp 5456 89
imp 1360 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 499 5462
imp 5463 89
imp 506 5464
imp 5465 89
imp 5466 2560
imp 2547 5467
imp 2523 5468
imp 5455 5469
imp 2494 5470
all 5471
all 5472
all 5473
all 5474
all 5475
all 5476
all 5477
imp 5478 2643
imp 5444 5479
imp 4837 5480
imp 1938 5481
all 5482
all 5483
all 5484
= 1361 2154
imp 5486 89
imp 1360 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 499 5492
imp 5493 89
imp 506 5494
imp 5495 89
= 2313 2958
imp 5497 89
imp 2311 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 2307 5503
imp 5504 89
imp 2303 5505
imp 5506 89
imp 5507 2563
imp 2494 5508
all 5509
all 5510
all 5511
all 5512
all 5513
all 5514
all 5515
imp 5516 2643
imp 2456 5517
imp 5496 5518
imp 1938 5519
all 5520
all 5521
all 5522
all 5523
spec 2652 252 2738
spec 5524 127 5525
spec 5485 51 5526
spec 5433 216 5527
spec 5358 112 5528
spec 5308 17 5529
spec 2687 216 2738
mp 5248 5530 5531
mp 4748 5532 2738
mp 4735 5533 2738
imp 2620 5293
imp 2523 5535
imp 5281 5536
imp 2596 5537
all 5538
all 5539
all 5540
all 5541
all 5542
all 5543
spec 5544 304 2738
gen 5545
mp 5219 5534 5546
mp 4849 5147 5547
subst 4681 112 17 5548 5125
= 4724 4717
= 51 0
imp 5551 2074
= 304 51
imp 5553 89
all 5554
imp 5555 89
= 7 51
imp 5557 89
all 5558
imp 5559 89
+ 4925 1
= 5561 252
imp 5562 89
imp 5560 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5556 5568
imp 5569 89
imp 5552 5570
imp 5571 89
imp 236 1876
all 5573
all 5574
imp 5575 276
imp 5576 89
imp 5577 89
imp 232 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5551 2051
+ 4996 1
= 5588 395
imp 5589 89
imp 5560 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5556 5595
imp 5596 89
imp 5587 5597
imp 5598 89
imp 5551 2050
* 51 309
+ 5601 1
= 5602 309
imp 5603 89
imp 5560 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5556 5609
imp 5610 89
imp 5600 5611
imp 5612 89
imp 4760 1446
imp 5599 5614
imp 5586 5615
imp 3981 5616
imp 5613 5617
imp 5586 5618
imp 5551 2908
* 51 400
+ 5621 1
= 5622 400
imp 5623 89
imp 5560 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5556 5629
imp 5630 89
imp 5620 5631
imp 5632 89
= 112 309
imp 1478 5634
= 2512 400
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 2511 5640
imp 5641 89
imp 1483 5642
imp 5643 89
imp 5635 5644
imp 5645 89
imp 5551 393
+ 5028 1
= 5648 309
imp 5649 89
imp 5560 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5556 5655
imp 5656 89
imp 5647 5657
imp 5658 89
imp 5659 2560
imp 5586 5660
imp 5646 5661
imp 5633 5662
imp 5586 5663
all 5664
imp 5551 2952
* 51 511
+ 5667 1
= 5668 511
imp 5669 89
imp 5560 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5556 5675
imp 5676 89
imp 5666 5677
imp 5678 89
= 127 400
imp 1478 5680
= 1717 216
imp 5682 89
all 5683
imp 5684 89
+ 1488 252
= 5686 511
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 1483 5693
imp 5694 89
imp 5681 5695
imp 5696 89
= 1717 219
imp 5698 89
all 5699
imp 5700 89
+ 224 252
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 5575 5710
imp 5711 89
imp 5712 89
imp 232 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 1962 4870
imp 2631 5722
imp 5721 5723
imp 5697 5724
imp 5679 5725
imp 5586 5726
all 5727
all 5728
imp 5551 3462
* 51 1669
+ 5731 1
= 5732 1669
imp 5733 89
imp 5560 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5556 5739
imp 5740 89
imp 5730 5741
imp 5742 89
= 112 511
imp 1478 5744
= 2512 1669
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 2511 5750
imp 5751 89
imp 1483 5752
imp 5753 89
imp 5745 5754
imp 5755 89
imp 5721 3066
imp 5756 5757
imp 5743 5758
imp 5586 5759
all 5760
all 5761
all 5762
= 5561 2154
imp 5764 89
imp 5560 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5556 5770
imp 5771 89
imp 5552 5772
imp 5773 89
imp 5721 4838
imp 2523 5775
imp 5774 5776
imp 5586 5777
all 5778
all 5779
all 5780
all 5781
= 2278 219
imp 5783 89
all 5784
imp 5785 89
+ 224 400
= 17 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5786 5792
imp 5793 89
imp 5794 89
imp 5575 5795
imp 5796 89
imp 5797 89
imp 232 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5496 2560
imp 5721 5807
imp 2523 5808
imp 4860 5809
imp 5806 5810
all 5811
all 5812
all 5813
all 5814
all 5815
imp 2620 2561
imp 2523 5817
imp 2505 5818
imp 2596 5819
all 5820
all 5821
all 5822
all 5823
all 5824
all 5825
spec 5826 0 2738
spec 5816 51 5827
spec 5782 252 5828
spec 5763 5 5829
spec 5729 51 5830
spec 5665 127 5831
spec 5619 1 5832
spec 287 216 2738
mp 5586 5833 5834
+ 4925 0
= 5836 252
imp 5837 89
imp 5556 5838
imp 5839 89
imp 5592 5613
+ 218 1
= 5842 309
imp 5843 89
imp 5560 5844
imp 5845 89
= 5648 400
imp 5847 89
imp 5560 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5556 5853
imp 5854 89
imp 5647 5855
imp 5856 89
imp 5846 5857
all 5858
imp 5105 3065
all 5860
all 5861
spec 1376 252 2738
spec 5862 51 5863
spec 5859 252 5864
spec 5841 0 5865
spec 483 0 2738
mp 5556 2738 5867
+ 4996 0
= 5869 1
+ 252 0
add0 252
law 5872
+ 1 0
= 5869 5874
spec 56 252 2738
refl 5836
law 5877
subst 5875 4925 252 5876 5878
subst 5870 5871 252 5873 5879
mp 5837 5868 5880
intro 5881
mp 5840 5866 5882
mp 5599 5835 5883
mp 3525 5884 2738
mp 5586 5885 5834
+ 4914 0
= 5887 127
imp 5888 89
imp 5556 5889
imp 5890 89
imp 5565 5599
= 5842 395
imp 5893 89
imp 5560 5894
imp 5895 89
imp 5896 5659
all 5897
imp 4804 89
imp 1000 5899
imp 5900 89
imp 5901 2631
all 5902
all 5903
spec 1376 127 2738
spec 5904 51 5905
spec 5898 127 5906
spec 5892 0 5907
= 5836 1
add0 127
law 5910
= 5836 5874
spec 56 127 2738
refl 5887
law 5914
subst 5912 4914 127 5913 5915
subst 5909 4960 127 5911 5916
mp 5888 5868 5917
intro 5918
mp 5891 5908 5919
mp 5572 5886 5920
mp 4693 5921 2738
refl 5
law 5923
subst 1406 5 1 5922 5924
refl 4722
law 5926
subst 5550 1 5 5925 5927
subst 4815 17 112 5549 5928
subst 4720 4722 127 4814 5929
= 1 4719
imp 4787 4738
imp 5260 5932
imp 3381 5088
imp 5319 5934
all 5935
imp 505 3526
= 1389 511
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 1000 5942
imp 5943 89
imp 499 5944
imp 5945 89
imp 5937 5946
imp 5947 89
imp 5948 5102
imp 3065 5949
all 5950
all 5951
spec 1783 252 2738
spec 5952 216 5953
spec 5936 112 5954
spec 5933 5 5955
mp 4748 5956 2738
mp 3525 5957 2738
refl 4717
law 5959
subst 5931 4717 252 5958 5960
subst 3106 4717 127 5930 5961
mp 4715 2738 5962
intro 5963
gen 5964
mp 4695 4713 5965
intro 5966
dne 5967
mp 4714 2738 5968
intro 5969
gen 5970
mp 4695 4713 5971
intro 5972
dne 5973
mp 4680 2738 5974
intro 5975
gen 5976
mp 4663 4679 5977
intro 5978
dne 5979
mp 37 2738 5980
intro 5981
gen 5982
mp 4663 4679 5983
intro 5984
dne 5985
mp 104 2738 5986
intro 5987
spec 2724 1 2738
subst 3077 5 0 2738 2738
mp 2722 5989 5990
subst 1446 0 1 5991 2738
mp 104 2738 5992
intro 5993
mp 1851 5988 5994
intro 5995
dne 5996
intro 5997
gen 5998
intro 5999
imp 1360 2727
spec 6001 1 2738
imp 121 186
imp 1201 6003
spec 4636 5 4637
spec 6004 17 6005
mp 292 6006 2738
= 330 6
imp 6008 89
all 6009
imp 6010 89
imp 6011 121
spec 896 5 2738
spec 6012 17 6013
mp 615 6014 2738
mp 956 6007 6015
mp 1000 6002 6016
intro 6017
gen 6018
mp 4600 6000 6019
intro 6020
gen 6021
intro 6022
gen 6023
mp 4619 4648 6024
mp 4601 4616 6025
mp 2728 4598 6026
intro 6027
spec 1980 1 2738
= 169 511
imp 6030 89
all 6031
imp 6032 89
imp 6033 1876
all 6034
all 6035
* 4369 5
s 6037
= 330 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 112
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6036 6052
imp 6053 89
imp 6054 89
imp 232 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 1890 89
all 6066
imp 6067 89
spec 1341 216 2738
spec 6068 112 6069
spec 3097 1 3098
= 1489 0
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 1487 6076
imp 6077 89
imp 1483 6078
imp 6079 89
imp 4649 6080
imp 6081 89
imp 6082 191
spec 2701 216 2738
spec 6083 1 6084
imp 1478 104
= 2127 5
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 2126 6091
imp 6092 89
imp 1483 6093
imp 6094 89
imp 6086 6095
imp 6096 89
= 1361 0
imp 6098 89
imp 1360 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 499 6104
imp 6105 89
imp 506 6106
imp 6107 89
imp 1667 191
= 1440 0
imp 6110 89
imp 1438 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 945 6116
imp 6117 89
imp 6109 6118
imp 6119 89
imp 6120 191
spec 2010 17 2738
spec 6121 5 6122
mp 6108 6123 2738
subst 6097 5 0 6124 2738
mp 6082 6085 6125
= 2332 2024
imp 6127 89
all 6128
imp 6129 89
+ 2029 395
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6130 6136
imp 6137 89
imp 6138 89
imp 2019 6139
imp 6140 89
imp 6141 89
imp 232 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
= 2360 0
imp 6151 89
imp 1438 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 945 6157
imp 6158 89
imp 1668 6159
imp 6160 89
= 2062 511
imp 6162 89
imp 2060 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 2056 6168
imp 6169 89
imp 2052 6170
imp 6171 89
imp 4760 104
imp 6172 6173
imp 2049 6174
imp 3368 6175
imp 6161 6176
imp 6150 6177
imp 2074 1667
= 7 395
imp 6180 89
all 6181
imp 6182 89
+ 2250 1
= 6184 0
imp 6185 89
imp 6183 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 1647 6191
imp 6192 89
imp 6179 6193
imp 6194 89
= 3222 1669
imp 6196 89
imp 3192 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 3188 6202
imp 6203 89
imp 3220 6204
imp 6205 89
imp 1962 1446
imp 6206 6207
imp 3269 6208
imp 3183 6209
imp 6195 6210
imp 4394 6211
all 6212
= 1717 3280
imp 6214 89
all 6215
imp 6216 89
+ 3285 252
= 17 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6217 6223
imp 6224 89
imp 6225 89
imp 3276 6226
imp 6227 89
imp 6228 89
imp 232 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 5807
imp 2523 6238
imp 2713 6239
imp 4418 6240
all 6241
all 6242
= 2021 3436
imp 6244 89
all 6245
imp 6246 89
+ 3441 511
= 17 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 89
imp 3432 6256
imp 6257 89
imp 6258 89
imp 232 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
= 112 252
imp 1478 6268
= 2512 395
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 2511 6274
imp 6275 89
imp 1483 6276
imp 6277 89
imp 6269 6278
imp 6279 89
= 1717 3436
imp 6281 89
all 6282
imp 6283 89
+ 3441 252
= 17 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6284 6290
imp 6291 89
imp 6292 89
imp 3432 6293
imp 6294 89
imp 6295 89
imp 232 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 2561
imp 6280 6305
imp 2073 6306
imp 6267 6307
all 6308
all 6309
all 6310
= 3241 3583
imp 6312 89
all 6313
imp 6314 89
+ 3588 1669
= 17 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6315 6321
imp 6322 89
imp 6323 89
imp 3579 6324
imp 6325 89
imp 6326 89
imp 232 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 2908 2074
* 400 252
+ 6337 1
= 6338 0
imp 6339 89
imp 3192 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 3188 6345
imp 6346 89
imp 6336 6347
imp 6348 89
= 1717 3583
imp 6350 89
all 6351
imp 6352 89
+ 3588 252
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 3579 6362
imp 6363 89
imp 6364 89
imp 232 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 5293
imp 2523 6374
imp 6349 6375
imp 6335 6376
all 6377
all 6378
all 6379
all 6380
= 2278 3748
imp 6382 89
all 6383
imp 6384 89
+ 3753 400
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
imp 6393 89
imp 3744 6394
imp 6395 89
imp 6396 89
imp 232 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
= 1717 3748
imp 6406 89
all 6407
imp 6408 89
+ 3753 252
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 3744 6418
imp 6419 89
imp 6420 89
imp 232 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 5342
imp 2523 6430
imp 2713 6431
imp 6405 6432
all 6433
all 6434
all 6435
all 6436
all 6437
imp 2620 5416
imp 2523 6439
imp 2713 6440
imp 2596 6441
all 6442
all 6443
all 6444
all 6445
all 6446
all 6447
spec 6448 395 2738
spec 6438 17 6449
spec 6381 5 6450
spec 6311 1 6451
spec 6243 252 6452
spec 6213 127 6453
spec 6178 112 6454
mp 2620 6455 2738
mp 6108 6456 2738
mp 1962 6457 2738
mp 2596 6458 2738
mp 3054 6459 2738
mp 2523 6460 2738
refl 1
law 6462
subst 1950 1 112 6461 6463
subst 4870 1 0 6126 6464
mp 1667 2738 6465
intro 6466
gen 6467
mp 3102 3104 6468
intro 6469
dne 6470
mp 505 2738 6471
intro 6472
gen 6473
mp 3096 6071 6474
intro 6475
dne 6476
mp 393 2738 6477
intro 6478
gen 6479
mp 6065 6070 6480
intro 6481
dne 6482
intro 6483
intro 6484
intro 6485
gen 6486
gen 6487
gen 6488
gen 6489
mp 1979 6029 6490
subst 1950 1 0 6491 6463
intro 6492
gen 6493
mp 2725 6028 6494
intro 6495
imp 393 297
+ 70 0
= 6498 0
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 387 6503
imp 6504 89
imp 387 6505
imp 6506 89
imp 6497 6507
imp 6508 89
= 1460 0
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 1201 6514
imp 6515 89
imp 499 6516
imp 6517 89
imp 506 6518
imp 6519 89
= 1389 0
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 1000 6525
imp 6526 89
imp 499 6527
imp 6528 89
imp 1982 6529
imp 6530 89
imp 6531 104
imp 6520 6532
= 169 127
imp 6534 89
all 6535
imp 6536 89
* 127 1
+ 6538 17
= 6539 0
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6537 6544
imp 6545 89
imp 945 6546
imp 6547 89
imp 2221 6548
imp 6549 89
+ 6538 5
= 6551 0
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 1360 6556
imp 6557 89
imp 945 6558
imp 6559 89
imp 6109 6560
imp 6561 89
imp 6562 104
imp 6550 6563
all 6564
all 6533
all 6566
spec 1476 0 2738
spec 6567 5 6568
spec 6565 1 6569
spec 6533 0 6570
mp 2699 6571 2738
intro 5068
mp 6497 2738 6573
mp 387 2738 2738
* 5 0
+ 6576 0
= 6577 0
spec 6500 0 2738
* 17 0
+ 6580 0
= 6581 1
+ 0 0
add0 0
law 6584
= 6581 5874
mul0 5
law 6587
refl 6577
law 6589
subst 6586 6576 0 6588 6590
subst 6582 6583 0 6585 6591
mp 6578 6579 6592
intro 6593
mp 6502 6575 6594
intro 6595
intro 6596
mp 6506 6574 6597
intro 6598
mp 6509 6572 6599
intro 6600
gen 6601
gen 6602
mp 2702 6496 6603
intro 6604
imp 2657 706
all 6606
all 6607
imp 6608 2676
imp 6609 89
imp 6610 89
imp 232 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
spec 56 1 2738
* 112 127
s 6621
+ 6622 1
= 6623 2662
imp 6624 89
all 6625
imp 6626 89
+ 2667 6621
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
imp 6635 89
imp 6608 6636
imp 6637 89
imp 6638 89
imp 232 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 720 6647
spec 1248 1 2738
spec 1247 0 6649
spec 6648 51 6650
spec 287 1 2738
mp 287 6651 6652
subst 6619 55 1 6620 6653
gen 6654
mp 2688 6605 6655
intro 6656
+ 2866 2012
= 169 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 1876
all 6663
all 6664
+ 2756 1669
s 6666
* 6667 5
s 6668
= 330 6669
imp 6670 89
all 6671
imp 6672 89
* 1 6669
+ 6674 112
= 17 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
imp 6682 89
imp 6665 6683
imp 6684 89
imp 6685 89
imp 232 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
+ 1669 395
spec 6068 6697 6069
= 1343 2457
imp 6699 89
imp 1000 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 387 6705
imp 6706 89
imp 394 6707
imp 6708 89
imp 6709 89
all 6710
= 1343 2866
imp 6712 89
imp 1000 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 387 6718
imp 6719 89
imp 394 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
spec 1385 2160 2738
spec 6725 1 6726
= 395 112
+ 3988 2457
= 169 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 1876
all 6734
all 6735
+ 2916 2160
s 6737
* 6738 5
s 6739
= 330 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 112
= 17 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
imp 6753 89
imp 6736 6754
imp 6755 89
imp 6756 89
imp 232 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
spec 6068 2466 6069
= 309 127
= 1343 2916
imp 6770 89
imp 1000 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 387 6776
imp 6777 89
imp 394 6778
imp 6779 89
imp 6780 89
all 6781
= 1343 2958
imp 6783 89
imp 1000 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 387 6789
imp 6790 89
imp 394 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
spec 1385 2457 2738
spec 6796 1 6797
= 400 252
= 511 395
= 1669 1
= 395 5
imp 1478 6802
= 4370 216
imp 6804 89
all 6805
imp 6806 89
+ 1488 309
= 6808 17
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 1483 6815
imp 6816 89
imp 6803 6817
imp 6818 89
= 309 17
imp 1478 6820
= 2278 216
imp 6822 89
all 6823
imp 6824 89
+ 1488 400
= 6826 112
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 1483 6833
imp 6834 89
imp 6821 6835
imp 6836 89
imp 1478 1406
= 1489 112
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 1487 6843
imp 6844 89
imp 1483 6845
imp 6846 89
imp 6838 6847
imp 6848 89
= 309 1
imp 6849 6850
imp 6837 6851
imp 1478 1458
= 2127 127
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 2126 6858
imp 6859 89
imp 1483 6860
imp 6861 89
imp 6853 6862
imp 6863 89
imp 2150 104
imp 6864 6865
all 6866
imp 505 2121
= 1460 252
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 1201 6873
imp 6874 89
imp 499 6875
imp 6876 89
imp 6868 6877
imp 6878 89
imp 505 4681
= 1389 252
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 1000 6885
imp 6886 89
imp 499 6887
imp 6888 89
imp 6880 6889
imp 6890 89
imp 6891 104
imp 6879 6892
all 6893
all 6894
spec 1476 5 2738
spec 6895 216 6896
spec 6867 395 6897
spec 6852 1 6898
imp 1478 6850
= 6826 5
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6825 6905
imp 6906 89
imp 1483 6907
imp 6908 89
imp 6900 6909
imp 6910 89
= 1361 2958
imp 6912 89
imp 1360 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 499 6918
imp 6919 89
imp 506 6920
imp 6921 89
+ 4229 2916
= 169 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 1876
all 6928
all 6929
s 6729
* 6931 5
s 6932
= 1717 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 252
= 17 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
imp 6946 89
imp 6930 6947
imp 6948 89
imp 6949 89
imp 232 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
= 3344 2756
imp 6959 89
imp 3314 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 3310 6965
imp 6966 89
imp 3342 6967
imp 6968 89
= 3277 3748
imp 6970 89
all 6971
imp 6972 89
+ 3753 2154
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 89
imp 3744 6982
imp 6983 89
imp 6984 89
imp 232 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
= 2457 0
imp 6994 4066
= 304 2866
imp 6996 89
all 6997
imp 6998 89
= 7 2916
imp 7000 89
all 7001
imp 7002 89
* 2866 2756
+ 7004 1
= 7005 2958
imp 7006 89
imp 7003 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 6999 7012
imp 7013 89
imp 6995 7014
imp 7015 89
= 169 4229
imp 7017 89
all 7018
imp 7019 89
imp 7020 1876
all 7021
all 7022
+ 4173 1
s 3988
* 7025 5
s 7026
= 7024 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 2958
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 7040 89
imp 7023 7041
imp 7042 89
imp 7043 89
imp 232 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
= 169 4301
imp 7053 89
all 7054
imp 7055 89
imp 7056 1876
all 7057
all 7058
+ 7025 1
s 4123
* 7061 5
s 7062
= 7060 7063
imp 7064 89
all 7065
imp 7066 89
* 1 7063
+ 7068 3988
= 17 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
imp 7076 89
imp 7059 7077
imp 7078 89
imp 7079 89
imp 232 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
= 2866 0
= 2756 0
imp 7089 7090
= 304 2916
imp 7092 89
all 7093
imp 7094 89
= 7 2958
imp 7096 89
all 7097
imp 7098 89
* 2916 2457
+ 7100 1
= 7101 3988
imp 7102 89
imp 7099 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7095 7108
imp 7109 89
imp 7091 7110
imp 7111 89
= 3433 3892
imp 7113 89
all 7114
imp 7115 89
+ 3897 2012
= 17 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7116 7122
imp 7123 89
imp 7124 89
imp 3888 7125
imp 7126 89
imp 7127 89
imp 232 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
= 3501 2457
imp 7137 89
imp 3471 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 3467 7143
imp 7144 89
imp 3499 7145
imp 7146 89
+ 4301 2958
= 169 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 1876
all 7153
all 7154
+ 4123 2866
s 7156
* 7157 5
s 7158
= 2332 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 395
= 17 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
imp 7172 89
imp 7155 7173
imp 7174 89
imp 7175 89
imp 232 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
= 1440 3988
imp 7185 89
imp 1438 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 945 7191
imp 7192 89
imp 6109 7193
imp 7194 89
= 400 1
imp 7195 7196
imp 7184 7197
imp 7147 7198
imp 7136 7199
imp 7112 7200
imp 7088 7201
v n23
= 169 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 1876
all 7208
all 7209
+ 7061 1
s 4229
* 7212 5
s 7213
= 7211 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 4123
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 89
imp 7210 7228
imp 7229 89
imp 7230 89
imp 232 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 2916 0
imp 7240 6994
= 304 2958
imp 7242 89
all 7243
imp 7244 89
= 7 3988
imp 7246 89
all 7247
imp 7248 89
* 2958 2866
+ 7250 1
= 7251 4123
imp 7252 89
imp 7249 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7245 7258
imp 7259 89
imp 7241 7260
imp 7261 89
= 3580 4040
imp 7263 89
all 7264
imp 7265 89
+ 4045 2160
= 17 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
imp 7274 89
imp 4036 7275
imp 7276 89
imp 7277 89
imp 232 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
= 3648 2866
imp 7287 89
imp 3618 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 3614 7293
imp 7294 89
imp 3646 7295
imp 7296 89
+ 7203 3988
= 169 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 1876
all 7303
all 7304
s 6923
* 7306 5
s 7307
= 563 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 127
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
imp 7321 89
imp 7305 7322
imp 7323 89
imp 7324 89
imp 232 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
= 1343 4123
imp 7334 89
imp 1000 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 387 7340
imp 7341 89
imp 394 7342
imp 7343 89
= 511 1
imp 7344 7345
imp 7333 7346
imp 7297 7347
imp 7286 7348
imp 7262 7349
imp 7239 7350
all 7351
v n24
= 169 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 1876
all 7358
all 7359
+ 7212 1
s 4301
* 7362 5
s 7363
= 7361 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 4229
= 17 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
imp 7377 89
imp 7360 7378
imp 7379 89
imp 7380 89
imp 232 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
= 2958 0
imp 7390 7089
= 304 3988
imp 7392 89
all 7393
imp 7394 89
= 7 4123
imp 7396 89
all 7397
imp 7398 89
* 3988 2916
+ 7400 1
= 7401 4229
imp 7402 89
imp 7399 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7395 7408
imp 7409 89
imp 7391 7410
imp 7411 89
= 3745 4175
imp 7413 89
all 7414
imp 7415 89
+ 4180 2756
= 17 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7416 7422
imp 7423 89
imp 7424 89
imp 4172 7425
imp 7426 89
imp 7427 89
imp 232 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 3774 505
* 2012 112
+ 7438 1
= 7439 2916
imp 7440 89
imp 3783 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 3779 7446
imp 7447 89
imp 7437 7448
imp 7449 89
+ 7353 4123
= 169 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 1876
all 7456
all 7457
s 7148
* 7459 5
s 7460
= 563 7461
imp 7462 89
all 7463
imp 7464 89
* 1 7461
+ 7466 127
= 17 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7465 7472
imp 7473 89
imp 7474 89
imp 7458 7475
imp 7476 89
imp 7477 89
imp 232 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
= 1343 4229
imp 7487 89
imp 1000 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 387 7493
imp 7494 89
imp 394 7495
imp 7496 89
imp 7497 1446
imp 7486 7498
imp 7450 7499
imp 7436 7500
imp 7412 7501
imp 7389 7502
all 7503
all 7504
v n25
= 169 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 1876
all 7511
all 7512
+ 7362 1
s 7203
* 7515 5
s 7516
= 7514 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 4301
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7530 89
imp 7513 7531
imp 7532 89
imp 7533 89
imp 232 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
= 3988 0
imp 7543 7240
= 304 4123
imp 7545 89
all 7546
imp 7547 89
= 7 4229
imp 7549 89
all 7550
imp 7551 89
* 4123 2958
+ 7553 1
= 7554 4301
imp 7555 89
imp 7552 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7548 7561
imp 7562 89
imp 7544 7563
imp 7564 89
= 2332 7027
imp 7566 89
all 7567
imp 7568 89
+ 7032 395
= 17 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7569 7575
imp 7576 89
imp 7577 89
imp 7023 7578
imp 7579 89
imp 7580 89
imp 232 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
= 2360 2958
imp 7590 89
imp 1438 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 945 7596
imp 7597 89
imp 1668 7598
imp 7599 89
+ 7506 4229
= 169 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 1876
all 7606
all 7607
s 7298
* 7609 5
s 7610
= 563 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 127
= 17 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
imp 7624 89
imp 7608 7625
imp 7626 89
imp 7627 89
imp 232 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
= 1343 4301
imp 7637 89
imp 1000 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 387 7643
imp 7644 89
imp 394 7645
imp 7646 89
imp 7647 1446
imp 7636 7648
imp 7600 7649
imp 7589 7650
imp 7565 7651
imp 7542 7652
all 7653
all 7654
all 7655
v n26
= 169 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 1876
all 7662
all 7663
+ 7515 1
s 7353
* 7666 5
s 7667
= 7665 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 7203
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
imp 7681 89
imp 7664 7682
imp 7683 89
imp 7684 89
imp 232 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
= 4123 0
imp 7694 2074
= 304 4229
imp 7696 89
all 7697
imp 7698 89
= 7 4301
imp 7700 89
all 7701
imp 7702 89
* 4229 252
+ 7704 1
= 7705 7203
imp 7706 89
imp 7703 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7699 7712
imp 7713 89
imp 7695 7714
imp 7715 89
= 2332 7063
imp 7717 89
all 7718
imp 7719 89
+ 7068 395
= 17 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 7728 89
imp 7059 7729
imp 7730 89
imp 7731 89
imp 232 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
+ 7657 4301
= 169 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 1876
all 7746
all 7747
s 7451
* 7749 5
s 7750
= 563 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 127
= 17 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
imp 7764 89
imp 7748 7765
imp 7766 89
imp 7767 89
imp 232 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 1343 7203
imp 7777 89
imp 1000 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 387 7783
imp 7784 89
imp 394 7785
imp 7786 89
imp 7787 1446
imp 7776 7788
imp 2371 7789
imp 7740 7790
imp 7716 7791
imp 7693 7792
all 7793
all 7794
all 7795
all 7796
v n27
= 169 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 1876
all 7803
all 7804
s 7506
* 7806 5
s 7807
= 2278 7808
imp 7809 89
all 7810
imp 7811 89
* 1 7808
+ 7813 400
= 17 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7812 7819
imp 7820 89
imp 7821 89
imp 7805 7822
imp 7823 89
imp 7824 89
imp 232 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
= 2313 7353
imp 7834 89
imp 2311 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 2307 7840
imp 7841 89
imp 2303 7842
imp 7843 89
= 2332 7214
imp 7845 89
all 7846
imp 7847 89
+ 7219 395
= 17 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7848 7854
imp 7855 89
imp 7856 89
imp 7210 7857
imp 7858 89
imp 7859 89
imp 232 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
+ 7798 7203
= 169 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 1876
all 7874
all 7875
s 7601
* 7877 5
s 7878
= 563 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 127
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7892 89
imp 7876 7893
imp 7894 89
imp 7895 89
imp 232 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
= 1343 7353
imp 7905 89
imp 1000 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 387 7911
imp 7912 89
imp 394 7913
imp 7914 89
imp 7915 1446
imp 7904 7916
imp 2371 7917
imp 7868 7918
imp 7844 7919
imp 7833 7920
all 7921
all 7922
all 7923
all 7924
all 7925
v n28
= 169 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 1876
all 7932
all 7933
s 7657
* 7935 5
s 7936
= 2278 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 400
= 17 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
imp 7950 89
imp 7934 7951
imp 7952 89
imp 7953 89
imp 232 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
= 2313 7506
imp 7963 89
imp 2311 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 2307 7969
imp 7970 89
imp 2303 7971
imp 7972 89
+ 7927 2154
= 169 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 1876
all 7979
all 7980
+ 7657 511
s 7982
* 7983 5
s 7984
= 563 7985
imp 7986 89
all 7987
imp 7988 89
* 1 7985
+ 7990 127
= 17 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7989 7996
imp 7997 89
imp 7998 89
imp 7981 7999
imp 8000 89
imp 8001 89
imp 232 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
= 1343 7506
imp 8011 89
imp 1000 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 387 8017
imp 8018 89
imp 394 8019
imp 8020 89
imp 8021 1446
imp 8010 8022
imp 2371 8023
imp 2359 8024
imp 7973 8025
imp 7962 8026
all 8027
all 8028
all 8029
all 8030
all 8031
all 8032
= 2313 7657
imp 8034 89
imp 2311 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 2307 8040
imp 8041 89
imp 2303 8042
imp 8043 89
= 1343 7657
imp 8045 89
imp 1000 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 387 8051
imp 8052 89
imp 394 8053
imp 8054 89
imp 8055 1446
imp 2408 8056
imp 2371 8057
imp 2359 8058
imp 8044 8059
imp 2302 8060
all 8061
all 8062
all 8063
all 8064
all 8065
all 8066
all 8067
spec 2433 2916 2738
spec 8068 2866 8069
spec 8033 2012 8070
spec 7926 2457 8071
spec 7797 2160 8072
spec 7656 400 8073
spec 7505 309 8074
spec 7352 17 8075
spec 7202 5 8076
mp 7052 8077 2738
mp 7016 8078 2738
mp 6993 8079 2738
mp 6969 8080 2738
mp 6958 8081 2738
mp 6922 8082 2738
subst 6911 309 5 8083 2738
mp 6819 6899 8084
mp 1962 8085 2738
refl 395
law 8087
subst 3369 395 1 8086 8088
= 2313 3988
imp 8090 89
imp 2311 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 2307 8096
imp 8097 89
imp 2303 8098
imp 8099 89
= 2278 6933
imp 8101 89
all 8102
imp 8103 89
+ 6938 400
= 17 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8104 8110
imp 8111 89
imp 8112 89
imp 6930 8113
imp 8114 89
imp 8115 89
imp 232 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
= 2021 7159
imp 8125 89
all 8126
imp 8127 89
+ 7164 511
= 17 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8128 8134
imp 8135 89
imp 8136 89
imp 7155 8137
imp 8138 89
imp 8139 89
imp 232 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
= 2062 4123
imp 8149 89
imp 2060 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 2056 8155
imp 8156 89
imp 2052 8157
imp 8158 89
= 127 252
imp 1478 8160
= 5686 395
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 5685 8166
imp 8167 89
imp 1483 8168
imp 8169 89
imp 8161 8170
imp 8171 89
= 2360 3988
imp 8173 89
imp 1438 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 945 8179
imp 8180 89
imp 1668 8181
imp 8182 89
imp 6849 4870
imp 8183 8184
imp 7184 8185
imp 8172 8186
imp 8159 8187
imp 8148 8188
= 3241 7308
imp 8190 89
all 8191
imp 8192 89
+ 7313 1669
= 17 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
imp 8201 89
imp 7305 8202
imp 8203 89
imp 8204 89
imp 232 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
= 3194 4229
imp 8214 89
imp 3192 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 3188 8220
imp 8221 89
imp 3184 8222
imp 8223 89
= 4370 7308
imp 8225 89
all 8226
imp 8227 89
+ 7313 309
= 17 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 7305 8237
imp 8238 89
imp 8239 89
imp 232 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 2074 393
* 252 17
+ 8250 1
= 8251 4123
imp 8252 89
imp 6183 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 1647 8258
imp 8259 89
imp 8249 8260
imp 8261 89
imp 1962 4443
imp 8262 8263
imp 8248 8264
imp 3170 8265
imp 8224 8266
imp 8213 8267
all 8268
= 3277 7461
imp 8270 89
all 8271
imp 8272 89
+ 7466 2154
= 17 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
imp 8281 89
imp 7458 8282
imp 8283 89
imp 8284 89
imp 232 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
= 3344 4301
imp 8294 89
imp 3314 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 3310 8300
imp 8301 89
imp 3342 8302
imp 8303 89
= 395 309
imp 1478 8305
= 6808 400
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 6807 8311
imp 8312 89
imp 1483 8313
imp 8314 89
imp 8306 8315
imp 8316 89
= 1717 7461
imp 8318 89
all 8319
imp 8320 89
+ 7466 252
= 17 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8321 8327
imp 8328 89
imp 8329 89
imp 7458 8330
imp 8331 89
imp 8332 89
imp 232 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
= 1361 4229
imp 8342 89
imp 1360 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 499 8348
imp 8349 89
imp 506 8350
imp 8351 89
imp 1962 3106
imp 8352 8353
imp 8341 8354
imp 8317 8355
imp 8304 8356
imp 8293 8357
all 8358
all 8359
= 3433 7611
imp 8361 89
all 8362
imp 8363 89
+ 7616 2012
= 17 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8364 8370
imp 8371 89
imp 8372 89
imp 7608 8373
imp 8374 89
imp 8375 89
imp 232 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
= 3501 7203
imp 8385 89
imp 3471 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 3467 8391
imp 8392 89
imp 3499 8393
imp 8394 89
= 112 400
imp 1478 8396
= 2512 511
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 2511 8402
imp 8403 89
imp 1483 8404
imp 8405 89
imp 8397 8406
imp 8407 89
= 1717 7611
imp 8409 89
all 8410
imp 8411 89
+ 7616 252
= 17 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8420 89
imp 7608 8421
imp 8422 89
imp 8423 89
imp 232 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
= 1361 4301
imp 8433 89
imp 1360 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 499 8439
imp 8440 89
imp 506 8441
imp 8442 89
imp 8443 2560
imp 8432 8444
imp 8408 8445
imp 8395 8446
imp 8384 8447
all 8448
all 8449
all 8450
= 3580 7751
imp 8452 89
all 8453
imp 8454 89
+ 7756 2160
= 17 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8455 8461
imp 8462 89
imp 8463 89
imp 7748 8464
imp 8465 89
imp 8466 89
imp 232 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
= 3620 7353
imp 8476 89
imp 3618 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 3614 8482
imp 8483 89
imp 3610 8484
imp 8485 89
= 1717 7751
imp 8487 89
all 8488
imp 8489 89
+ 7756 252
= 17 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8490 8496
imp 8497 89
imp 8498 89
imp 7748 8499
imp 8500 89
imp 8501 89
imp 232 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
= 1361 7203
imp 8511 89
imp 1360 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 499 8517
imp 8518 89
imp 506 8519
imp 8520 89
imp 8521 2560
imp 8510 8522
imp 2523 8523
imp 8486 8524
imp 8475 8525
all 8526
all 8527
all 8528
all 8529
= 2278 7879
imp 8531 89
all 8532
imp 8533 89
+ 7884 400
= 17 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 8542 89
imp 7876 8543
imp 8544 89
imp 8545 89
imp 232 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
= 1717 7879
imp 8555 89
all 8556
imp 8557 89
+ 7884 252
= 17 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8566 89
imp 7876 8567
imp 8568 89
imp 8569 89
imp 232 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
= 1361 7353
imp 8579 89
imp 1360 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 499 8585
imp 8586 89
imp 506 8587
imp 8588 89
imp 8589 2560
imp 8578 8590
imp 2523 8591
imp 7973 8592
imp 8554 8593
all 8594
all 8595
all 8596
all 8597
all 8598
= 2278 7985
imp 8600 89
all 8601
imp 8602 89
+ 7990 400
= 17 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 89
imp 7981 8612
imp 8613 89
imp 8614 89
imp 232 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
= 1717 7985
imp 8624 89
all 8625
imp 8626 89
+ 7990 252
= 17 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8635 89
imp 7981 8636
imp 8637 89
imp 8638 89
imp 232 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
= 1361 7506
imp 8648 89
imp 1360 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 499 8654
imp 8655 89
imp 506 8656
imp 8657 89
imp 8658 2560
imp 8647 8659
imp 2523 8660
imp 8044 8661
imp 8623 8662
all 8663
all 8664
all 8665
all 8666
all 8667
all 8668
spec 8669 2012 2738
spec 8599 252 8670
spec 8530 127 8671
spec 8451 112 8672
spec 8360 17 8673
spec 8269 5 8674
spec 8189 1 8675
mp 8124 8676 2738
mp 8100 8677 2738
mp 2523 8678 2738
mp 6958 8679 2738
mp 6922 8680 2738
mp 1962 8681 2738
subst 4870 1 395 8089 8682
= 511 127
imp 1478 8684
= 3241 216
imp 8686 89
all 8687
imp 8688 89
+ 1488 1669
= 8690 252
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 1483 8697
imp 8698 89
imp 8685 8699
imp 8700 89
= 1669 252
imp 1478 8702
= 3277 216
imp 8704 89
all 8705
imp 8706 89
+ 1488 2154
= 8708 395
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8707 8713
imp 8714 89
imp 1483 8715
imp 8716 89
imp 8703 8717
imp 8718 89
imp 4760 6801
imp 8719 8720
imp 4787 104
imp 3685 8722
all 8723
imp 505 3825
= 1460 400
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 1201 8730
imp 8731 89
imp 499 8732
imp 8733 89
imp 8725 8734
imp 8735 89
imp 4803 104
imp 8736 8737
all 8738
all 8739
spec 1476 127 2738
spec 8740 216 8741
spec 8724 511 8742
spec 8721 112 8743
imp 1478 6801
= 8708 5
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8707 8750
imp 8751 89
imp 1483 8752
imp 8753 89
imp 8745 8754
imp 8755 89
imp 3774 3609
* 2012 2154
+ 8758 1
= 8759 2457
imp 8760 89
imp 3783 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 3779 8766
imp 8767 89
imp 8757 8768
imp 8769 89
imp 6994 7090
* 2866 2457
+ 8772 1
= 8773 3988
imp 8774 89
imp 7003 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 6999 8780
imp 8781 89
imp 8771 8782
imp 8783 89
imp 7089 6994
* 2916 2866
+ 8786 1
= 8787 4123
imp 8788 89
imp 7099 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 7095 8794
imp 8795 89
imp 8785 8796
imp 8797 89
imp 3918 3774
* 2160 2012
+ 8800 1
= 8801 2866
imp 8802 89
imp 3927 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 3923 8808
imp 8809 89
imp 8799 8810
imp 8811 89
= 3081 4123
imp 8813 89
imp 2060 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 2056 8819
imp 8820 89
imp 2857 8821
imp 8822 89
= 2154 1
imp 8823 8824
imp 8148 8825
imp 8812 8826
imp 3917 8827
imp 8798 8828
imp 7088 8829
imp 7240 7089
* 2958 2916
+ 8832 1
= 8833 4229
imp 8834 89
imp 7249 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 7245 8840
imp 8841 89
imp 8831 8842
imp 8843 89
imp 4066 3918
* 2756 2160
+ 8846 1
= 8847 2916
imp 8848 89
imp 4075 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 4071 8854
imp 8855 89
imp 8845 8856
imp 8857 89
= 2012 1
imp 7497 8859
imp 7333 8860
imp 8858 8861
imp 4065 8862
imp 8844 8863
imp 7239 8864
all 8865
imp 7390 7240
* 3988 2958
+ 8868 1
= 8869 4301
imp 8870 89
imp 7399 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 7395 8876
imp 8877 89
imp 8867 8878
imp 8879 89
+ 4038 1
= 8881 4175
imp 8882 89
all 8883
imp 8884 89
+ 4180 2916
= 17 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8885 8891
imp 8892 89
imp 8893 89
imp 4172 8894
imp 8895 89
imp 8896 89
imp 232 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 7090 505
= 304 2457
imp 8907 89
all 8908
imp 8909 89
= 7 2866
imp 8911 89
all 8912
imp 8913 89
* 2457 112
+ 8915 1
= 8916 2958
imp 8917 89
imp 8914 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8910 8923
imp 8924 89
imp 8906 8925
imp 8926 89
imp 7486 7648
imp 8927 8928
imp 8905 8929
imp 8880 8930
imp 7389 8931
all 8932
all 8933
imp 7543 7390
* 4123 3988
+ 8936 1
= 8937 7203
imp 8938 89
imp 7552 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 7548 8944
imp 8945 89
imp 8935 8946
imp 8947 89
imp 7636 7788
imp 8183 8949
imp 7589 8950
imp 8948 8951
imp 7542 8952
all 8953
all 8954
all 8955
= 7705 7353
imp 8957 89
imp 7703 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 7699 8963
imp 8964 89
imp 7695 8965
imp 8966 89
imp 7776 7916
imp 2371 8968
imp 7740 8969
imp 8967 8970
imp 7693 8971
all 8972
all 8973
all 8974
all 8975
imp 7904 8022
imp 2371 8977
imp 7868 8978
imp 7973 8979
imp 7833 8980
all 8981
all 8982
all 8983
all 8984
all 8985
imp 8010 8056
imp 2371 8987
imp 2359 8988
imp 8044 8989
imp 7962 8990
all 8991
all 8992
all 8993
all 8994
all 8995
all 8996
= 2313 7798
imp 8998 89
imp 2311 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 2307 9004
imp 9005 89
imp 2303 9006
imp 9007 89
= 1343 7798
imp 9009 89
imp 1000 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 387 9015
imp 9016 89
imp 394 9017
imp 9018 89
imp 9019 1446
imp 2408 9020
imp 2371 9021
imp 2359 9022
imp 9008 9023
imp 2302 9024
all 9025
all 9026
all 9027
all 9028
all 9029
all 9030
all 9031
spec 2433 2958 2738
spec 9032 2866 9033
spec 8997 2012 9034
spec 8986 2457 9035
spec 8976 2756 9036
spec 8956 2154 9037
spec 8934 1669 9038
spec 8866 252 9039
spec 8830 127 9040
mp 7052 9041 2738
mp 8784 9042 2738
mp 3773 9043 2738
mp 8770 9044 2738
mp 8124 9045 2738
mp 8100 9046 2738
subst 8756 1669 127 9047 2738
mp 8701 8744 9048
mp 2523 9049 2738
subst 6801 112 395 8683 9050
mp 6800 2738 9051
intro 9052
gen 9053
mp 3102 3104 9054
intro 9055
dne 9056
mp 6799 2738 9057
intro 9058
gen 9059
mp 6782 6798 9060
intro 9061
dne 9062
mp 6769 2738 9063
intro 9064
gen 9065
mp 6767 6768 9066
intro 9067
dne 9068
mp 6728 2738 9069
intro 9070
gen 9071
mp 3102 3104 9072
intro 9073
dne 9074
mp 3105 2738 9075
intro 9076
gen 9077
mp 6711 6727 9078
intro 9079
dne 9080
mp 3100 2738 9081
intro 9082
gen 9083
mp 6696 6698 9084
intro 9085
dne 9086
intro 9087
intro 9088
intro 9089
intro 9090
intro 9091
intro 9092
gen 9093
gen 9094
gen 9095
gen 9096
gen 9097
gen 9098
gen 9099
intro 9100
intro 9101
intro 9102
intro 9103
gen 9104
gen 9105
gen 9106
gen 9107
gen 9108
gen 9109
mp 2653 6657 9110
intro 9111
imp 393 505
* 17 112
+ 9114 1
= 9115 511
imp 9116 89
imp 1000 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 387 9122
imp 9123 89
imp 9113 9124
imp 9125 89
imp 505 1667
+ 6621 1
= 9128 1669
imp 9129 89
imp 1360 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 499 9135
imp 9136 89
imp 9127 9137
imp 9138 89
= 1813 1669
imp 9140 89
imp 1360 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 499 9146
imp 9147 89
imp 1982 9148
imp 9149 89
imp 9150 2559
imp 9139 9151
= 147 2154
imp 9153 89
imp 1438 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 945 9159
imp 9160 89
imp 2221 9161
imp 9162 89
= 1440 2154
imp 9164 89
imp 1438 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 945 9170
imp 9171 89
imp 6109 9172
imp 9173 89
imp 9174 104
imp 9163 9175
all 9176
= 1813 2012
imp 9178 89
imp 1360 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 499 9184
imp 9185 89
imp 1982 9186
imp 9187 89
imp 9188 104
imp 2558 9189
all 9190
all 9191
spec 1996 400 2738
spec 9192 5 9193
spec 9177 17 9194
spec 9152 1 9195
imp 191 1667
+ 452 1
= 9198 1669
imp 9199 89
imp 292 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 308 9205
imp 9206 89
imp 9197 9207
imp 9208 89
* 400 395
s 9210
+ 9211 1
= 9212 2383
imp 9213 89
all 9214
imp 9215 89
+ 2388 9210
= 17 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9216 9222
imp 9223 89
imp 9224 89
imp 2379 9225
imp 9226 89
imp 9227 89
imp 232 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
+ 2160 2012
= 169 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 1876
all 9242
all 9243
+ 2154 1669
s 9245
* 9246 5
s 9247
= 1717 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 252
= 17 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9261 89
imp 9244 9262
imp 9263 89
imp 9264 89
imp 232 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
= 330 9248
imp 9274 89
all 9275
imp 9276 89
+ 9253 112
= 17 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9277 9283
imp 9284 89
imp 9285 89
imp 9244 9286
imp 9287 89
imp 9288 89
imp 232 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 1446
imp 9273 9298
+ 2756 2160
= 169 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 1876
all 9305
all 9306
s 2372
* 9308 5
s 9309
= 563 9310
imp 9311 89
all 9312
imp 9313 89
* 1 9310
+ 9315 127
= 17 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9314 9321
imp 9322 89
imp 9323 89
imp 9307 9324
imp 9325 89
imp 9326 89
imp 232 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
= 330 9310
imp 9336 89
all 9337
imp 9338 89
+ 9315 112
= 17 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9339 9345
imp 9346 89
imp 9347 89
imp 9307 9348
imp 9349 89
imp 9350 89
imp 232 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 104
imp 9335 9360
all 9361
+ 309 395
spec 4525 9363 4526
spec 9362 5 9364
spec 9299 1563 9365
mp 2408 9366 2738
= 330 2024
imp 9368 89
all 9369
imp 9370 89
+ 2029 112
= 17 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
imp 9379 89
imp 2019 9380
imp 9381 89
imp 9382 89
imp 232 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
s 3315
+ 9392 1
= 9393 9248
imp 9394 89
all 9395
imp 9396 89
+ 9253 3315
= 17 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9397 9403
imp 9404 89
imp 9405 89
imp 9244 9406
imp 9407 89
imp 9408 89
imp 232 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9391 9417
+ 2756 395
= 169 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 1876
all 9424
all 9425
* 1669 112
s 9427
+ 9428 1
+ 2012 127
s 9430
* 9431 5
s 9432
= 9429 9433
imp 9434 89
all 9435
imp 9436 89
* 1 9433
+ 9438 9427
= 17 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9437 9444
imp 9445 89
imp 9446 89
imp 9426 9447
imp 9448 89
imp 9449 89
imp 232 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 1890 9458
all 9459
= 330 3244
imp 9461 89
all 9462
imp 9463 89
+ 3249 112
= 17 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
imp 9472 89
imp 3240 9473
imp 9474 89
imp 9475 89
imp 232 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
+ 2457 395
= 169 9485
imp 9486 89
all 9487
imp 9488 89
imp 9489 1876
all 9490
all 9491
+ 2160 127
s 9493
* 9494 5
s 9495
= 1565 9496
imp 9497 89
all 9498
imp 9499 89
* 1 9496
+ 9501 1563
= 17 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9500 9507
imp 9508 89
imp 9509 89
imp 9492 9510
imp 9511 89
imp 9512 89
imp 232 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 1890 9521
all 9522
all 9523
imp 9484 9524
imp 1559 1876
all 9526
all 9527
imp 9528 1583
imp 9529 89
imp 9530 89
imp 232 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 1890 9539
all 9540
all 9541
imp 1890 9542
all 9543
spec 1600 216 2738
spec 9544 309 9545
spec 9525 252 9546
mp 2302 9547 2738
spec 9460 395 9548
spec 9418 112 9549
mp 2359 9550 2738
mp 9236 9367 9551
subst 1406 5 1563 9552 5924
= 2062 1669
imp 9554 89
imp 2060 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 2056 9560
imp 9561 89
imp 2052 9562
imp 9563 89
* 252 5
+ 9565 1
= 9566 395
imp 9567 89
imp 6183 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 1647 9573
imp 9574 89
imp 2213 9575
imp 9576 89
* 395 127
= 9578 0
imp 9579 191
= 304 2076
imp 9581 89
all 9582
imp 9583 89
= 7 9210
imp 9585 89
all 9586
imp 9587 89
* 2076 5
+ 9589 1
= 9590 1669
imp 9591 89
imp 9588 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9584 9597
imp 9598 89
imp 9580 9599
imp 9600 89
imp 9577 9601
imp 9564 9602
imp 1647 9603
imp 2056 9604
= 3222 2154
imp 9606 89
imp 3192 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 3188 9612
imp 9613 89
imp 3220 9614
imp 9615 89
* 395 5
+ 9617 1
= 9618 17
imp 9619 89
imp 2311 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 2307 9625
imp 9626 89
imp 2804 9627
imp 9628 89
= 2076 0
imp 9630 191
= 304 9210
imp 9632 89
all 9633
imp 9634 89
* 511 309
= 7 9636
imp 9637 89
all 9638
imp 9639 89
* 9210 5
+ 9641 1
= 9642 2154
imp 9643 89
imp 9640 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9635 9649
imp 9650 89
imp 9631 9651
imp 9652 89
imp 9629 9653
imp 9616 9654
imp 2307 9655
imp 3188 9656
all 9657
imp 2952 393
* 511 17
+ 9660 1
= 9661 2012
imp 9662 89
imp 3314 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 3310 9668
imp 9669 89
imp 9659 9670
imp 9671 89
= 3221 0
imp 9673 191
= 304 3315
imp 9675 89
all 9676
imp 9677 89
= 7 3472
imp 9679 89
all 9680
imp 9681 89
* 3315 5
+ 9683 1
= 9684 2012
imp 9685 89
imp 9682 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9678 9691
imp 9692 89
imp 9674 9693
imp 9694 89
imp 2243 9695
imp 9672 9696
imp 499 9697
imp 3310 9698
all 9699
all 9700
= 147 2160
imp 9702 89
imp 1438 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 945 9708
imp 9709 89
imp 2221 9710
imp 9711 89
= 2256 2160
imp 9713 89
imp 2254 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 2249 9719
imp 9720 89
imp 2245 9721
imp 9722 89
imp 2243 9723
imp 9712 9724
imp 499 9725
imp 945 9726
all 9727
all 9728
all 9729
spec 2275 400 2738
spec 9730 252 9731
spec 9701 112 9732
spec 9658 127 9733
spec 9605 17 9734
imp 9484 308
imp 1890 308
all 9737
spec 835 216 2738
spec 483 51 2738
mp 1483 9739 9740
spec 9738 309 9741
spec 9736 252 9742
mp 2302 9743 2738
mp 2307 9735 9744
imp 9391 308
spec 9738 395 9741
spec 9746 112 9747
mp 2359 9748 2738
mp 945 9745 9749
mp 2324 9750 2738
mp 2371 9751 2738
subst 9209 1563 5 9553 9752
mp 9126 9196 9753
mp 2419 9754 2738
intro 9755
intro 9756
intro 9757
intro 9758
intro 9759
intro 9760
gen 9761
gen 9762
gen 9763
gen 9764
gen 9765
gen 9766
gen 9767
gen 9768
gen 9769
mp 2434 9112 9770
intro 9771
mp 2229 2738 2738
intro 9773
intro 9774
mp 2231 2738 9775
intro 9776
dne 9777
mp 945 9778 2738
= 1429 0
imp 9780 393
= 304 2250
imp 9782 89
all 9783
imp 9784 89
= 7 2312
imp 9786 89
all 9787
imp 9788 89
* 2250 17
+ 9790 1
= 9791 395
imp 9792 89
imp 9789 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9785 9798
imp 9799 89
imp 9781 9800
imp 9801 89
= 147 112
imp 9803 89
imp 1438 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 945 9809
imp 9810 89
imp 2221 9811
mp 9810 2738 2738
intro 9813
intro 9814
mp 9812 2738 9815
intro 9816
dne 9817
mp 945 9818 2738
= 2250 0
imp 9820 505
= 304 2312
imp 9822 89
all 9823
imp 9824 89
= 7 2061
imp 9826 89
all 9827
imp 9828 89
* 2312 112
+ 9830 1
= 9831 309
imp 9832 89
imp 9829 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9825 9838
imp 9839 89
imp 9821 9840
imp 9841 89
+ 9617 17
s 9843
+ 9844 1
= 9845 2312
imp 9846 89
all 9847
imp 9848 89
* 252 1
+ 9850 5
+ 9790 9851
= 9852 395
imp 9853 89
imp 9849 9854
imp 9855 89
= 2312 0
imp 9857 1667
= 304 2061
imp 9859 89
all 9860
imp 9861 89
= 7 3193
imp 9863 89
all 9864
imp 9865 89
* 2061 127
+ 9867 1
= 9868 400
imp 9869 89
imp 9866 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9862 9875
imp 9876 89
imp 9858 9877
imp 9878 89
imp 9835 9879
* 2061 5
+ 9881 1
= 9882 400
imp 9883 89
imp 9866 9884
imp 9885 89
= 2061 0
imp 9887 393
= 304 3193
imp 9889 89
all 9890
imp 9891 89
= 7 3343
imp 9893 89
all 9894
imp 9895 89
* 3193 17
+ 9897 1
= 9898 511
imp 9899 89
imp 9896 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9892 9905
imp 9906 89
imp 9888 9907
imp 9908 89
imp 9886 9909
all 9910
imp 2412 4837
all 9912
all 9913
spec 1376 395 2738
spec 9914 2250 9915
spec 9911 17 9916
spec 9880 9851 9917
* 395 6
+ 9919 1
= 9920 2312
imp 9921 89
all 9922
imp 9923 89
= 9845 9919
imp 9925 89
all 9926
imp 9927 89
* 309 17
+ 9929 112
s 9930
+ 9931 1
* 309 168
= 9932 9933
imp 9934 89
all 9935
imp 9936 89
+ 9933 1
= 9938 5
imp 9939 89
all 9940
imp 9941 89
= 9932 5
imp 9943 89
all 9944
imp 9945 89
imp 9942 9946
imp 9937 9947
* 400 112
+ 9949 127
s 9950
+ 9951 1
= 9952 17
imp 9953 89
all 9954
imp 9955 89
= 9952 5
imp 9957 89
all 9958
imp 9959 89
imp 108 9960
imp 9956 9961
all 9962
* 252 193
s 9851
spec 125 9965 2738
spec 9963 9964 9966
spec 9948 2250 9967
+ 9617 168
+ 9969 1
= 9970 9919
imp 9971 89
all 9972
imp 9973 89
= 9845 9969
imp 9975 89
all 9976
imp 9977 89
+ 9929 329
= 9932 9979
imp 9980 89
all 9981
imp 9982 89
+ 9979 1
= 9984 5
imp 9985 89
all 9986
imp 9987 89
imp 9988 9946
imp 9983 9989
+ 9850 6
spec 9963 9991 9966
spec 9990 9964 9992
= 9965 9991
= 9844 1
imp 9995 9946
spec 110 9965 2738
spec 9996 9991 9997
* 1 252
+ 9999 5
+ 51 10000
= 1 9969
= 9969 1
+ 51 5
+ 9999 10004
+ 691 304
+ 691 1
+ 51 10007
= 10006 10008
* 17 309
+ 10010 8
+ 10010 1
+ 5 10012
= 10011 10013
all 10014
spec 34 9999 2738
spec 10015 51 10016
spec 10009 5 10017
+ 9999 6
+ 691 168
= 10020 10007
= 168 1
+ 5 51
= 25 42
spec 15 5 2738
spec 10024 51 10025
+ 17 51
= 1 10027
= 10027 1
+ 5 0
s 10030
+ 17 0
s 10032
= 10033 193
add0 5
law 10035
refl 10031
law 10037
subst 10034 10030 5 10036 10038
addS 5 0
law 10040
subst 10029 10031 6 10039 10041
refl 10023
law 10043
subst 10028 10023 6 10042 10044
subst 10022 10023 10004 10026 10045
refl 10019
law 10047
subst 10021 6 10004 10046 10048
+ 1 168
= 9969 10050
* 395 1
* 1 395
= 10052 10053
spec 66 252 2738
spec 10054 1 10055
refl 9991
law 10057
subst 10051 9850 9999 10056 10058
subst 10003 10019 10005 10049 10059
subst 10003 10005 10001 10018 10060
subst 10002 9991 10001 10061 10058
+ 10000 51
+ 691 17
+ 10064 51
= 10065 1
+ 9999 10023
+ 691 10027
= 10068 10007
refl 10067
law 10070
subst 10069 10023 10004 10026 10071
+ 10064 1
+ 691 25
= 10073 10074
+ 10010 5
+ 10076 1
= 10077 10011
all 10078
spec 23 9999 2738
spec 10079 5 10080
spec 10075 51 10081
subst 10066 10067 10005 10072 10082
subst 10066 10005 10001 10018 10083
s 10000
= 1 10065
+ 10000 0
s 10087
+ 10064 0
s 10089
= 10090 193
add0 10000
law 10092
refl 10088
law 10094
subst 10091 10087 10000 10093 10095
addS 10000 0
law 10097
subst 10066 10088 10085 10096 10098
refl 10063
law 10100
subst 10086 10063 10085 10099 10101
= 9844 193
= 9843 42
refl 9851
law 10105
subst 10104 9850 9999 10056 10106
refl 9965
law 10108
subst 10103 9851 10000 10107 10109
subst 9995 10085 10063 10102 10110
subst 9995 10063 10001 10084 10111
subst 9995 10001 9991 10062 10112
mp 9994 9998 10113
mp 9978 9993 10114
+ 9617 395
+ 10116 1
= 10117 9919
imp 10118 89
all 10119
imp 10120 89
= 9970 10116
imp 10122 89
all 10123
imp 10124 89
+ 9929 309
= 9984 10126
imp 10127 89
all 10128
imp 10129 89
+ 10126 1
= 10131 5
imp 10132 89
all 10133
imp 10134 89
imp 10135 9988
imp 10130 10136
+ 9949 420
+ 10138 1
= 10139 17
imp 10140 89
all 10141
imp 10142 89
= 10139 5
imp 10144 89
all 10145
imp 10146 89
imp 108 10147
imp 10143 10148
all 10149
+ 9850 252
spec 125 9991 2738
spec 10150 10151 10152
spec 10137 9964 10153
= 9618 9617
imp 10155 89
all 10156
imp 10157 89
+ 9929 1
= 10159 9929
imp 10160 89
all 10161
imp 10162 89
+ 9929 5
= 9984 10164
imp 10165 89
all 10166
imp 10167 89
imp 4633 10168
imp 10163 10169
+ 9949 1
= 10171 9949
imp 10172 89
all 10173
imp 10174 89
+ 9949 17
+ 10176 1
+ 9949 5
= 10177 10178
imp 10179 89
all 10180
imp 10181 89
imp 108 10182
imp 10175 10183
all 10184
* 511 127
+ 10186 1
= 10187 112
imp 10188 89
all 10189
imp 10190 89
+ 10186 17
+ 10192 1
= 10193 135
imp 10194 89
all 10195
imp 10196 89
imp 108 10197
imp 10191 10198
all 10199
all 10200
spec 144 9850 2738
spec 10201 9850 10202
spec 10185 6 10203
spec 10170 252 10204
spec 92 9850 2738
mp 10158 10205 10206
mp 399 10207 2738
mp 10125 10154 10208
= 10151 9964
= 10116 1
imp 10211 10135
spec 110 10151 2738
spec 10212 9964 10213
+ 9999 252
= 1 9919
= 9919 1
* 252 304
* 395 10004
= 10219 1
+ 252 9999
+ 395 1
+ 1 395
= 10222 10223
spec 15 252 2738
spec 10224 9999 10225
* 252 51
+ 10227 9850
* 395 51
+ 10229 9617
= 10230 1
+ 252 9850
+ 395 9617
= 10233 10222
refl 10232
law 10235
subst 10234 9850 9999 10056 10236
+ 1 9617
= 10230 10238
spec 53 252 2738
refl 10228
law 10241
subst 10239 10227 252 10240 10242
subst 10231 10232 10221 10237 10243
* 395 304
+ 10229 10052
= 10245 10246
* 309 8
* 309 1
+ 3080 10249
= 10248 10250
all 10251
spec 74 252 2738
spec 10252 51 10253
spec 10247 1 10254
subst 10220 10228 10221 10244 10255
subst 10220 10221 10215 10226 10256
= 9919 10052
= 6 1
+ 1 51
spec 15 1 2738
spec 14 51 10261
= 1 10023
= 10023 1
s 5874
= 10031 193
add0 1
law 10267
refl 10265
law 10269
subst 10266 5874 1 10268 10270
addS 1 0
law 10272
subst 10264 10265 193 10271 10273
refl 10260
law 10275
subst 10263 10260 193 10274 10276
subst 10259 10260 304 10262 10277
refl 9964
law 10279
subst 10258 193 304 10278 10280
subst 10217 10218 10215 10257 10281
subst 10216 9964 10215 10282 10280
= 10116 10223
refl 10151
law 10285
subst 10284 9850 9999 10056 10286
subst 10211 10215 9964 10283 10287
mp 10210 10214 10288
mp 10121 10209 10289
mp 9974 10115 10290
mp 9928 9968 10291
= 10222 395
imp 10293 89
all 10294
imp 10295 89
+ 309 1
= 10297 309
imp 10298 89
all 10299
imp 10300 89
= 9938 3080
imp 10302 89
all 10303
imp 10304 89
imp 186 10305
imp 10301 10306
+ 400 1
= 10308 400
imp 10309 89
all 10310
imp 10311 89
* 400 5
= 3222 10313
imp 10314 89
all 10315
imp 10316 89
imp 108 10317
imp 10312 10318
all 10319
+ 511 1
= 10321 112
imp 10322 89
all 10323
imp 10324 89
= 9661 148
imp 10326 89
all 10327
imp 10328 89
imp 108 10329
imp 10325 10330
all 10331
all 10332
spec 157 252 2738
spec 10333 252 10334
spec 10320 193 10335
spec 10307 127 10336
spec 92 252 2738
mp 10296 10337 10338
mp 1438 10339 2738
mp 9924 10292 10340
mp 9849 2738 10341
+ 9830 9843
= 10343 1
* 252 147
+ 10345 5
+ 1563 5
* 395 10347
+ 10348 17
= 10349 1
+ 10052 17
= 10349 10351
refl 10346
law 10353
subst 10352 147 112 2738 10354
subst 10350 10347 395 2738 10355
* 127 252
* 17 10357
+ 5 10358
+ 9999 10359
= 1 10349
+ 9999 10358
+ 10362 5
* 252 395
* 112 10364
+ 691 10365
+ 10366 17
= 10367 1
+ 10358 5
+ 9999 10369
+ 10365 17
+ 691 10371
= 10372 10007
+ 10365 1
+ 1 10365
= 10374 10375
spec 15 10358 2738
spec 10376 5 10377
refl 10370
law 10379
subst 10373 10369 10359 10378 10380
+ 10366 1
+ 691 10374
= 10382 10383
spec 10079 10358 10080
spec 10384 5 10385
subst 10368 10370 10360 10381 10386
= 10349 42
= 10348 1
* 17 127
+ 1 10390
* 252 10391
+ 5 1219
* 395 10393
= 10394 1
* 252 10390
+ 9850 10396
* 395 1219
+ 9617 10398
= 10399 1
+ 9999 10396
+ 691 10398
= 10402 10007
= 10398 1
* 17 2250
* 112 2312
= 10406 882
spec 10054 127 10055
refl 10405
law 10409
subst 10407 2250 10357 10408 10410
* 17 252
* 10412 127
* 112 395
* 10414 1
* 112 10052
= 10415 10416
* 1439 1
* 127 59
= 10418 10419
all 10420
spec 86 17 2738
spec 10421 252 10422
spec 10417 127 10423
* 8250 127
* 395 112
* 10426 252
= 10427 9999
spec 10054 17 10055
refl 10425
law 10430
subst 10428 8250 10412 10429 10431
= 1 10427
* 10426 1
* 395 882
= 10434 10435
* 3080 1
* 309 59
= 10437 10438
all 10439
spec 86 252 2738
spec 10440 17 10441
spec 10436 127 10442
subst 10433 10425 10396 10443 10431
subst 10404 10425 10413 10432 10444
subst 10404 10413 10405 10424 10445
subst 10404 10405 10358 10411 10446
refl 10401
law 10448
subst 10403 10396 10358 10447 10449
+ 1 10398
= 10399 10451
refl 10397
law 10453
subst 10452 9850 9999 10056 10454
subst 10400 10401 10362 10450 10455
* 395 8
+ 9617 10052
= 10457 10458
spec 10252 1 10253
spec 10459 10390 10460
subst 10395 10397 10362 10456 10461
= 10348 10052
= 10347 1
+ 10390 1
+ 1219 1
+ 1 1219
= 10466 10467
spec 15 10390 2738
spec 10468 1 10469
= 10347 13
= 9850 9999
spec 66 127 2738
spec 10472 17 10473
refl 147
law 10475
subst 10471 146 10390 10474 10476
subst 10464 10465 10391 10470 10477
refl 10345
law 10479
subst 10463 147 10391 10478 10480
subst 10389 10392 10362 10462 10481
subst 10388 10345 10362 10482 10354
subst 10350 10363 10360 10387 10483
subst 10361 10346 10360 10484 10354
+ 10358 10000
+ 10365 10064
= 10487 1
+ 10365 10007
= 10489 10383
* 395 309
* 127 10491
+ 10492 8
+ 10492 1
+ 5 10494
= 10493 10495
all 10496
spec 34 10358 2738
spec 10497 9999 10498
spec 10490 5 10499
subst 10488 10370 10360 10381 10500
+ 10358 9851
+ 10365 9843
= 10503 10374
refl 10502
law 10505
subst 10504 9851 10000 10107 10506
+ 1 9843
= 10343 10508
= 9830 1
* 10357 17
* 10364 112
= 10512 1
* 127 10412
* 252 10414
= 10515 1
* 10390 252
* 1219 1
* 112 9850
= 10518 10519
spec 10421 127 10422
spec 10520 252 10521
* 146 252
* 1563 395
= 10524 10053
refl 10523
law 10526
subst 10525 146 10390 10474 10527
= 1 10524
* 1563 1
* 252 882
= 10530 10531
* 9617 1
* 395 59
= 10533 10534
all 10535
spec 86 127 2738
spec 10536 17 10537
spec 10532 252 10538
subst 10529 10523 10514 10539 10527
subst 10516 10523 10517 10528 10540
subst 10516 10517 10358 10522 10541
* 127 8250
* 252 10426
= 10544 9850
refl 10543
law 10546
subst 10545 8250 10412 10429 10547
* 10364 1
* 252 10052
= 10549 10550
spec 10536 252 10537
spec 10551 17 10552
subst 10513 10543 10514 10548 10553
subst 10513 10514 10358 10542 10554
= 9830 798
refl 9790
law 10557
subst 10556 2250 10357 10408 10558
subst 10510 10511 10358 10555 10559
refl 9852
law 10561
subst 10509 9790 10358 10560 10562
subst 10344 10502 10486 10507 10563
subst 10344 10486 10360 10501 10564
subst 10344 10360 10346 10485 10565
subst 10344 10346 395 10356 10566
mp 9853 10342 10567
intro 10568
mp 9856 9918 10569
intro 10570
mp 9803 2738 2738
intro 10572
intro 10573
mp 9805 2738 10574
intro 10575
dne 10576
mp 9803 10571 10577
intro 10578
mp 1438 2738 2738
intro 10580
intro 10581
mp 9805 2738 10582
intro 10583
dne 10584
mp 1438 10579 10585
intro 10586
mp 9806 10587 2738
mp 9842 2738 10588
intro 10589
gen 10590
mp 9808 9819 10591
intro 10592
dne 10593
intro 10594
mp 2222 2738 2738
intro 10596
intro 10597
mp 2224 2738 10598
intro 10599
dne 10600
mp 2222 10595 10601
intro 10602
mp 2224 2738 10582
intro 10604
dne 10605
mp 1438 10603 10606
intro 10607
mp 2225 10608 2738
mp 9802 2738 10609
intro 10610
gen 10611
mp 2227 9779 10612
intro 10613
dne 10614
intro 10615
intro 10616
intro 10617
intro 10618
gen 10619
gen 10620
gen 10621
gen 10622
gen 10623
mp 2276 9772 10624
intro 10625
imp 6120 89
all 10627
spec 3097 17 3098
= 9566 400
imp 10630 89
imp 6183 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 1647 10636
imp 10637 89
imp 2213 10638
imp 10639 89
imp 10640 89
all 10641
imp 2419 89
all 10643
imp 10644 89
spec 1385 395 2738
spec 10645 112 10646
imp 6849 89
all 10648
imp 393 1387
= 1408 127
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 292 10655
imp 10656 89
imp 387 10657
imp 10658 89
imp 10650 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
spec 1423 5 2738
spec 10664 216 10665
= 64 0
refl 2012
law 10668
subst 2161 2012 0 2738 10669
spec 49 1 2738
subst 10667 0 2012 10670 10671
= 127 3115
imp 1667 10673
* 2154 5
= 127 10675
imp 505 10676
= 127 2160
imp 191 10678
imp 393 10679
imp 3386 10680
imp 3118 10681
= 127 2012
imp 721 10683
imp 393 10684
imp 3386 10685
imp 3118 10686
= 127 2154
imp 191 10688
imp 2166 10689
imp 3386 10690
imp 3118 10691
= 127 1669
imp 721 10693
imp 2166 10694
imp 3386 10695
imp 3118 10696
imp 10697 89
imp 10692 10698
imp 10699 89
imp 10700 89
imp 10687 10701
imp 10702 89
imp 10703 89
imp 10682 10704
imp 10705 89
imp 10706 89
imp 10677 10707
imp 10708 89
imp 10709 89
imp 10674 10710
imp 2050 505
* 309 112
+ 10713 1
= 10714 1669
imp 10715 89
imp 2060 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 2056 10721
imp 10722 89
imp 10712 10723
imp 10724 89
= 2091 0
imp 10726 89
imp 2060 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 2056 10732
imp 10733 89
imp 2089 10734
imp 10735 89
imp 1667 2754
imp 3118 2759
imp 2159 10738
imp 3118 2763
imp 2159 10740
imp 3118 2767
imp 2159 10742
imp 3118 2771
imp 2159 10744
imp 10745 89
imp 10743 10746
imp 10747 89
imp 10748 89
imp 10741 10749
imp 10750 89
imp 10751 89
imp 10739 10752
imp 10753 89
imp 10754 89
imp 10737 10755
imp 10756 89
imp 10757 89
imp 3385 10758
imp 10759 89
imp 4787 10760
imp 6864 10761
imp 3672 10762
imp 3205 10763
imp 3219 10764
imp 6349 10765
imp 3269 10766
imp 2952 2051
* 511 395
+ 10769 1
= 10770 0
imp 10771 89
imp 3314 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 3310 10777
imp 10778 89
imp 10768 10779
imp 10780 89
* 2160 112
= 1 10782
imp 2074 10783
imp 1667 2813
imp 2159 10785
imp 2158 10786
imp 1667 2817
imp 2159 10788
imp 2158 10789
imp 3391 2162
imp 2159 10791
imp 2158 10792
imp 3391 2168
imp 2159 10794
imp 2158 10795
imp 10796 89
imp 10793 10797
imp 10798 89
imp 10799 89
imp 10790 10800
imp 10801 89
imp 10802 89
imp 10787 10803
imp 10804 89
imp 10805 89
imp 10784 10806
imp 10807 89
imp 10808 89
imp 2808 10809
imp 10810 89
imp 3381 10811
imp 2138 10812
imp 6280 10813
imp 3355 10814
imp 3341 10815
imp 10781 10816
imp 3305 10817
all 10818
imp 3462 2050
* 1669 309
+ 10821 1
= 10822 0
imp 10823 89
imp 3471 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 3467 10829
imp 10830 89
imp 10820 10831
imp 10832 89
imp 2050 2861
imp 3703 3541
imp 3703 3543
imp 3703 3545
imp 3703 3548
imp 10838 89
imp 10837 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
imp 10844 89
imp 10835 10845
imp 10846 89
imp 10847 89
imp 3540 10848
imp 10849 89
imp 10850 89
imp 10834 10851
imp 10852 89
imp 3538 10853
imp 3525 10854
imp 3981 10855
imp 3512 10856
imp 3498 10857
imp 10833 10858
imp 3461 10859
all 10860
all 10861
imp 3609 2908
* 2154 400
+ 10864 1
= 10865 0
imp 10866 89
imp 3618 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 3614 10872
imp 10873 89
imp 10863 10874
imp 10875 89
imp 3609 1667
* 2154 127
+ 10878 1
= 10879 2160
imp 10880 89
imp 3618 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 3614 10886
imp 10887 89
imp 10877 10888
imp 10889 89
= 17 309
imp 1478 10891
= 2109 400
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 2108 10897
imp 10898 89
imp 1483 10899
imp 10900 89
imp 10892 10901
imp 10902 89
imp 2908 2914
imp 3844 3704
imp 3844 3706
imp 3844 3709
imp 3844 3712
imp 10908 89
imp 10907 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
imp 10914 89
imp 10905 10915
imp 10916 89
imp 10917 89
imp 3702 10918
imp 10919 89
imp 10920 89
imp 10904 10921
imp 10922 89
imp 2150 10923
imp 3685 10924
imp 10903 10925
imp 10890 10926
imp 3645 10927
imp 10876 10928
imp 3608 10929
all 10930
all 10931
all 10932
imp 3774 2952
* 2012 511
+ 10935 1
= 10936 0
imp 10937 89
imp 3783 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 3779 10943
imp 10944 89
imp 10934 10945
imp 10946 89
imp 3774 2074
* 2012 252
+ 10949 1
= 10950 2457
imp 10951 89
imp 3783 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 3779 10957
imp 10958 89
imp 10948 10959
imp 10960 89
= 17 400
imp 1478 10962
= 2109 511
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 2108 10968
imp 10969 89
imp 1483 10970
imp 10971 89
imp 10963 10972
imp 10973 89
imp 2952 3839
imp 2074 3842
imp 2952 89
imp 10977 2962
imp 2159 3848
imp 10977 10979
imp 2159 3851
imp 10977 10981
imp 2159 3854
imp 10977 10983
imp 10984 89
imp 10982 10985
imp 10986 89
imp 10987 89
imp 10980 10988
imp 10989 89
imp 10990 89
imp 10978 10991
imp 10992 89
imp 10993 89
imp 10976 10994
imp 10995 89
imp 10996 89
imp 10975 10997
imp 10998 89
imp 2150 10999
imp 2138 11000
imp 10974 11001
imp 3824 11002
imp 10961 11003
imp 10947 11004
imp 3773 11005
all 11006
all 11007
all 11008
all 11009
imp 3918 2051
* 2160 395
+ 11012 1
= 11013 0
imp 11014 89
imp 3927 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 3923 11020
imp 11021 89
imp 11011 11022
imp 11023 89
imp 2051 3983
imp 2158 3992
imp 2158 3996
imp 2158 3999
imp 2158 4002
imp 11029 89
imp 11028 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 89
imp 11026 11036
imp 11037 89
imp 11038 89
imp 3987 11039
imp 11040 89
imp 11041 89
imp 11025 11042
imp 11043 89
imp 2150 11044
imp 2138 11045
imp 2120 11046
imp 3968 11047
imp 3954 11048
imp 11024 11049
imp 3917 11050
all 11051
all 11052
all 11053
all 11054
all 11055
= 2021 4040
imp 11057 89
all 11058
imp 11059 89
+ 4045 511
= 17 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11060 11066
imp 11067 89
imp 11068 89
imp 4036 11069
imp 11070 89
imp 11071 89
imp 232 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
= 2077 2916
imp 11081 89
imp 2060 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 2056 11087
imp 11088 89
imp 2075 11089
imp 11090 89
= 2091 2866
imp 11092 89
imp 2060 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 2056 11098
imp 11099 89
imp 2089 11100
imp 11101 89
imp 11102 4156
imp 11091 11103
imp 2073 11104
imp 11080 11105
all 11106
all 11107
all 11108
all 11109
all 11110
all 11111
imp 2049 4265
all 11113
all 11114
all 11115
all 11116
all 11117
all 11118
all 11119
spec 11120 309 2738
spec 11112 395 11121
spec 11056 112 11122
spec 11010 17 11123
spec 10933 252 11124
spec 10862 5 11125
spec 10819 1 11126
spec 10767 127 11127
mp 2049 11128 2738
mp 10736 11129 2738
mp 10725 11130 2738
mp 6172 11131 2738
mp 6864 11132 2738
mp 6849 11133 2738
mp 8172 11134 2738
mp 10674 2738 2738
intro 11136
intro 11137
mp 10711 11135 11138
intro 11139
dne 11140
+ 10313 1
= 11142 0
imp 11143 89
imp 3192 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 3188 11149
imp 11150 89
imp 2909 11151
imp 11152 89
imp 11153 191
spec 2010 395 2738
spec 11154 112 11155
mp 10736 11156 2738
mp 1667 11141 11157
subst 4443 3115 0 10672 11158
mp 2074 2738 11159
intro 11160
gen 11161
mp 10649 10666 11162
intro 11163
dne 11164
mp 1667 2738 11165
intro 11166
gen 11167
mp 10649 10666 11168
intro 11169
dne 11170
mp 505 2738 11171
intro 11172
gen 11173
mp 10642 10647 11174
intro 11175
dne 11176
mp 393 2738 11177
intro 11178
gen 11179
mp 10628 10629 11180
intro 11181
dne 11182
intro 11183
intro 11184
intro 11185
gen 11186
gen 11187
gen 11188
gen 11189
mp 1979 6029 11190
intro 11191
intro 11192
gen 11193
gen 11194
gen 11195
gen 11196
gen 11197
gen 11198
mp 2220 10626 11199
intro 11200
+ 6580 1
= 11202 0
imp 11203 89
imp 1000 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 387 11209
imp 11210 89
imp 6497 11211
imp 11212 89
= 1813 0
imp 11214 89
imp 1360 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 499 11220
imp 11221 89
imp 1982 11222
imp 11223 89
imp 11224 104
imp 6108 11225
= 147 0
imp 11227 89
imp 1438 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 945 11233
imp 11234 89
imp 2221 11235
imp 11236 89
imp 6120 104
imp 11237 11238
all 11239
all 11226
all 11241
spec 1996 0 2738
spec 11242 5 11243
spec 11240 1 11244
spec 11226 0 11245
mp 2008 11246 2738
imp 6578 89
imp 387 11248
imp 11249 89
spec 11207 0 2738
mp 6578 6575 6592
intro 11252
mp 11250 11251 11253
intro 11254
intro 11255
mp 11210 6574 11256
intro 11257
mp 11213 11247 11258
intro 11259
gen 11260
gen 11261
mp 2011 11201 11262
intro 11263
mp 1369 2738 2738
intro 11265
intro 11266
mp 1371 2738 11267
intro 11268
dne 11269
= 0 17
imp 11271 89
= 2 112
imp 11273 89
all 11274
imp 11275 89
spec 5062 17 5063
spec 97 17 2738
mp 11276 11277 11278
subst 191 0 17 2738 5068
mp 505 2738 11280
intro 11281
mp 11272 11279 11282
mp 499 11270 11283
mp 945 9778 5072
imp 4680 187
+ 1429 5
= 11287 252
imp 11288 89
imp 1069 11289
imp 11290 89
= 330 395
imp 11292 89
all 11293
imp 11294 89
+ 2250 17
= 11296 395
imp 11297 89
imp 11295 11298
imp 11299 89
+ 1563 1
= 11301 395
imp 11302 89
imp 6183 11303
imp 11304 89
imp 4714 1447
imp 11306 89
imp 11305 11307
imp 11300 11308
= 563 309
imp 11310 89
all 11311
imp 11312 89
+ 2312 112
= 11314 309
imp 11315 89
imp 11313 11316
imp 11317 89
= 9618 309
imp 11319 89
imp 2311 11320
imp 11321 89
= 252 5
imp 2559 89
imp 11323 11324
imp 11325 89
imp 11322 11326
imp 11318 11327
all 11328
= 330 400
imp 11330 89
all 11331
imp 11332 89
+ 2061 17
= 11334 400
imp 11335 89
imp 11333 11336
imp 11337 89
= 3081 400
imp 11339 89
imp 2060 11340
imp 11341 89
imp 6802 1447
imp 11343 89
imp 11342 11344
imp 11338 11345
all 11346
all 11347
= 330 511
imp 11349 89
all 11350
imp 11351 89
= 10176 511
imp 11353 89
imp 11352 11354
imp 11355 89
= 11142 511
imp 11357 89
imp 3192 11358
imp 11359 89
imp 11360 1449
imp 11356 11361
all 11362
all 11363
all 11364
= 1430 1669
imp 11366 89
imp 1428 11367
imp 11368 89
= 1440 1669
imp 11370 89
imp 1438 11371
imp 11372 89
imp 11373 1449
imp 11369 11374
all 11375
all 11376
all 11377
all 11378
spec 1456 252 2738
spec 11379 127 11380
spec 11365 112 11381
spec 11348 5 11382
spec 11329 17 11383
spec 11309 1 11384
mp 11291 11385 2738
mp 2225 11386 2738
mp 4680 2738 2738
intro 11388
intro 11389
mp 11286 11387 11390
intro 11391
dne 11392
intro 11393
mp 2222 11394 10601
intro 11395
mp 1438 11396 10606
intro 11397
mp 2225 11398 2738
mp 4680 2738 11399
intro 11400
gen 11401
mp 2227 11285 11402
intro 11403
dne 11404
intro 11405
mp 1362 2738 2738
intro 11407
intro 11408
mp 1364 2738 11409
intro 11410
dne 11411
mp 1362 11406 11412
intro 11413
mp 1360 2738 2738
intro 11415
intro 11416
mp 1364 2738 11417
intro 11418
dne 11419
mp 1360 11414 11420
intro 11421
mp 1365 11422 2738
mp 37 2738 11423
intro 11424
gen 11425
mp 1367 11284 11426
intro 11427
dne 11428
mp 104 2738 11429
intro 11430
mp 1982 2738 2738
intro 11432
intro 11433
mp 1990 2738 11434
intro 11435
dne 11436
mp 505 11437 2738
subst 1950 1 0 11438 6463
mp 506 2738 2738
intro 11440
intro 11441
mp 1371 2738 11442
intro 11443
dne 11444
mp 505 11445 2738
subst 1446 0 1 11439 11446
mp 104 2738 11447
intro 11448
mp 3386 11431 11449
intro 11450
dne 11451
intro 11452
intro 11453
gen 11454
gen 11455
gen 11456
gen 11457
mp 1997 11264 11458
intro 11459
imp 1911 89
all 11461
imp 11462 89
spec 1336 216 2738
spec 11463 1 11464
spec 6068 1 6069
= 1343 252
imp 11467 89
imp 1000 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 387 11473
imp 11474 89
imp 394 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
spec 1385 17 2738
spec 11480 1 11481
= 0 51
imp 308 5060
spec 189 0 2738
spec 11484 51 11485
mp 5556 11486 5867
= 2332 6038
imp 11488 89
all 11489
imp 11490 89
+ 6043 395
= 17 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
imp 11499 89
imp 6036 11500
imp 11501 89
imp 11502 89
imp 232 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
= 2360 395
imp 11512 89
imp 1438 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 945 11518
imp 11519 89
imp 1668 11520
imp 11521 89
imp 6849 721
imp 11522 11523
imp 11511 11524
= 169 1669
imp 11526 89
all 11527
imp 11528 89
imp 11529 1876
all 11530
all 11531
* 2277 5
s 11533
= 4370 11534
imp 11535 89
all 11536
imp 11537 89
* 1 11534
+ 11539 309
= 17 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11538 11545
imp 11546 89
imp 11547 89
imp 11532 11548
imp 11549 89
imp 11550 89
imp 232 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
= 8251 309
imp 11560 89
imp 6183 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 1647 11566
imp 11567 89
imp 8249 11568
imp 11569 89
imp 11570 1963
imp 11559 11571
all 11572
imp 2631 1963
imp 2620 11574
all 11575
all 11576
imp 1855 1667
= 8 395
imp 11579 89
all 11580
imp 11581 89
= 2332 1861
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11582 11587
imp 11588 89
imp 11589 89
imp 6063 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 1647 11595
imp 1860 11596
imp 11597 89
imp 6179 11598
imp 11599 89
imp 11600 89
imp 11578 11601
imp 11602 89
= 8 309
imp 11604 89
all 11605
imp 11606 89
= 4370 1861
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11607 11612
imp 11613 89
imp 11614 89
imp 1890 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 2307 11620
imp 1860 11621
imp 11622 89
imp 2804 11623
imp 11624 89
imp 11625 89
imp 1856 11626
imp 11627 89
imp 3065 1963
imp 1938 11629
all 11630
all 11631
all 11632
imp 11628 11633
imp 2158 11634
spec 1971 127 2738
spec 11635 112 11636
mp 2159 11637 2738
mp 11603 11638 2738
spec 11577 17 11639
spec 11573 5 11640
spec 11525 1 11641
mp 1938 11642 2738
mp 1949 11643 2738
mp 1962 11644 2738
imp 6849 191
imp 11522 11646
imp 11511 11647
imp 11570 1973
imp 11559 11649
all 11650
imp 2631 1973
imp 2620 11652
all 11653
all 11654
imp 3065 1973
imp 1938 11656
all 11657
all 11658
all 11659
spec 11660 112 2738
spec 11655 17 11661
spec 11651 5 11662
spec 11648 1 11663
mp 1938 11664 2738
mp 1949 11665 2738
mp 1962 11666 2738
subst 1950 1 0 11667 6463
subst 2723 1 51 11645 11668
mp 11483 11487 11669
mp 89 2738 11670
intro 11671
gen 11672
mp 3102 3104 11673
intro 11674
dne 11675
mp 89 2738 11676
intro 11677
gen 11678
mp 4676 11482 11679
intro 11680
dne 11681
mp 89 2738 11682
intro 11683
gen 11684
mp 6067 11466 11685
intro 11686
dne 11687
mp 89 2738 11688
intro 11689
gen 11690
mp 11462 11465 11691
intro 11692
dne 11693
intro 11694
dne 11695
intro 11696
gen 11697
mp 1981 11460 11698
intro 11699
spec 1501 1 2738
imp 451 1446
imp 121 11702
spec 214 5 2738
spec 11703 51 11704
imp 303 89
imp 1253 89
imp 11707 1296
spec 490 51 2738
spec 11708 5 11709
= 1717 252
imp 11711 89
all 11712
imp 11713 89
spec 181 127 2738
* 112 216
+ 11716 1
= 11717 252
imp 11718 89
all 11719
imp 11720 89
= 1717 11716
imp 11722 89
all 11723
imp 11724 89
* 127 216
= 2332 11726
imp 11727 89
all 11728
imp 11729 89
+ 11726 1
= 11731 5
imp 11732 89
all 11733
imp 11734 89
imp 11735 4907
imp 11730 11736
= 4370 17
imp 11738 89
all 11739
imp 11740 89
= 4370 5
imp 11742 89
all 11743
imp 11744 89
imp 108 11745
imp 11741 11746
all 11747
* 17 216
spec 125 420 2738
spec 11748 11749 11750
spec 11737 127 11751
= 4716 1
+ 17 17
= 1 11716
= 11716 1
+ 51 51
* 17 11757
* 112 11757
= 11759 1
* 17 51
+ 11761 11761
* 112 51
+ 11763 11763
= 11764 1
+ 17 11761
+ 112 11763
= 11767 113
spec 53 17 2738
refl 11766
law 11770
subst 11768 11761 17 11769 11771
+ 1 11763
= 11764 11773
refl 11762
law 11775
subst 11774 11761 17 11769 11776
subst 11765 11766 11754 11772 11777
* 112 304
+ 11763 882
= 11779 11780
* 127 8
+ 1439 6538
= 11782 11783
all 11784
spec 74 17 2738
spec 11785 51 11786
spec 11781 51 11787
subst 11760 11762 11754 11778 11788
= 11716 882
= 1 11757
= 11757 1
+ 51 0
s 11793
= 11794 193
add0 51
law 11796
refl 11794
law 11798
subst 11795 11793 51 11797 11799
addS 51 0
law 11801
subst 11792 11794 216 11800 11802
refl 11757
law 11804
subst 11791 11757 216 11803 11805
refl 11749
law 11807
subst 11790 216 11757 11806 11808
subst 11756 11758 11754 11789 11809
subst 11755 11749 11754 11810 11808
* 11757 17
* 11757 112
= 11813 1
+ 5028 5028
+ 4938 4938
= 11816 1
+ 17 5028
+ 112 4938
= 11819 113
refl 11818
law 11821
subst 11820 5028 17 3111 11822
+ 1 4938
= 11816 11824
refl 11815
law 11826
subst 11825 5028 17 3111 11827
subst 11817 11818 11754 11823 11828
* 11757 1
+ 55 55
= 11830 11831
* 10004 1
+ 55 59
= 11833 11834
all 11835
spec 80 51 2738
spec 11836 51 11837
spec 11832 17 11838
subst 11814 11815 11754 11829 11839
= 4716 798
refl 4721
law 11842
subst 11841 216 11757 11806 11843
subst 11753 11812 11754 11840 11844
subst 11753 11754 11749 11811 11845
= 1 4716
subst 11847 4721 11754 11845 11843
subst 11756 11754 4721 11848 11810
= 169 2277
imp 11850 89
all 11851
imp 11852 89
imp 11853 1876
all 11854
all 11855
* 252 216
s 11857
+ 11858 1
s 748
* 11860 5
s 11861
= 11859 11862
imp 11863 89
all 11864
imp 11865 89
* 1 11862
+ 11867 11857
= 17 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11866 11873
imp 11874 89
imp 11875 89
imp 11856 11876
imp 11877 89
imp 11878 89
imp 232 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
= 563 420
imp 11888 89
all 11889
imp 11890 89
imp 1855 2074
= 330 11534
imp 11893 89
all 11894
imp 11895 89
+ 11539 112
= 17 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11896 11902
imp 11903 89
imp 11904 89
imp 11532 11905
imp 11906 89
imp 11907 89
imp 232 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 11615
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 2307 11921
imp 1860 11922
imp 11923 89
imp 2303 11924
imp 11925 89
imp 11926 89
imp 11892 11927
imp 11928 89
= 1717 531
imp 11930 89
all 11931
imp 11932 89
= 169 2020
imp 11934 89
all 11935
imp 11936 89
imp 11937 1876
all 11938
all 11939
s 4369
* 11941 5
s 11942
= 330 11943
imp 11944 89
all 11945
imp 11946 89
* 1 11943
+ 11948 112
= 17 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11947 11954
imp 11955 89
imp 11956 89
imp 11940 11957
imp 11958 89
imp 11959 89
imp 232 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 4907
imp 11933 11969
imp 11929 11970
imp 1860 11971
imp 1855 2051
= 330 2334
imp 11974 89
all 11975
imp 11976 89
+ 2339 112
= 17 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11977 11983
imp 11984 89
imp 11985 89
imp 2331 11986
imp 11987 89
imp 11988 89
imp 232 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
= 8 400
imp 11998 89
all 11999
imp 12000 89
= 2278 1861
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 12001 12006
imp 12007 89
imp 12008 89
imp 11997 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 2056 12014
imp 1860 12015
imp 12016 89
imp 2052 12017
imp 12018 89
imp 12019 89
imp 11973 12020
imp 12021 89
imp 1890 11745
imp 4903 12023
imp 12022 12024
imp 1860 12025
all 12026
imp 1855 505
imp 2908 505
imp 1914 1701
imp 12030 89
imp 12031 89
imp 232 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
= 8 511
imp 12041 89
all 12042
imp 12043 89
= 2021 1861
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12044 12049
imp 12050 89
imp 12051 89
imp 12040 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 3188 12057
imp 1860 12058
imp 12059 89
imp 12029 12060
imp 12061 89
imp 12062 89
imp 12028 12063
imp 12064 89
= 2278 5
imp 12066 89
all 12067
imp 12068 89
imp 1890 12069
imp 1742 12070
imp 12065 12071
imp 1860 12072
all 12073
all 12074
= 1717 1861
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
imp 1716 12080
imp 12081 89
imp 12082 89
imp 12040 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 945 12088
imp 1860 12089
imp 12090 89
imp 1668 12091
imp 12092 89
imp 12093 89
imp 12028 12094
imp 12095 89
imp 1890 1746
imp 1742 12097
imp 12096 12098
imp 1860 12099
all 12100
all 12101
all 12102
spec 1770 216 2738
spec 12103 127 12104
spec 12075 112 12105
spec 12027 329 12106
spec 11972 11749 12107
mp 1860 12108 5052
mp 11603 12109 2738
spec 92 329 2738
mp 11891 12110 12111
s 11716
+ 12113 1
= 12114 11943
imp 12115 89
all 12116
imp 12117 89
+ 11948 11716
= 17 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
imp 12126 89
imp 11940 12127
imp 12128 89
imp 12129 89
imp 232 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 6063 12138
imp 752 1876
all 12140
all 12141
= 12114 758
imp 12143 89
all 12144
imp 12145 89
+ 763 11716
= 17 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 89
imp 12142 12155
imp 12156 89
imp 12157 89
imp 232 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 1890 12166
all 12167
spec 1248 216 2738
spec 12168 112 12169
spec 12139 17 12170
mp 1938 12171 2738
mp 11887 12112 12172
subst 4907 11749 4721 11849 12173
subst 4907 4721 11749 11846 12174
mp 11725 11752 12175
imp 303 11721
imp 11721 303
imp 12178 89
imp 12177 12179
= 1440 395
imp 12181 89
all 12182
imp 12183 89
imp 451 12184
imp 12184 451
imp 12186 89
imp 12185 12187
imp 12188 89
imp 11522 12189
imp 945 12190
= 9566 309
imp 12192 89
all 12193
imp 12194 89
imp 204 12195
imp 12195 204
imp 12197 89
imp 12196 12198
imp 12199 89
imp 11570 12200
imp 1647 12201
all 12202
all 5384
imp 12204 89
imp 204 12205
imp 12205 204
imp 12207 89
imp 12206 12208
imp 12209 89
imp 2631 12210
imp 499 12211
all 12212
all 12213
spec 1827 127 2738
spec 12214 17 12215
spec 12203 5 12216
spec 12191 216 12217
imp 6063 308
spec 9738 112 9741
spec 12219 17 12220
mp 1938 12221 2738
mp 499 12218 12222
mp 1949 12223 2738
mp 12177 2738 2738
intro 12225
intro 12226
mp 12180 12224 12227
intro 12228
dne 12229
mp 303 12230 2738
mp 11721 12176 12231
mp 11714 11715 12232
intro 12233
mp 11706 11710 12234
mp 296 11705 12235
+ 11763 1
= 12237 252
imp 12238 89
all 12239
imp 12240 89
imp 387 12241
imp 12241 387
imp 12243 89
imp 12242 12244
spec 12191 51 12217
mp 499 12246 12222
mp 1949 12247 2738
mp 12243 2738 2738
intro 12249
intro 12250
mp 12245 12248 12251
intro 12252
dne 12253
= 113 252
imp 12255 89
all 12256
imp 12257 89
= 12237 112
imp 12259 89
all 12260
imp 12261 89
* 127 51
+ 12263 1
= 12264 127
imp 12265 89
all 12266
imp 12267 89
= 12264 5
imp 12269 89
all 12270
imp 12271 89
imp 1117 12272
imp 12268 12273
+ 10227 1
= 12275 17
imp 12276 89
all 12277
imp 12278 89
= 12275 5
imp 12280 89
all 12281
imp 12282 89
imp 108 12283
imp 12279 12284
all 12285
spec 125 11761 2738
spec 12286 17 12287
spec 12274 127 12288
= 11761 17
= 11763 1
imp 12291 12272
spec 110 11761 2738
spec 12292 17 12293
mp 12290 12294 11769
mp 12262 12289 12295
= 1661 252
imp 12297 89
all 12298
imp 12299 89
= 128 395
imp 12301 89
all 12302
imp 12303 89
= 10222 5
imp 12305 89
all 12306
imp 12307 89
imp 12308 1117
imp 12304 12309
= 1661 17
imp 12311 89
all 12312
imp 12313 89
imp 108 5020
imp 12314 12315
all 12316
spec 125 17 2738
spec 12317 127 12318
spec 12310 127 12319
imp 6063 11582
imp 12300 12321
imp 11929 12322
imp 2307 12323
= 25 395
imp 12325 89
all 12326
imp 12327 89
imp 1890 11607
imp 12328 12329
imp 12022 12330
imp 2056 12331
all 12332
imp 1890 12001
imp 956 12334
imp 12065 12335
imp 3188 12336
all 12337
all 12338
imp 1890 562
imp 956 12340
imp 12096 12341
imp 945 12342
all 12343
all 12344
all 12345
spec 1849 216 2738
spec 12346 127 12347
spec 12339 112 12348
spec 12333 112 12349
spec 12324 17 12350
= 0 127
imp 12352 89
= 2 252
imp 12354 89
all 12355
imp 12356 89
spec 5062 127 5063
spec 97 127 2738
mp 12357 12358 12359
subst 191 0 127 2738 5068
mp 2074 2738 12361
intro 12362
mp 12353 12360 12363
mp 1647 12351 12364
mp 11603 12365 2738
mp 5016 12366 5074
mp 1938 12367 2738
mp 12258 12320 12368
= 127 127
imp 4443 12308
spec 110 127 2738
spec 12371 127 12372
refl 127
law 12374
mp 12370 12373 12375
mp 12300 12369 12376
mp 12258 12296 12377
mp 12241 12254 12378
mp 387 12236 12379
subst 6097 5 51 12380 2738
mp 1500 11701 12381
intro 12382
intro 12383
intro 12384
gen 12385
gen 12386
gen 12387
intro 12388
intro 12389
gen 12390
gen 12391
mp 1972 11700 12392
intro 12393
imp 1665 89
= 217 395
imp 12396 89
all 12397
imp 12398 89
= 10222 51
imp 12400 89
all 12401
imp 12402 89
imp 12403 1667
* 5 2154
s 12405
+ 12406 1
= 12407 258
imp 12408 89
all 12409
imp 12410 89
+ 263 12405
= 127 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 251 12419
imp 6033 12420
all 12421
all 12422
imp 12423 6052
imp 12424 89
imp 12425 89
imp 232 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
= 2332 310
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 11582 12439
imp 12440 89
imp 12441 89
imp 12434 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 1647 12447
imp 12399 12448
imp 12449 89
imp 6179 12450
imp 12451 89
imp 12452 89
imp 12404 12453
imp 12454 89
= 113 127
imp 12456 89
all 12457
imp 12458 89
imp 510 1685
all 12460
all 12461
imp 12462 547
imp 12463 89
imp 12464 89
imp 232 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 1716
imp 12459 12474
imp 12455 12475
imp 1647 12476
imp 12399 12477
= 217 309
imp 12479 89
all 12480
imp 12481 89
= 10297 51
imp 12483 89
all 12484
imp 12485 89
imp 12486 2074
* 5 2012
s 12488
+ 12489 1
= 12490 258
imp 12491 89
all 12492
imp 12493 89
+ 263 12488
= 127 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12494 12500
imp 12501 89
imp 251 12502
imp 11529 12503
all 12504
all 12505
imp 12506 11905
imp 12507 89
imp 12508 89
imp 232 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
= 4370 401
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 11607 12522
imp 12523 89
imp 12524 89
imp 12517 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 2307 12530
imp 12482 12531
imp 12532 89
imp 2303 12533
imp 12534 89
imp 12535 89
imp 12487 12536
imp 12537 89
= 25 252
imp 12539 89
all 12540
imp 12541 89
imp 399 12420
all 12543
all 12544
imp 12545 436
imp 12546 89
imp 12547 89
imp 232 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 11582
imp 12542 12557
imp 12538 12558
imp 2307 12559
imp 12482 12560
all 12561
= 217 400
imp 12563 89
all 12564
imp 12565 89
= 10308 51
imp 12567 89
all 12568
imp 12569 89
imp 12570 505
* 5 2160
s 12572
+ 12573 1
= 12574 258
imp 12575 89
all 12576
imp 12577 89
+ 263 12572
= 127 12579
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 12578 12584
imp 12585 89
imp 251 12586
imp 1605 12587
all 12588
all 12589
imp 12590 1701
imp 12591 89
imp 12592 89
imp 232 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
= 2278 512
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12001 12606
imp 12607 89
imp 12608 89
imp 12601 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 2056 12614
imp 12566 12615
imp 12616 89
imp 10712 12617
imp 12618 89
imp 12619 89
imp 12571 12620
imp 12621 89
imp 399 12503
all 12623
all 12624
imp 12625 436
imp 12626 89
imp 12627 89
imp 232 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 11607
imp 956 12637
imp 12622 12638
imp 2056 12639
imp 12566 12640
all 12641
all 12642
= 217 511
imp 12644 89
all 12645
imp 12646 89
= 10321 51
imp 12648 89
all 12649
imp 12650 89
imp 12651 505
* 5 2756
s 12653
+ 12654 1
= 12655 258
imp 12656 89
all 12657
imp 12658 89
+ 263 12653
= 127 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12659 12665
imp 12666 89
imp 251 12667
imp 1605 12668
all 12669
all 12670
imp 12671 1701
imp 12672 89
imp 12673 89
imp 232 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
= 1717 1670
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 1716 12687
imp 12688 89
imp 12689 89
imp 12682 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 945 12695
imp 12647 12696
imp 12697 89
imp 1668 12698
imp 12699 89
imp 12700 89
imp 12652 12701
imp 12702 89
imp 399 12587
all 12704
all 12705
imp 12706 436
imp 12707 89
imp 12708 89
imp 232 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 562
imp 956 12718
imp 12703 12719
imp 945 12720
imp 12647 12721
all 12722
all 12723
all 12724
spec 1837 127 2738
spec 12725 112 12726
spec 12643 17 12727
spec 12562 5 12728
spec 12478 1 12729
imp 12308 89
imp 12731 6183
spec 486 127 2738
spec 12732 51 12733
mp 12395 12734 2738
mp 1660 12730 12735
mp 945 12736 2738
mp 1738 12737 2738
mp 956 12738 2738
mp 1554 12739 2738
mp 562 2738 12740
intro 12741
imp 236 527
all 12743
all 12744
imp 12745 343
imp 12746 89
imp 12747 89
imp 232 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 236 1685
all 12757
all 12758
imp 12759 343
imp 12760 89
imp 12761 89
imp 232 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 721
spec 723 127 2738
spec 12771 1 12772
imp 1069 1685
all 12774
all 12775
* 329 5
s 12777
= 563 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 127
= 17 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
imp 12791 89
imp 12776 12792
imp 12793 89
imp 12794 89
imp 232 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
= 25 0
imp 12804 89
all 12805
imp 12806 89
spec 1839 5 2738
imp 12403 191
imp 12556 12442
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 1647 12814
imp 12399 12815
imp 12816 89
imp 2213 12817
imp 12818 89
imp 12819 89
imp 12809 12820
imp 12821 89
imp 12822 191
imp 12403 12823
imp 12486 191
= 330 401
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 451 12830
imp 12831 89
imp 12832 89
imp 12636 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 387 12838
imp 12482 12839
imp 12840 89
imp 394 12841
imp 12842 89
imp 12843 89
imp 12825 12844
imp 12845 89
imp 12846 191
imp 12486 12847
all 12848
spec 1844 127 2738
spec 12849 112 12850
spec 12824 17 12851
mp 1665 12852 2738
mp 1738 12853 2738
subst 121 17 0 12854 2738
mp 12807 12808 12855
subst 12803 5 0 12856 2738
mp 12756 12773 12857
subst 1950 1 51 12858 6463
subst 1716 51 1 12859 2738
mp 562 2738 12860
intro 12861
mp 12395 12742 12862
intro 12863
dne 12864
intro 12865
intro 12866
intro 12867
intro 12868
gen 12869
gen 12870
gen 12871
gen 12872
gen 12873
mp 1850 12394 12874
intro 12875
mp 392 2738 2738
intro 12877
intro 12878
mp 472 2738 12879
intro 12880
dne 12881
mp 391 12882 2738
intro 12883
intro 12884
gen 12885
gen 12886
gen 12887
mp 1845 12876 12888
intro 12889
spec 214 1 2738
spec 213 0 12891
mp 1306 12892 2738
mp 97 12893 4641
intro 12894
gen 12895
mp 1840 12890 12896
intro 12897
imp 12822 12814
imp 1647 12899
imp 12399 12900
imp 12846 12838
imp 387 12902
imp 12482 12903
all 12904
spec 478 127 2738
spec 12905 112 12906
spec 12901 17 12907
mp 1660 12908 2738
mp 945 12909 2738
mp 1738 12910 2738
= 128 17
imp 12912 89
all 12913
imp 12914 89
imp 108 1117
imp 12915 12916
all 12917
spec 125 5 2738
spec 12918 1 12919
spec 123 127 12920
imp 12462 1523
imp 12922 89
imp 12923 89
imp 232 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
= 128 252
imp 12933 89
all 12934
imp 12935 89
imp 1605 12420
all 12937
all 12938
imp 12939 1927
imp 12940 89
imp 12941 89
imp 232 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12434 121
imp 12950 12951
imp 12936 12952
imp 2056 12953
= 1661 395
imp 12955 89
all 12956
imp 12957 89
imp 6033 12503
all 12959
all 12960
= 563 6038
imp 12962 89
all 12963
imp 12964 89
+ 6043 127
= 17 12966
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12965 12971
imp 12972 89
imp 12973 89
imp 12961 12974
imp 12975 89
imp 12976 89
imp 232 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12517 108
imp 12985 12986
imp 12958 12987
imp 3188 12988
all 12989
= 10222 112
imp 12991 89
all 12992
imp 12993 89
imp 11529 12587
all 12995
all 12996
= 563 11534
imp 12998 89
all 12999
imp 13000 89
+ 11539 127
= 17 13002
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 13001 13007
imp 13008 89
imp 13009 89
imp 12997 13010
imp 13011 89
imp 13012 89
imp 232 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 510 12587
all 13022
all 13023
imp 13024 547
imp 13025 89
imp 13026 89
imp 232 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 13035 108
imp 13021 13036
imp 12994 13037
imp 3310 13038
all 13039
all 13040
imp 12671 1624
imp 13042 89
imp 13043 89
imp 232 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 510 12668
all 13053
all 13054
imp 13055 547
imp 13056 89
imp 13057 89
imp 232 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 108
imp 13052 13067
imp 132 13068
imp 3467 13069
all 13070
all 13071
all 13072
spec 1655 252 2738
spec 13073 17 13074
spec 13041 112 13075
spec 12990 5 13076
spec 12954 1 13077
imp 1253 308
imp 1483 13079
imp 108 308
imp 387 13081
all 13082
spec 125 51 2738
spec 13083 216 13084
spec 13080 252 13085
spec 102 51 2738
mp 1483 13086 13087
mp 12399 13088 2738
mp 2307 13078 13089
mp 12459 13090 2738
mp 12932 13091 2738
mp 1712 13092 2738
mp 108 12921 13093
mp 1716 13094 2738
intro 13095
mp 1721 2738 2738
intro 13097
intro 13098
mp 1723 2738 13099
intro 13100
dne 13101
mp 1721 13096 13102
intro 13103
mp 1716 2738 2738
intro 13105
intro 13106
mp 1723 2738 13107
intro 13108
dne 13109
mp 1716 13104 13110
intro 13111
mp 1724 2738 2738
intro 13113
intro 13114
mp 1726 2738 13115
intro 13116
dne 13117
mp 1724 13112 13118
intro 13119
mp 1712 2738 2738
intro 13121
intro 13122
mp 1726 2738 13123
intro 13124
dne 13125
mp 1712 13120 13126
intro 13127
mp 1727 13128 2738
mp 12542 2738 13129
intro 13130
gen 13131
mp 1729 12911 13132
intro 13133
dne 13134
intro 13135
intro 13136
intro 13137
intro 13138
intro 13139
gen 13140
gen 13141
gen 13142
gen 13143
gen 13144
mp 1838 12898 13145
intro 13146
all 1363
imp 13148 89
= 1813 934
imp 13150 89
all 13151
imp 13152 89
= 147 1429
imp 13154 89
all 13155
imp 13156 89
= 2360 5
imp 13158 89
all 13159
imp 13160 89
= 147 5
imp 13162 89
all 13163
imp 13164 89
imp 13161 13165
imp 13157 13166
= 11301 17
imp 13168 89
all 13169
imp 13170 89
= 11301 5
imp 13172 89
all 13173
imp 13174 89
imp 108 13175
imp 13171 13176
all 13177
spec 125 70 2738
spec 13178 69 13179
spec 13167 112 13180
= 113 112
imp 13182 89
all 13183
imp 13184 89
= 147 1439
imp 13186 89
all 13187
imp 13188 89
imp 108 13189
imp 5016 13190
= 8251 9565
imp 13192 89
all 13193
imp 13194 89
imp 108 13195
imp 12300 13196
all 13197
* 395 17
+ 13199 1
= 13200 148
imp 13201 89
all 13202
imp 13203 89
imp 108 13204
imp 12994 13205
all 13206
all 13207
spec 157 17 2738
spec 13208 17 13209
spec 13198 1 13210
spec 13191 5 13211
spec 92 17 2738
mp 13185 13212 13213
mp 204 13214 2738
mp 13153 13181 13215
imp 1444 89
all 13217
imp 13218 89
imp 945 13219
imp 13220 89
imp 6109 13221
imp 13222 89
all 1442
imp 13224 89
imp 13223 13225
= 1343 395
imp 13227 89
imp 1000 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 387 13233
imp 13234 89
imp 394 13235
imp 13236 89
all 13228
imp 13238 89
imp 13237 13239
all 13240
spec 1789 112 2738
spec 13241 17 13242
spec 13226 5 13243
mp 1372 13244 2738
mp 13149 13216 13245
intro 13246
mp 1818 2738 13247
= 563 127
imp 13249 89
all 13250
imp 13251 89
spec 181 112 2738
= 563 148
imp 13254 89
all 13255
imp 13256 89
= 1717 146
imp 13258 89
all 13259
imp 13260 89
imp 13165 4897
imp 13261 13262
spec 4910 70 4911
spec 13263 112 13264
* 112 168
+ 13266 1
= 13267 148
imp 13268 89
all 13269
imp 13270 89
= 563 13266
imp 13272 89
all 13273
imp 13274 89
* 127 329
= 1717 13276
imp 13277 89
all 13278
imp 13279 89
+ 13276 1
= 13281 5
imp 13282 89
all 13283
imp 13284 89
imp 13285 4897
imp 13280 13286
spec 4910 1803 4911
spec 13287 70 13288
* 127 6
= 1717 13290
imp 13291 89
all 13292
imp 13293 89
imp 13223 13294
imp 945 13295
= 2332 1803
imp 13297 89
all 13298
imp 13299 89
imp 13237 13300
imp 387 13301
all 13302
spec 1811 112 2738
spec 13303 17 13304
spec 13296 5 13305
mp 499 13306 2738
mp 1372 13307 2738
mp 13275 13289 13308
= 13281 1439
imp 13310 89
all 13311
imp 13312 89
imp 4633 13313
imp 5016 13314
spec 13198 6 13210
spec 13315 1 13316
mp 13185 13317 13213
imp 204 89
spec 486 1 2738
spec 485 5 13320
mp 13319 13321 2738
mp 186 13318 13322
mp 13271 13309 13323
mp 13257 13265 13324
mp 1817 13325 2738
mp 13252 13253 13326
intro 13327
dne 13328
intro 13329
mp 1819 13248 13330
intro 13331
intro 13332
intro 13333
gen 13334
gen 13335
gen 13336
gen 13337
mp 1828 13147 13338
intro 13339
mp 1378 2738 2738
intro 13341
intro 13342
mp 1380 2738 13343
intro 13344
dne 13345
mp 387 13346 2738
+ 5 934
s 13348
+ 13349 1
= 13350 13266
imp 13351 89
all 13352
imp 13353 89
= 563 13349
imp 13355 89
all 13356
imp 13357 89
+ 17 1429
s 13359
= 1717 13360
imp 13361 89
all 13362
imp 13363 89
+ 13360 1
= 13365 5
imp 13366 89
all 13367
imp 13368 89
imp 13369 4897
imp 13364 13370
+ 1 69
s 13372
spec 4910 13373 4911
spec 13371 1803 13374
= 329 13373
spec 4944 13373 4945
= 420 193
= 1020 1
+ 1 1307
= 1 13348
= 13348 8
= 882 798
spec 66 17 2738
spec 13383 5 13384
refl 13372
law 13386
subst 13382 69 1307 13385 13387
subst 13381 13372 13380 13388 13387
+ 1307 1
+ 1 9114
= 9115 13391
spec 15 1307 2738
spec 13392 1 13393
= 1020 13
refl 1343
law 13396
subst 13395 69 1307 13385 13397
subst 13379 13390 13380 13394 13398
subst 13379 13380 13372 13389 13399
= 1 1020
subst 13401 1343 112 2738 13397
subst 4870 1343 13372 13400 13402
refl 329
law 13404
subst 13378 112 13372 13403 13405
mp 13376 13377 13406
mp 13358 13375 13407
+ 112 934
+ 13409 1
= 13410 13266
imp 13411 89
all 13412
imp 13413 89
= 13350 13409
imp 13415 89
all 13416
imp 13417 89
+ 127 1429
= 13365 13419
imp 13420 89
all 13421
imp 13422 89
+ 13419 1
= 13424 5
imp 13425 89
all 13426
imp 13427 89
imp 13428 13369
imp 13423 13429
+ 112 2250
s 13431
+ 13432 1
= 13433 17
imp 13434 89
all 13435
imp 13436 89
= 13433 5
imp 13438 89
all 13439
imp 13440 89
imp 108 13441
imp 13437 13442
all 13443
+ 17 69
spec 125 13373 2738
spec 13444 13445 13446
spec 13430 1803 13447
= 1361 934
imp 13449 89
all 13450
imp 13451 89
+ 127 5
= 13365 13453
imp 13454 89
all 13455
imp 13456 89
imp 13161 13457
imp 6537 13458
+ 112 17
s 13460
+ 13461 1
= 13462 1037
imp 13463 89
all 13464
imp 13465 89
imp 108 13466
imp 1428 13467
all 13468
spec 1801 1 2738
spec 1800 17 13470
spec 13469 69 13471
spec 13459 69 13472
mp 1000 13473 2738
spec 92 69 2738
mp 13452 13474 13475
mp 13418 13448 13476
= 13445 1803
= 13409 1
imp 13479 13428
spec 110 13445 2738
spec 13480 1803 13481
+ 1307 17
= 1 13266
= 13266 1
* 17 10004
+ 51 17
* 112 13487
= 13488 1
+ 17 1307
+ 1 112
= 113 13491
spec 15 17 2738
spec 13492 1307 13493
+ 11761 69
+ 11763 934
= 13496 1
= 13409 113
refl 13445
law 13499
subst 13498 69 1307 13385 13500
+ 1 934
= 13496 13502
refl 13495
law 13504
subst 13503 11761 17 11769 13505
subst 13497 13445 13490 13501 13506
spec 11781 5 11787
subst 13489 13495 13490 13507 13508
subst 13489 13490 13483 13494 13509
= 13266 882
refl 1803
law 13512
subst 13511 6 10004 10046 13513
subst 13485 13486 13483 13510 13514
subst 13484 1803 13483 13515 13513
subst 13479 13490 13483 13494 13501
subst 13479 13483 1803 13516 13517
mp 13478 13482 13518
mp 13414 13477 13519
mp 13354 13408 13520
intro 13521
mp 1344 2738 2738
intro 13523
intro 13524
mp 1346 2738 13525
intro 13526
dne 13527
mp 1344 13522 13528
intro 13529
mp 1000 2738 2738
intro 13531
intro 13532
mp 1346 2738 13533
intro 13534
dne 13535
mp 1000 13530 13536
intro 13537
mp 1347 13538 2738
mp 13275 2738 13539
intro 13540
gen 13541
mp 1349 13347 13542
intro 13543
dne 13544
intro 13545
intro 13546
gen 13547
gen 13548
gen 13549
mp 1812 13340 13550
intro 13551
+ 420 17
+ 13553 1
= 13554 135
imp 13555 89
all 13556
imp 13557 89
= 1792 13553
imp 13559 89
all 13560
imp 13561 89
+ 252 112
s 13563
+ 13564 1
+ 531 112
= 13565 13566
imp 13567 89
all 13568
imp 13569 89
+ 13566 1
= 13571 5
imp 13572 89
all 13573
imp 13574 89
= 13565 5
imp 13576 89
all 13577
imp 13578 89
imp 13575 13579
imp 13570 13580
+ 1567 1
= 13582 17
imp 13583 89
all 13584
imp 13585 89
= 13582 5
imp 13587 89
all 13588
imp 13589 89
imp 108 13590
imp 13586 13591
all 13592
+ 329 5
s 135
spec 125 13595 2738
spec 13593 13594 13596
spec 13581 25 13597
= 13595 13594
= 1791 1
imp 13600 13579
spec 110 13595 2738
spec 13601 13594 13602
= 1 13553
s 128
= 563 13605
spec 11 112 2738
spec 13606 5 13607
refl 13594
law 13609
subst 13604 13594 13595 13608 13610
mp 13599 13603 13611
mp 13562 13598 13612
= 1717 127
imp 13614 89
all 13615
imp 13616 89
= 13571 13453
imp 13618 89
all 13619
imp 13620 89
imp 121 13621
imp 13617 13622
= 2332 252
imp 13624 89
all 13625
imp 13626 89
+ 748 17
+ 13628 1
= 13629 1037
imp 13630 89
all 13631
imp 13632 89
imp 108 13633
imp 13627 13634
all 13635
= 4370 112
imp 13637 89
all 13638
imp 13639 89
+ 4369 17
+ 13641 1
= 13642 135
imp 13643 89
all 13644
imp 13645 89
imp 108 13646
imp 13640 13647
all 13648
all 13649
spec 144 329 2738
spec 13650 17 13651
spec 13636 5 13652
spec 13623 1 13653
mp 840 13654 2738
mp 108 13655 2738
mp 13558 13613 13656
intro 13657
intro 13658
gen 13659
gen 13660
gen 13661
gen 13662
mp 1802 13552 13663
intro 13664
imp 1400 89
all 13666
imp 393 4681
= 1408 252
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 292 13673
imp 13674 89
imp 387 13675
imp 13676 89
imp 13668 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
spec 1423 17 2738
spec 13682 5 13683
spec 1363 1 2738
imp 1667 4681
= 6551 252
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 1360 13691
imp 13692 89
imp 945 13693
imp 13694 89
imp 13686 13695
imp 13696 89
imp 13697 1362
imp 2371 13698
= 8251 395
imp 13700 89
imp 6183 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 1647 13706
imp 13707 89
imp 8249 13708
imp 13709 89
imp 2074 4696
= 9851 395
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 1438 13716
imp 13717 89
imp 1647 13718
imp 13719 89
imp 13711 13720
imp 13721 89
imp 13722 1441
imp 13710 13723
all 13724
= 1361 309
imp 13726 89
imp 1360 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 499 13732
imp 13733 89
imp 506 13734
imp 13735 89
imp 505 4775
= 1389 309
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 1000 13742
imp 13743 89
imp 499 13744
imp 13745 89
imp 13737 13746
imp 13747 89
imp 13748 13227
imp 13736 13749
all 13750
all 13751
spec 1783 112 2738
spec 13752 17 13753
spec 13725 5 13754
spec 13699 1 13755
mp 1372 13756 2738
mp 1400 13757 2738
mp 1344 13685 13758
intro 13759
mp 13149 2738 13760
intro 13761
gen 13762
mp 13667 13684 13763
intro 13764
dne 13765
intro 13766
gen 13767
gen 13768
gen 13769
mp 1790 13665 13770
intro 13771
imp 13697 1365
imp 2371 13773
imp 945 13774
imp 13722 1444
imp 13710 13776
imp 1647 13777
all 13778
imp 13748 13230
imp 13736 13780
imp 499 13781
all 13782
all 13783
spec 1777 112 2738
spec 13784 17 13785
spec 13779 5 13786
spec 13775 1 13787
mp 499 13788 11283
mp 1372 13789 2738
mp 1400 13790 2738
mp 1346 13791 13525
intro 13792
dne 13793
mp 1344 2738 13794
intro 13795
mp 1388 2738 2738
intro 13797
intro 13798
mp 1399 2738 13799
intro 13800
dne 13801
mp 505 13802 2738
spec 3 1 2738
= 934 1
* 0 5
spec 49 5 2738
* 1 17
= 934 13808
refl 69
law 13810
subst 13809 17 0 2738 13811
subst 13805 13806 0 13807 13812
subst 13395 69 0 13813 13397
subst 13379 2 1 13804 13814
subst 13379 1 112 13803 13815
mp 1344 2738 13816
intro 13817
mp 3386 13796 13818
intro 13819
dne 13820
intro 13821
intro 13822
gen 13823
gen 13824
gen 13825
gen 13826
mp 1784 13772 13827
intro 13828
mp 499 11270 2738
= 1020 127
imp 13831 89
imp 6537 13832
imp 13833 89
= 6539 252
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 6537 13839
imp 13840 89
imp 1428 13836
imp 13842 89
= 6184 395
imp 13844 89
imp 6183 13845
imp 13846 89
imp 3356 89
imp 2559 13848
imp 3100 1447
imp 13850 89
imp 9570 13851
imp 11300 13852
spec 11329 1 11383
spec 13853 17 13854
mp 11291 13855 2738
mp 13843 13856 2738
mp 3356 2738 2738
intro 13858
intro 13859
mp 13849 13857 13860
intro 13861
dne 13862
subst 13847 5 17 13863 2738
intro 13864
mp 1428 2738 2738
mp 13835 13866 2738
intro 13867
mp 13843 13865 13868
mp 1434 2738 13869
intro 13870
gen 13871
mp 13837 2738 13872
intro 13873
dne 13874
intro 13875
mp 13838 2738 2738
intro 13877
intro 13878
mp 13840 2738 13879
intro 13880
dne 13881
mp 13838 13876 13882
intro 13883
mp 6537 2738 2738
intro 13885
intro 13886
mp 13840 2738 13887
intro 13888
dne 13889
mp 6537 13884 13890
intro 13891
imp 1667 2121
imp 945 13841
imp 13894 89
imp 13893 13895
mp 13894 2738 2738
intro 13897
intro 13898
mp 13896 2738 13899
intro 13900
dne 13901
mp 945 13902 2738
mp 13841 13892 13903
intro 13904
mp 1362 13905 11412
intro 13906
mp 1360 13907 11420
intro 13908
mp 1365 13909 2738
mp 13834 2738 13910
intro 13911
gen 13912
mp 1367 13830 13913
intro 13914
dne 13915
intro 13916
intro 13917
intro 13918
gen 13919
gen 13920
gen 13921
gen 13922
mp 1778 13829 13923
intro 13924
imp 562 89
spec 485 112 13320
= 330 112
imp 13928 89
all 13929
imp 13930 89
spec 181 17 2738
imp 121 1746
imp 840 13933
= 1717 17
imp 13935 89
all 13936
imp 13937 89
imp 108 4897
imp 13938 13939
all 13940
spec 125 168 2738
spec 13941 5 13942
spec 13934 17 13943
mp 1742 13944 2738
imp 1716 12459
imp 12473 13946
imp 12455 13947
imp 12399 13948
imp 11582 12542
imp 12556 13950
imp 12538 13951
imp 12482 13952
all 13953
imp 11607 956
imp 12636 13955
imp 12622 13956
imp 12566 13957
all 13958
all 13959
imp 12717 1757
imp 12703 13961
imp 12647 13962
all 13963
all 13964
all 13965
spec 1764 127 2738
spec 13966 112 13967
spec 13960 17 13968
spec 13954 5 13969
spec 13949 1 13970
mp 1660 13971 2738
mp 1738 13972 2738
mp 1554 13973 2738
mp 562 13974 2738
mp 956 13945 13975
mp 13931 13932 13976
intro 13977
mp 13926 13927 13978
intro 13979
intro 13980
intro 13981
intro 13982
gen 13983
gen 13984
gen 13985
gen 13986
gen 13987
mp 1771 13925 13988
intro 13989
imp 1742 89
imp 1746 89
imp 13992 562
spec 490 17 2738
spec 13993 5 13994
spec 4910 1 4911
spec 13940 112 13996
imp 12473 4897
imp 840 13998
imp 12455 13999
imp 1647 14000
imp 12399 14001
imp 12556 4907
imp 13938 14003
imp 12538 14004
imp 2307 14005
imp 12482 14006
all 14007
imp 12636 11745
imp 1742 14009
imp 12622 14010
imp 2056 14011
imp 12566 14012
all 14013
all 14014
imp 12717 1746
imp 1742 14016
imp 12703 14017
imp 945 14018
imp 12647 14019
all 14020
all 14021
all 14022
spec 1755 127 2738
spec 14023 112 14024
spec 14015 17 14025
spec 14008 5 14026
spec 14002 1 14027
mp 1660 14028 2738
spec 13083 1 13084
spec 13082 112 14030
imp 12473 308
imp 12556 308
all 14033
spec 835 127 2738
spec 13080 127 13085
mp 1483 14036 13087
mp 1660 14037 2738
mp 1647 14035 14038
spec 14034 5 14039
spec 14032 1 14040
mp 1554 14041 2738
mp 308 14031 14042
mp 562 14043 2738
mp 945 14029 14044
mp 1738 14045 2738
mp 1742 14046 2738
mp 1554 14047 2738
mp 1746 13997 14048
mp 562 14049 2738
mp 13252 13253 14050
intro 14051
mp 13991 13995 14052
intro 14053
intro 14054
intro 14055
intro 14056
gen 14057
gen 14058
gen 14059
gen 14060
gen 14061
mp 1765 13990 14062
intro 14063
= 10007 17
imp 14065 89
all 14066
imp 14067 89
= 2332 10010
imp 14069 89
all 14070
imp 14071 89
= 10012 5
imp 14073 89
all 14074
imp 14075 89
imp 14076 4907
imp 14072 14077
spec 11748 9999 11750
spec 14078 5 14079
mp 1721 14080 2738
imp 11853 1685
all 14082
all 14083
* 112 400
s 14085
+ 14086 1
= 14087 11862
imp 14088 89
all 14089
imp 14090 89
+ 11867 14085
= 17 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 14091 14097
imp 14098 89
imp 14099 89
imp 14084 14100
imp 14101 89
imp 14102 89
imp 232 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 11937 12420
all 14112
all 14113
* 127 511
s 14115
+ 14116 1
= 14117 11943
imp 14118 89
all 14119
imp 14120 89
+ 11948 14115
= 17 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14121 14127
imp 14128 89
imp 14129 89
imp 14114 14130
imp 14131 89
imp 14132 89
imp 232 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 12939 1701
imp 14142 89
imp 14143 89
imp 232 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 14076
imp 14141 14153
imp 13617 14154
imp 2056 14155
= 169 2022
imp 14157 89
all 14158
imp 14159 89
imp 14160 12503
all 14161
all 14162
s 2277
* 14164 5
s 14165
= 563 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 127
= 17 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
imp 14179 89
imp 14163 14180
imp 14181 89
imp 14182 89
imp 232 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 12961 6052
imp 14192 89
imp 14193 89
imp 232 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 108
imp 14191 14203
imp 13627 14204
imp 3188 14205
all 14206
= 169 3242
imp 14208 89
all 14209
imp 14210 89
imp 14211 12587
all 14212
all 14213
s 2020
* 14215 5
s 14216
= 563 14217
imp 14218 89
all 14219
imp 14220 89
* 1 14217
+ 14222 127
= 17 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14221 14228
imp 14229 89
imp 14230 89
imp 14214 14231
imp 14232 89
imp 14233 89
imp 232 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 13036
imp 13640 14243
imp 3310 14244
all 14245
all 14246
spec 13073 329 13074
spec 14247 17 14248
spec 14207 9999 14249
spec 14156 5 14250
mp 2307 14251 13089
mp 840 14252 2738
* 112 511
s 14254
+ 14255 1
= 14256 11943
imp 14257 89
all 14258
imp 14259 89
+ 11948 14254
= 17 14261
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14260 14266
imp 14267 89
imp 14268 89
imp 14114 14269
imp 14270 89
imp 14271 89
imp 232 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 12434 14280
imp 752 12503
all 14282
all 14283
* 112 1669
s 14285
+ 14286 1
= 14287 758
imp 14288 89
all 14289
imp 14290 89
+ 763 14285
= 17 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14291 14297
imp 14298 89
imp 14299 89
imp 14284 14300
imp 14301 89
imp 14302 89
imp 232 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 12636 14311
all 14312
spec 1248 252 2738
spec 14313 112 14314
spec 14281 1 14315
mp 1712 14316 2738
mp 14111 14253 14317
mp 12932 14318 2738
mp 14068 14081 14319
intro 14320
mp 1721 14321 13102
intro 14322
mp 1716 14323 13110
intro 14324
mp 1724 14325 13118
intro 14326
mp 1712 14327 13126
intro 14328
mp 1727 14329 2738
mp 13938 2738 14330
intro 14331
gen 14332
mp 1729 12911 14333
intro 14334
dne 14335
intro 14336
intro 14337
intro 14338
intro 14339
intro 14340
gen 14341
gen 14342
gen 14343
gen 14344
gen 14345
mp 1756 14064 14346
intro 14347
= 882 5
imp 14349 89
all 14350
imp 14351 89
imp 192 121
imp 14352 14353
spec 1509 5 2738
spec 14354 1 14355
= 1661 127
imp 14357 89
all 14358
imp 14359 89
imp 6033 1685
all 14361
all 14362
= 1717 6038
imp 14364 89
all 14365
imp 14366 89
+ 6043 252
= 17 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14367 14373
imp 14374 89
imp 14375 89
imp 14363 14376
imp 14377 89
imp 14378 89
imp 232 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 1712 14352
imp 14387 14388
imp 14360 14389
= 10222 252
imp 14391 89
all 14392
imp 14393 89
imp 11529 12420
all 14395
all 14396
imp 14397 13010
imp 14398 89
imp 14399 89
imp 232 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 12434 1506
imp 14408 14409
imp 14394 14410
all 14411
= 10297 112
imp 14413 89
all 14414
imp 14415 89
imp 2328 12503
all 14417
all 14418
= 563 2334
imp 14420 89
all 14421
imp 14422 89
+ 2339 127
= 17 14424
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 14423 14429
imp 14430 89
imp 14431 89
imp 14419 14432
imp 14433 89
imp 14434 89
imp 232 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 510 12503
all 14444
all 14445
imp 14446 547
imp 14447 89
imp 14448 89
imp 232 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 1506
imp 14443 14458
imp 14416 14459
all 14460
all 14461
imp 12590 1624
imp 14463 89
imp 14464 89
imp 232 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 13035 1506
imp 14473 14474
imp 132 14475
all 14476
all 14477
all 14478
spec 1642 127 2738
spec 14479 112 14480
spec 14462 17 14481
spec 14412 5 14482
spec 14390 1 14483
mp 132 14484 2738
mp 1635 14485 2738
mp 558 14486 2738
mp 1506 14356 14487
spec 11484 1 11485
imp 1712 308
mp 1647 14035 2738
spec 14034 17 14491
spec 14490 1 14492
mp 558 14493 2738
mp 308 14489 14494
subst 1950 1 0 2738 6463
mp 2723 14495 14496
intro 14497
mp 192 14488 14498
intro 14499
intro 14500
intro 14501
intro 14502
gen 14503
gen 14504
gen 14505
gen 14506
gen 14507
mp 1656 14348 14508
intro 14509
imp 12556 89
all 14511
imp 12636 89
all 14513
imp 14514 89
spec 1341 252 2738
spec 14515 1 14516
= 6538 112
imp 14518 89
all 14519
imp 14520 89
= 9850 5
imp 14522 89
all 14523
imp 14524 89
imp 12423 14376
imp 14526 89
imp 14527 89
imp 232 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
s 10426
+ 14537 1
= 14538 6038
imp 14539 89
all 14540
imp 14541 89
+ 6043 10426
= 17 14543
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 14542 14548
imp 14549 89
imp 14550 89
imp 12423 14551
imp 14552 89
imp 14553 89
imp 232 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
s 2090
+ 14563 1
= 14564 11534
imp 14565 89
all 14566
imp 14567 89
+ 11539 2090
= 17 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14568 14574
imp 14575 89
imp 14576 89
imp 12506 14577
imp 14578 89
imp 14579 89
imp 232 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
= 1439 1
imp 12517 14589
imp 14588 14590
imp 2328 12587
all 14592
all 14593
imp 14594 14432
imp 14595 89
imp 14596 89
imp 232 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 14594 11986
imp 14606 89
imp 14607 89
imp 232 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 14616 104
imp 14605 14617
all 14618
imp 13055 1523
imp 14620 89
imp 14621 89
imp 232 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 13066 104
imp 14630 14631
all 14632
all 14633
spec 1539 395 2738
spec 14634 127 14635
spec 14619 882 14636
spec 14591 17 14637
imp 1069 12503
all 14639
all 14640
= 14564 12778
imp 14642 89
all 14643
imp 14644 89
+ 12783 2090
= 17 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14645 14651
imp 14652 89
imp 14653 89
imp 14641 14654
imp 14655 89
imp 14656 89
imp 232 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
+ 2154 309
= 169 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 12503
all 14671
all 14672
s 10713
+ 14674 1
+ 511 252
s 14676
* 14677 5
s 14678
= 14675 14679
imp 14680 89
all 14681
imp 14682 89
* 1 14679
+ 14684 10713
= 17 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14683 14690
imp 14691 89
imp 14692 89
imp 14673 14693
imp 14694 89
imp 14695 89
imp 232 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14457 14704
+ 2012 395
= 169 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 12587
all 14711
all 14712
s 9949
+ 14714 1
+ 1669 127
s 14716
* 14717 5
s 14718
= 14715 14719
imp 14720 89
all 14721
imp 14722 89
* 1 14719
+ 14724 9949
= 17 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
imp 14732 89
imp 14713 14733
imp 14734 89
imp 14735 89
imp 232 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 12717 14744
all 14745
= 2332 11534
imp 14747 89
all 14748
imp 14749 89
+ 11539 395
= 17 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14750 14756
imp 14757 89
imp 14758 89
imp 14397 14759
imp 14760 89
imp 14761 89
imp 232 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14419 11986
imp 14771 89
imp 14772 89
imp 232 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 399 12668
all 14782
all 14783
imp 14784 436
imp 14785 89
imp 14786 89
imp 232 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
+ 2160 395
= 169 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 12668
all 14801
all 14802
+ 2154 127
s 14804
* 14805 5
s 14806
= 1565 14807
imp 14808 89
all 14809
imp 14810 89
* 1 14807
+ 14812 1563
= 17 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 14811 14818
imp 14819 89
imp 14820 89
imp 14803 14821
imp 14822 89
imp 14823 89
imp 232 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14795 14832
all 14833
all 14834
imp 14781 14835
* 5 2457
s 14837
+ 14838 1
= 14839 258
imp 14840 89
all 14841
imp 14842 89
+ 263 14837
= 127 14844
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 14843 14849
imp 14850 89
imp 251 14851
imp 399 14852
all 14853
all 14854
imp 14855 436
imp 14856 89
imp 14857 89
imp 232 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 1559 14852
all 14867
all 14868
imp 14869 1583
imp 14870 89
imp 14871 89
imp 232 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14866 14880
all 14881
all 14882
imp 12717 14883
all 14884
spec 1600 395 2738
spec 14885 252 14886
spec 14836 112 14887
mp 14770 14888 2738
spec 14746 5 14889
spec 14705 1 14890
mp 12556 14891 2738
subst 14665 1037 127 2738 14892
mp 14562 14638 14893
mp 14536 14894 2738
= 882 882
= 6538 1439
imp 14897 89
spec 14898 1 2738
refl 882
law 14900
mp 14896 14899 14901
intro 14902
subst 14525 882 17 14895 14903
mp 14521 2738 14904
intro 14905
gen 14906
mp 14512 14517 14907
intro 14908
dne 14909
mp 886 2738 14910
intro 14911
gen 14912
mp 131 2738 14913
intro 14914
dne 14915
intro 14916
intro 14917
intro 14918
gen 14919
gen 14920
gen 14921
gen 14922
gen 14923
mp 1643 14510 14924
intro 14925
imp 752 527
all 14927
all 14928
imp 14929 772
imp 14930 89
imp 14931 89
imp 232 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
+ 400 748
= 169 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 527
all 14946
all 14947
+ 395 420
s 14949
* 14950 5
s 14951
= 1565 14952
imp 14953 89
all 14954
imp 14955 89
* 1 14952
+ 14957 1563
= 17 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14956 14963
imp 14964 89
imp 14965 89
imp 14948 14966
imp 14967 89
imp 14968 89
imp 232 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14940 14977
all 14978
imp 1596 14979
all 14980
imp 236 416
all 14982
all 14983
imp 14984 343
imp 14985 89
imp 14986 89
imp 232 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
+ 309 0
= 169 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 416
all 15001
all 15002
s 1429
+ 15004 1
s 5871
* 15006 5
s 15007
= 15005 15008
imp 15009 89
all 15010
imp 15011 89
* 1 15008
+ 15013 1429
= 17 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15012 15019
imp 15020 89
imp 15021 89
imp 15003 15022
imp 15023 89
imp 15024 89
imp 232 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 14995 15033
all 15034
ind 1596
+ 400 0
= 169 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 527
all 15042
all 15043
+ 395 0
s 15045
* 15046 5
s 15047
= 330 15048
imp 15049 89
all 15050
imp 15051 89
* 1 15048
+ 15053 112
= 17 15054
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 15052 15059
imp 15060 89
imp 15061 89
imp 15044 15062
imp 15063 89
imp 15064 89
imp 232 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
= 1 69
= 70 17
imp 12756 721
spec 723 112 2738
spec 15076 1 15077
mp 14995 15078 2738
subst 1950 1 51 15079 6463
spec 53 5 2738
subst 15075 51 1 15080 15081
refl 59
law 15083
subst 15074 59 5 15082 15084
imp 1069 527
all 15086
all 15087
= 1717 12778
imp 15089 89
all 15090
imp 15091 89
+ 12783 252
= 17 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 15092 15098
imp 15099 89
imp 15100 89
imp 15088 15101
imp 15102 89
imp 15103 89
imp 232 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
= 1 4958
add0 17
law 15114
refl 10032
law 15116
subst 15113 10032 17 15115 15117
subst 15112 17 10032 15118 2738
subst 15073 5 59 15085 15119
intro 15120
gen 15121
mp 15035 15036 15122
= 5 9999
imp 15124 89
imp 12473 15125
imp 15126 89
imp 15127 89
all 15128
= 169 4369
imp 15130 89
all 15131
imp 15132 89
imp 15133 1685
all 15134
all 15135
s 531
* 15137 5
s 15138
= 330 15139
imp 15140 89
all 15141
imp 15142 89
* 1 15139
+ 15144 112
= 17 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15143 15150
imp 15151 89
imp 15152 89
imp 15136 15153
imp 15154 89
imp 15155 89
imp 232 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
= 5 10053
imp 15165 89
imp 14152 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15164 15171
imp 752 12420
all 15173
all 15174
imp 15175 772
imp 15176 89
imp 15177 89
imp 232 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
* 1 309
= 5 15187
imp 15188 89
imp 14457 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15186 15194
all 15195
spec 808 127 2738
spec 15196 5 15197
spec 15172 1 15198
mp 14940 15199 2738
+ 511 4369
= 169 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 1685
all 15206
all 15207
s 9578
+ 15209 1
+ 309 531
s 15211
* 15212 5
s 15213
= 15210 15214
imp 15215 89
all 15216
imp 15217 89
* 1 15214
+ 15219 9578
= 17 15220
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15218 15225
imp 15226 89
imp 15227 89
imp 15208 15228
imp 15229 89
imp 15230 89
imp 232 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
+ 1669 2277
= 169 15240
imp 15241 89
all 15242
imp 15243 89
imp 15244 12420
all 15245
all 15246
s 14941
* 15248 5
s 15249
= 330 15250
imp 15251 89
all 15252
imp 15253 89
* 1 15250
+ 15255 112
= 17 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 15254 15261
imp 15262 89
imp 15263 89
imp 15247 15264
imp 15265 89
imp 15266 89
imp 232 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
* 882 252
* 1439 395
= 15277 1
* 112 9999
* 127 691
= 15280 6538
subst 1406 5 9999 2738 5924
refl 15279
law 15283
subst 15281 9999 5 15282 15284
* 1 1219
= 1 15280
= 15280 1
* 798 252
* 452 1
* 5 6538
= 15290 15291
spec 86 1 2738
spec 85 112 15293
spec 15292 252 15294
= 15277 10053
* 1 127
= 6538 15297
spec 66 112 2738
spec 15298 1 15299
refl 15276
law 15301
subst 15296 882 798 15300 15302
= 1 15277
* 9565 1
* 252 59
= 15305 15306
all 15307
spec 86 112 2738
spec 15308 1 15309
spec 10420 252 15310
subst 15304 15276 15279 15311 15302
subst 15288 15276 15289 15303 15312
subst 15288 15289 15286 15295 15313
subst 15287 15279 15286 15314 15284
subst 15278 15289 15286 15295 15303
subst 15278 15286 15279 15315 15316
subst 15278 15279 148 15285 15317
imp 1069 12420
all 15319
all 15320
* 2090 511
s 15322
+ 15323 1
= 15324 12778
imp 15325 89
all 15326
imp 15327 89
+ 12783 15322
= 17 15329
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 15328 15334
imp 15335 89
imp 15336 89
imp 15321 15337
imp 15338 89
imp 15339 89
imp 232 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
+ 127 168
= 13564 1
+ 17 127
+ 51 15351
+ 252 329
= 1 15353
= 15353 1
+ 127 13487
+ 252 4947
= 15357 1
+ 51 133
+ 51 13563
= 15360 304
+ 1 252
= 1661 15362
spec 15 127 2738
spec 15363 17 15364
refl 15359
law 15366
subst 15361 133 15351 15365 15367
+ 252 304
+ 51 1661
= 15369 15370
+ 395 8
+ 5 10222
= 15372 15373
all 15374
spec 34 127 2738
spec 15375 51 15376
spec 15371 17 15377
subst 15358 15359 15352 15368 15378
= 15353 1661
= 329 1
spec 13492 51 13493
= 1 4950
= 4950 1
= 4959 193
refl 10033
law 15386
subst 15385 10032 17 15115 15387
addS 17 0
law 15389
subst 15384 10033 168 15388 15390
refl 10027
law 15392
subst 15383 10027 168 15391 15393
subst 15381 10027 13487 15382 15394
refl 15349
law 15396
subst 15380 168 13487 15395 15397
subst 15355 15356 15352 15379 15398
subst 15354 15349 15352 15399 15397
+ 15351 51
+ 112 252
+ 15402 51
= 15403 1
+ 51 127
+ 17 15405
+ 112 304
+ 51 113
= 15407 15408
+ 127 8
+ 5 128
= 15410 15411
all 15412
spec 34 17 2738
spec 15413 51 15414
spec 15409 127 15415
+ 17 4955
+ 252 51
+ 112 15418
= 15419 113
spec 15363 51 15364
refl 15417
law 15422
subst 15420 4955 15405 15421 15423
+ 15402 1
+ 112 1661
= 15425 15426
+ 13453 1
= 15428 15410
all 15429
spec 23 17 2738
spec 15430 127 15431
spec 15427 51 15432
subst 15404 15417 15406 15424 15433
subst 15404 15406 15352 15416 15434
s 15351
= 1 15403
+ 15351 0
s 15438
+ 15402 0
s 15440
= 15441 193
add0 15351
law 15443
refl 15439
law 15445
subst 15442 15438 15351 15444 15446
addS 15351 0
law 15448
subst 15404 15439 15436 15447 15449
refl 15401
law 15451
subst 15437 15401 15436 15450 15452
= 13564 193
refl 1791
law 15455
subst 15454 133 15351 15365 15456
subst 15350 15436 15401 15453 15457
subst 15350 15401 15352 15435 15458
subst 15350 15352 15349 15400 15459
+ 511 309
= 169 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 1685
all 15466
all 15467
+ 309 252
s 15469
* 15470 5
s 15471
= 14538 15472
imp 15473 89
all 15474
imp 15475 89
* 1 15472
+ 15477 10426
= 17 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 15476 15483
imp 15484 89
imp 15485 89
imp 15468 15486
imp 15487 89
imp 15488 89
imp 232 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
+ 1669 400
= 169 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 12420
all 15503
all 15504
s 1555
* 15506 5
s 15507
= 330 15508
imp 15509 89
all 15510
imp 15511 89
* 1 15508
+ 15513 112
= 17 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15512 15519
imp 15520 89
imp 15521 89
imp 15505 15522
imp 15523 89
imp 15524 89
imp 232 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
s 15498
= 169 15534
imp 15535 89
all 15536
imp 15537 89
imp 15538 12420
all 15539
all 15540
s 15506
* 15542 5
s 15543
= 14256 15544
imp 15545 89
all 15546
imp 15547 89
* 1 15544
+ 15549 14254
= 17 15550
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 15548 15555
imp 15556 89
imp 15557 89
imp 15541 15558
imp 15559 89
imp 15560 89
imp 232 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15533 15569
spec 14313 133 14314
spec 15570 882 15571
= 14675 15508
imp 15573 89
all 15574
imp 15575 89
+ 15513 10713
= 17 15577
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 15576 15582
imp 15583 89
imp 15584 89
imp 15505 15585
imp 15586 89
imp 15587 89
imp 232 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 14152 15596
spec 15597 1 2738
mp 12473 15598 2738
mp 15497 15572 15599
subst 15348 1791 15349 15460 15600
subst 15275 15276 148 15318 15601
intro 15602
mp 15124 2738 2738
intro 15604
intro 15605
mp 15126 2738 15606
intro 15607
dne 15608
mp 15124 15603 15609
intro 15610
mp 12473 2738 2738
intro 15612
intro 15613
mp 15126 2738 15614
intro 15615
dne 15616
mp 12473 15611 15617
intro 15618
mp 15127 15619 2738
mp 15239 2738 15620
intro 15621
gen 15622
mp 15129 15200 15623
intro 15624
dne 15625
intro 15626
gen 15627
intro 15628
gen 15629
mp 14981 15123 15630
intro 15631
gen 15632
gen 15633
gen 15634
mp 1601 14926 15635
intro 15636
imp 15133 416
all 15638
all 15639
= 563 15139
imp 15641 89
all 15642
imp 15643 89
+ 15144 127
= 17 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15644 15650
imp 15651 89
imp 15652 89
imp 15640 15653
imp 15654 89
imp 15655 89
imp 232 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15640 15153
imp 15665 89
imp 15666 89
imp 232 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 104
imp 15664 15676
all 15677
all 15678
imp 1538 15679
all 15680
= 563 219
imp 15682 89
all 15683
imp 15684 89
+ 224 127
= 17 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15685 15691
imp 15692 89
imp 15693 89
imp 328 15694
imp 15695 89
imp 15696 89
imp 232 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 354 104
imp 15705 15706
all 15707
all 15708
ind 1538
imp 14995 721
spec 723 17 2738
spec 15711 1 15712
mp 354 15713 2738
subst 1950 1 51 15714 6463
spec 15711 5 15712
mp 15705 15716 2738
subst 1446 51 1 15715 15717
intro 15718
intro 15719
gen 15720
gen 15721
mp 15709 15710 15722
imp 1608 1701
imp 15724 89
imp 15725 89
imp 232 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
= 17 15297
imp 15735 89
imp 15734 15736
imp 15737 89
imp 15738 89
all 15739
imp 11853 527
all 15741
all 15742
= 330 11862
imp 15744 89
all 15745
imp 15746 89
+ 11867 112
= 17 15748
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 15747 15753
imp 15754 89
imp 15755 89
imp 15743 15756
imp 15757 89
imp 15758 89
imp 232 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 14363 6052
imp 15768 89
imp 15769 89
imp 232 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 15125
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15767 15783
imp 752 1685
all 15785
all 15786
imp 15787 772
imp 15788 89
imp 15789 89
imp 232 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 510 12420
all 15799
all 15800
imp 15801 547
imp 15802 89
imp 15803 89
imp 232 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 15166
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15798 15817
all 15818
spec 808 112 2738
spec 15819 17 15820
spec 15784 5 15821
mp 15664 15822 2738
= 17 9999
imp 15824 89
imp 15778 15825
imp 15826 89
imp 15827 89
all 15828
= 563 11862
imp 15830 89
all 15831
imp 15832 89
+ 11867 127
= 17 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15833 15839
imp 15840 89
imp 15841 89
imp 15743 15842
imp 15843 89
imp 15844 89
imp 232 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 11937 1685
all 15854
all 15855
imp 15856 11957
imp 15857 89
imp 15858 89
imp 232 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 14397 11905
imp 15868 89
imp 15869 89
imp 232 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 15166
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15867 15883
spec 15196 112 15197
spec 15884 5 15885
mp 15853 15886 2738
* 17 395
= 15888 1
mp 15824 2738 2738
intro 15890
intro 15891
mp 15826 2738 15892
intro 15893
dne 15894
refl 17
law 15896
subst 1387 17 9999 15895 15897
= 15888 10053
imp 14363 12974
imp 15900 89
imp 15901 89
imp 232 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
= 1717 11534
imp 15911 89
all 15912
imp 15913 89
+ 11539 252
= 17 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 15914 15920
imp 15921 89
imp 15922 89
imp 14397 15923
imp 15924 89
imp 15925 89
imp 232 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15878 1446
imp 15934 15935
imp 14781 104
imp 14443 15937
all 15938
spec 15939 5 2738
spec 15936 1 15940
= 112 253
imp 15942 89
imp 15910 15943
mp 15910 2738 2738
intro 15945
intro 15946
mp 15944 2738 15947
intro 15948
dne 15949
mp 15910 15941 15950
mp 15778 2738 2738
intro 15952
intro 15953
mp 15826 2738 15954
intro 15955
dne 15956
mp 15778 15951 15957
refl 253
law 15959
subst 15899 5 1 15958 15960
subst 15889 9999 17 15898 15961
mp 15942 2738 2738
intro 15963
intro 15964
mp 15944 2738 15965
intro 15966
dne 15967
subst 4870 253 17 15962 15968
mp 4680 2738 15969
intro 15970
gen 15971
mp 15829 15887 15972
intro 15973
dne 15974
mp 37 2738 15975
intro 15976
gen 15977
mp 15740 15823 15978
intro 15979
dne 15980
intro 15981
intro 15982
gen 15983
gen 15984
intro 15985
gen 15986
mp 15681 15723 15987
gen 15988
mp 1540 15637 15989
intro 15990
all 2234
imp 15992 89
= 113 148
imp 15994 89
all 15995
imp 15996 89
= 128 146
imp 15998 89
all 15999
imp 16000 89
imp 13165 1117
imp 16001 16002
spec 12317 70 12318
spec 16003 5 16004
= 128 1439
imp 16006 89
all 16007
imp 16008 89
imp 308 16009
spec 903 17 2738
spec 16010 1 16011
spec 5062 1 5063
mp 97 16013 4641
subst 191 0 1 2738 5068
mp 191 2738 16015
intro 16016
mp 5060 16014 16017
mp 308 16012 16018
mp 15997 16005 16019
= 148 1
imp 16021 13165
spec 110 70 2738
spec 16022 5 16023
mp 1503 16024 2738
mp 15993 16020 16025
intro 16026
mul0 17
law 16028
= 148 882
refl 70
law 16031
subst 16030 1 0 2738 16032
subst 16021 6580 0 16029 16033
= 1 148
subst 16035 70 5 2738 16032
subst 1446 70 0 16034 16036
mp 393 2738 16037
intro 16038
mp 192 16027 16039
mp 117 2738 16040
intro 16041
gen 16042
mp 1505 2738 16043
intro 16044
dne 16045
intro 16046
intro 16047
gen 16048
gen 16049
mp 1510 15991 16050
intro 16051
= 51 51
imp 1478 16053
+ 1488 51
= 16055 51
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
imp 1860 16060
imp 16061 89
imp 1483 16062
imp 16063 89
imp 16054 16064
imp 16065 89
imp 1478 2166
= 2127 51
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 2126 16072
imp 16073 89
imp 1483 16074
imp 16075 89
imp 16067 16076
imp 16077 89
imp 1500 104
imp 16078 16079
all 16080
imp 505 2166
= 1460 51
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 1201 16087
imp 16088 89
imp 499 16089
imp 16090 89
imp 16082 16091
imp 16092 89
imp 505 721
= 1389 51
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 1000 16099
imp 16100 89
imp 499 16101
imp 16102 89
imp 16094 16103
imp 16104 89
imp 16105 104
imp 16093 16106
all 16107
all 16108
spec 1476 51 2738
spec 16109 216 16110
spec 16081 1 16111
spec 16080 51 16112
mp 1500 16113 2738
* 216 0
+ 16115 51
= 16116 51
imp 16117 89
imp 1860 16118
imp 16119 89
+ 16115 1
= 16121 51
imp 16122 89
imp 1487 16123
imp 16124 89
imp 16125 1500
= 4650 51
imp 16127 89
imp 1487 16128
imp 16129 89
imp 16130 1500
all 16131
= 1343 51
imp 16133 89
imp 1000 16134
imp 16135 89
imp 16136 16105
all 16137
all 16138
spec 1404 51 2738
spec 16139 216 16140
spec 16132 0 16141
spec 16126 51 16142
= 217 6
imp 16144 89
all 16145
imp 16146 89
imp 308 16147
spec 175 51 2738
spec 16148 51 16149
spec 92 51 2738
mp 5556 16150 16151
mp 1860 2738 16152
= 16116 1
+ 0 51
spec 3 51 2738
= 16116 10260
= 16115 1
* 11757 0
mul0 11757
law 16160
* 1 0
= 16115 16162
refl 16115
law 16164
subst 16163 216 11757 11806 16165
subst 16158 16159 0 16161 16166
refl 16116
law 16168
subst 16157 16115 0 16167 16169
subst 16154 16155 51 16156 16170
mp 16117 16153 16171
intro 16172
mp 16120 16143 16173
mp 16066 16114 16174
intro 16175
gen 16176
mp 1502 16052 16177
intro 16178
= 330 127
imp 16180 89
all 16181
imp 16182 89
imp 16183 1462
imp 16184 89
imp 4680 89
imp 104 16186
= 563 252
imp 16188 89
all 16189
imp 16190 89
+ 1439 112
= 16192 252
imp 16193 89
imp 16191 16194
imp 16195 89
= 1717 395
imp 16197 89
all 16198
imp 16199 89
+ 8250 127
= 16201 395
imp 16202 89
imp 16200 16203
imp 16204 89
imp 4870 89
imp 37 16206
imp 16207 89
imp 9570 16208
imp 16205 16209
= 2332 309
imp 16211 89
all 16212
imp 16213 89
+ 10426 252
= 16215 309
imp 16216 89
imp 16214 16217
imp 16218 89
imp 4443 89
imp 1445 16220
imp 16221 89
imp 11322 16222
imp 16219 16223
all 16224
+ 2090 17
= 16226 400
imp 16227 89
imp 11333 16228
imp 16229 89
imp 11342 13851
imp 16230 16231
all 16232
all 16233
spec 11365 5 11381
spec 16234 112 16235
spec 16225 1 16236
spec 16210 17 16237
mp 16196 16238 2738
mp 13843 16239 2738
mp 16187 16240 11390
intro 16241
dne 16242
intro 16243
mp 13843 16244 13868
mp 4680 2738 16245
intro 16246
gen 16247
mp 13837 2738 16248
intro 16249
dne 16250
intro 16251
mp 13838 16252 13882
intro 16253
mp 6537 16254 13890
intro 16255
mp 945 13902 5072
mp 13841 16256 16257
intro 16258
mp 16183 2738 2738
mp 1461 16260 2738
intro 16261
mp 16185 16259 16262
mp 37 2738 16263
intro 16264
gen 16265
mp 1463 2738 16266
intro 16267
dne 16268
intro 16269
mp 1464 2738 2738
intro 16271
intro 16272
mp 1466 2738 16273
intro 16274
dne 16275
mp 1464 16270 16276
intro 16277
mp 1201 2738 2738
intro 16279
intro 16280
mp 1466 2738 16281
intro 16282
dne 16283
mp 1201 16278 16284
intro 16285
mp 1468 2738 2738
intro 16287
intro 16288
mp 1470 2738 16289
intro 16290
dne 16291
mp 499 16292 11283
mp 1467 16286 16293
mp 104 2738 16294
intro 16295
subst 1950 1 112 13803 6463
mp 1459 2738 2738
intro 16298
intro 16299
mp 1470 2738 16300
intro 16301
dne 16302
mp 505 16303 2738
subst 1446 112 1 16297 16304
mp 104 2738 16305
intro 16306
mp 3386 16296 16307
intro 16308
dne 16309
intro 16310
intro 16311
gen 16312
gen 16313
gen 16314
gen 16315
mp 1477 16179 16316
intro 16317
= 252 193
imp 16319 89
all 16320
spec 923 127 2738
= 304 329
imp 16323 89
all 16324
imp 16325 89
= 304 420
imp 16327 89
all 16328
imp 16329 89
imp 1746 308
imp 16330 16331
spec 13083 168 13084
spec 16332 127 16333
imp 97 483
spec 175 0 2738
spec 16335 17 16336
mp 11276 16337 11278
mp 16326 16334 16338
intro 13866
intro 16340
mp 1433 2738 16341
intro 16342
dne 16343
mp 1428 16339 16344
mp 1647 16322 16345
= 127 17
imp 1445 89
imp 16347 16348
imp 16349 89
= 563 6
imp 16351 89
all 16352
imp 16353 89
* 193 127
+ 16355 112
= 16356 395
imp 16357 89
imp 16354 16358
imp 16359 89
* 193 17
+ 16361 5
= 16362 395
imp 16363 89
imp 173 16364
imp 16365 89
= 1661 112
imp 16367 89
all 16368
imp 16369 89
imp 11582 4443
imp 12308 16371
spec 214 127 2738
spec 16372 17 16373
= 330 168
imp 16375 89
all 16376
imp 16377 89
* 6 112
+ 16379 17
= 16380 309
+ 58 127
= 16382 309
imp 16383 562
imp 16381 16384
imp 16378 16385
= 563 329
imp 16387 89
all 16388
imp 16389 89
* 168 5
+ 16391 112
= 16392 400
* 168 1
+ 16394 252
= 16395 400
imp 16396 204
imp 16393 16397
imp 16390 16398
all 16399
= 1717 420
imp 16401 89
all 16402
imp 16403 89
+ 12777 127
= 16405 511
= 617 511
imp 16407 204
imp 16406 16408
imp 16404 16409
all 16410
all 16411
= 598 1669
= 601 1669
imp 16414 204
imp 16413 16415
imp 597 16416
all 16417
all 16418
all 16419
= 598 2154
= 601 2154
imp 16422 204
imp 16421 16423
imp 597 16424
all 16425
all 16426
all 16427
all 16428
spec 610 395 2738
spec 16429 1 16430
spec 16420 5 16431
spec 16412 112 16432
spec 16400 17 16433
spec 16386 127 16434
mp 173 16435 2738
mp 16363 16436 2738
mp 16357 16437 2738
mp 16370 16374 16438
= 1717 168
imp 16440 89
all 16441
imp 16442 89
* 6 252
+ 16444 127
= 16445 309
+ 58 17
= 16447 309
imp 16448 11582
imp 16446 16449
imp 16443 16450
= 2332 329
imp 16452 89
all 16453
imp 16454 89
+ 16391 252
= 16456 400
+ 16394 112
= 16458 400
imp 16459 204
imp 16457 16460
imp 16455 16461
all 16462
= 4370 420
imp 16464 89
all 16465
imp 16466 89
+ 12777 395
= 16468 511
imp 16469 16408
imp 16467 16470
all 16471
all 16472
spec 16420 112 16431
spec 16473 5 16474
spec 16463 127 16475
spec 16451 17 16476
mp 16354 16477 2738
mp 16357 16478 2738
mp 16363 16479 2738
mp 12258 16439 16480
mp 16347 2738 16481
+ 16355 5
= 16356 16483
= 4951 42
imp 16485 16347
= 15362 13
imp 16487 11323
all 16488
spec 46 112 2738
spec 16489 5 16490
spec 16486 16355 16491
= 16445 1
= 16380 16447
subst 4696 127 17 16481 12375
refl 16362
law 16496
subst 16494 17 127 16495 16497
= 1 16380
subst 16499 16362 395 2738 16497
subst 6850 16362 16483 16498 16500
subst 16493 395 16483 16501 2738
mp 16484 16492 16502
mp 1445 16482 16503
intro 16504
intro 16505
mp 16363 2738 2738
intro 16507
intro 16508
mp 16365 2738 16509
intro 16510
dne 16511
mp 16363 16506 16512
intro 16513
mp 173 2738 2738
intro 16515
intro 16516
mp 16365 2738 16517
intro 16518
dne 16519
mp 173 16514 16520
intro 16521
+ 798 17
= 16523 309
imp 16524 89
imp 4633 16525
imp 16526 89
subst 16527 252 193 2738 2738
mp 16366 16522 16528
intro 16529
mp 16357 2738 2738
intro 16531
intro 16532
mp 16359 2738 16533
intro 16534
dne 16535
mp 16357 16530 16536
intro 16537
mp 16354 2738 2738
intro 16539
intro 16540
mp 16359 2738 16541
intro 16542
dne 16543
mp 16354 16538 16544
intro 16545
+ 9999 127
= 16547 309
imp 16548 89
imp 4897 16549
imp 16550 89
subst 16551 252 193 2738 2738
mp 16360 16546 16552
mp 16350 2738 16553
intro 16554
gen 16555
mp 16321 16346 16556
intro 16557
dne 16558
intro 16559
intro 16560
gen 16561
gen 16562
gen 16563
gen 16564
gen 16565
gen 16566
mp 1457 16318 16567
intro 16568
imp 4670 89
all 16570
imp 16571 89
imp 308 16572
spec 1355 5 2738
spec 16573 1 16574
mp 308 16575 16018
imp 13667 89
imp 13697 89
all 16578
imp 16579 89
spec 16578 1 2738
imp 1365 13697
imp 1444 13722
all 16583
imp 13230 13748
all 16585
all 16586
spec 1404 112 2738
spec 16587 17 16588
spec 16584 5 16589
spec 16582 1 16590
mp 1347 16591 2738
mp 1400 16581 16592
intro 16593
mp 16580 2738 16594
intro 16595
gen 16596
mp 1349 2738 16597
intro 16598
dne 16599
mp 16577 2738 16600
intro 16601
gen 16602
mp 1352 16576 16603
intro 16604
dne 16605
mp 1422 2738 16606
intro 16607
= 5 5
imp 191 16609
+ 59 17
= 16611 17
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 186 16616
imp 16617 89
imp 308 16618
imp 16619 89
imp 16610 16620
imp 16621 89
spec 1420 5 2738
intro 5924
mp 16610 2738 16624
mp 308 14489 2738
mp 2723 16626 14496
intro 16627
dne 16628
intro 16629
mp 16619 16625 16630
intro 16631
mp 16622 16623 16632
intro 16633
mp 1422 2738 16634
intro 16635
mp 192 16608 16636
intro 16637
dne 16638
gen 16639
gen 16640
mp 1424 16569 16641
intro 16642
spec 11484 17 11485
imp 186 308
imp 1259 16645
spec 13083 193 13084
spec 16646 17 16647
spec 16335 1 16336
mp 97 16649 4641
mp 483 16648 16650
mp 1000 16651 13536
mp 499 16644 16652
subst 1387 17 0 2738 15897
mp 11271 16653 16654
intro 16655
dne 16656
intro 16657
mp 1388 2738 16658
mp 1000 2738 13536
spec 1391 5 2738
mp 1344 16661 13528
intro 16662
mp 1393 16660 16663
intro 16664
intro 16665
mp 1397 16659 16666
intro 16667
intro 16668
gen 16669
gen 16670
gen 16671
gen 16672
mp 1405 16643 16673
intro 16674
imp 1991 89
all 16676
imp 16677 89
imp 13223 89
all 16679
imp 16680 89
spec 16679 5 2738
imp 1365 2371
imp 1444 13710
all 16684
imp 13230 13736
all 16686
all 16687
spec 1376 112 2738
spec 16688 17 16689
spec 16685 5 16690
spec 16683 1 16691
mp 1347 16692 2738
mp 1372 16682 16693
intro 16694
mp 16681 2738 16695
intro 16696
gen 16697
mp 1349 2738 16698
intro 16699
dne 16700
mp 16678 2738 16701
intro 16702
gen 16703
mp 1352 16576 16704
intro 16705
dne 16706
mp 1384 2738 16707
intro 16708
+ 6576 1
= 16710 17
imp 16711 89
imp 292 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 308 16717
imp 16718 89
imp 299 16719
imp 16720 89
spec 1382 0 2738
mp 299 2738 6573
mp 16718 16723 16630
intro 16724
mp 16721 16722 16725
intro 16726
mp 1384 2738 16727
intro 16728
mp 192 16709 16729
intro 16730
dne 16731
gen 16732
gen 16733
mp 1386 16675 16734
intro 16735
mp 506 2738 16658
spec 1366 1 2738
mp 1347 16738 2738
intro 16739
intro 16740
mp 1369 16737 16741
intro 16742
intro 16743
gen 16744
gen 16745
gen 16746
gen 16747
mp 1377 16736 16748
intro 16749
spec 923 1 2738
mp 308 16751 2738
imp 1987 89
all 16753
imp 16754 89
imp 11473 89
all 16756
imp 16757 89
subst 1406 5 193 2738 5924
+ 16394 5
= 16760 127
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 4609 16765
imp 16766 89
imp 16767 89
all 16768
spec 735 1 2738
spec 734 17 16770
= 7 420
imp 16772 89
all 16773
imp 16774 89
+ 12777 1
= 16776 252
imp 16777 89
imp 16775 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
= 7 531
imp 16787 89
all 16788
imp 16789 89
+ 421 1
= 16791 395
imp 16792 89
imp 16790 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
spec 16799 1 2738
imp 615 16762
imp 16803 89
spec 16781 5 2738
mp 615 2738 2738
mp 16761 16806 2738
intro 16807
mp 16804 16805 16808
intro 16809
mp 16783 16802 16810
intro 16811
mp 16801 2738 16812
intro 16813
gen 16814
mp 16763 2738 16815
intro 16816
dne 16817
intro 16818
mp 16764 2738 2738
intro 16820
intro 16821
mp 16766 2738 16822
intro 16823
dne 16824
mp 16764 16819 16825
intro 16826
mp 4609 2738 2738
intro 16828
intro 16829
mp 16766 2738 16830
intro 16831
dne 16832
mp 4609 16827 16833
intro 16834
mp 16767 16835 2738
mp 16786 2738 16836
intro 16837
gen 16838
mp 16769 16771 16839
intro 16840
dne 16841
subst 16758 193 5 16759 16842
mp 16755 2738 16843
intro 16844
gen 16845
mp 196 16752 16846
intro 16847
dne 16848
intro 16849
gen 16850
gen 16851
mp 1356 16750 16852
intro 16853
imp 783 89
all 16855
imp 16856 89
imp 1340 16857
all 16858
imp 720 89
all 16860
imp 16861 89
ind 1340
spec 16860 51 2738
mp 287 16864 6652
intro 16865
mp 16862 16863 16866
imp 15675 89
all 16868
imp 16869 89
spec 16868 13808 2738
s 10414
+ 16872 1
= 16873 15139
imp 16874 89
all 16875
imp 16876 89
+ 15144 10414
= 17 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16877 16883
imp 16884 89
imp 16885 89
imp 15640 16886
imp 16887 89
imp 16888 89
imp 232 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 797 16897
* 112 309
s 16899
+ 16900 1
= 16901 758
imp 16902 89
all 16903
imp 16904 89
+ 763 16899
= 17 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 16905 16911
imp 16912 89
imp 16913 89
imp 14929 16914
imp 16915 89
imp 16916 89
imp 232 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 1554 16925
all 16926
spec 1248 17 2738
spec 16927 5 16928
spec 16898 1 16929
mp 831 16930 2738
mp 1245 16871 16931
intro 16932
mp 16870 2738 16933
intro 16934
gen 16935
mp 1339 2738 16936
intro 16937
dne 16938
intro 16939
gen 16940
mp 16859 16867 16941
gen 16942
mp 1342 16854 16943
intro 16944
imp 296 89
spec 198 1 2738
mp 192 16947 2738
imp 503 191
imp 1554 571
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 499 16954
imp 495 16955
imp 16956 89
imp 1982 16957
imp 16958 89
imp 16959 89
imp 16949 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 1665 191
imp 399 1685
all 16967
all 16968
imp 16969 436
imp 16970 89
imp 16971 89
imp 232 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
= 330 691
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
imp 451 16985
imp 16986 89
imp 16987 89
imp 16980 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 387 16993
imp 1660 16994
imp 16995 89
imp 394 16996
imp 16997 89
imp 16998 89
imp 16966 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
= 1265 691
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 1263 17009
imp 17010 89
imp 17011 89
imp 16980 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 1259 17017
imp 1660 17018
imp 17019 89
imp 1255 17020
imp 17021 89
imp 17022 89
imp 16966 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
spec 1291 17 2738
imp 391 89
imp 1117 89
imp 17031 1360
spec 486 17 2738
spec 17032 51 17033
mp 17030 17034 2738
mp 383 17029 17035
spec 17028 1 17036
subst 17004 193 5 16759 17037
mp 16965 2738 17038
intro 17039
gen 17040
mp 196 16948 17041
intro 17042
dne 17043
mp 1335 2738 17044
intro 17045
spec 1333 0 2738
imp 391 297
imp 14995 863
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 308 17053
imp 383 17054
imp 17055 89
imp 299 17056
imp 17057 89
imp 17058 89
imp 17048 17059
imp 17060 89
spec 1328 5 2738
subst 17061 0 1 14496 17062
mp 376 17047 17063
intro 17064
mp 1335 2738 17065
intro 17066
mp 192 17046 17067
intro 17068
dne 17069
mp 1335 2738 17070
intro 17071
imp 391 17061
spec 1331 5 2738
spec 17073 1 17074
mp 296 17075 2738
mp 376 17047 17076
intro 17077
mp 1335 2738 17078
intro 17079
mp 16946 17072 17080
intro 17081
dne 17082
gen 17083
gen 17084
mp 1337 16945 17085
intro 17086
mp 298 2738 6573
spec 181 51 2738
imp 121 1253
imp 383 17090
imp 108 1253
imp 303 17092
all 17093
spec 125 216 2738
spec 17094 5 17095
spec 17091 51 17096
mp 303 17097 2738
mp 296 17098 2738
mp 1855 17089 17099
intro 17100
dne 17101
intro 17102
intro 17103
mp 370 16723 17104
intro 17105
mp 373 17088 17106
intro 17107
intro 17108
gen 17109
gen 17110
mp 1332 17087 17111
intro 17112
mp 1297 2738 6573
mp 1298 2738 6573
spec 181 0 2738
= 2 0
imp 17117 89
all 17118
imp 17119 89
imp 97 308
imp 1302 17121
spec 13083 0 13084
spec 17122 0 17123
mp 1302 17124 2738
spec 92 0 2738
mp 17120 17125 17126
mp 1302 17116 17127
intro 17128
dne 17129
intro 17130
intro 17131
mp 1322 17115 17132
intro 17133
mp 1325 17114 17134
intro 17135
gen 17136
mp 1329 17113 17137
intro 17138
s 6
= 17140 0
imp 17141 191
= 304 256
imp 17143 89
all 17144
imp 17145 89
= 8 1264
imp 17147 89
all 17148
imp 17149 89
s 1264
+ 17151 1
= 17152 452
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 17150 17157
imp 17158 89
imp 17159 89
imp 447 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17146 17165
imp 383 17166
imp 17167 89
imp 17142 17168
imp 17169 89
imp 17170 89
imp 392 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 1289 17176
all 17177
imp 296 191
imp 5551 191
= 217 355
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 1296 17185
imp 17186 89
imp 17187 89
imp 831 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 5556 17193
imp 303 17194
imp 17195 89
imp 17180 17196
imp 17197 89
imp 17198 89
imp 17179 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
ind 1289
imp 5551 297
= 217 1307
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
imp 1296 17211
imp 17212 89
imp 17213 89
imp 720 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 5556 17219
imp 1253 17220
imp 17221 89
imp 17206 17222
imp 17223 89
imp 17224 89
imp 1297 17225
imp 17226 89
spec 17202 0 2738
spec 378 1 2738
spec 377 51 17229
mp 1253 17230 2738
mp 17227 17228 17231
intro 17232
mp 17204 17205 17233
= 256 0
imp 17235 191
= 304 1264
imp 17237 89
all 17238
imp 17239 89
= 8 756
imp 17241 89
all 17242
imp 17243 89
s 756
+ 17245 1
= 17246 253
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 17244 17251
imp 17252 89
imp 17253 89
imp 1554 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17240 17259
imp 495 17260
imp 17261 89
imp 17236 17262
imp 17263 89
imp 17264 89
imp 16949 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
= 168 0
imp 17271 191
= 8 420
imp 17273 89
all 17274
imp 17275 89
+ 756 1
= 17277 253
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 17276 17282
imp 17283 89
imp 17284 89
imp 1554 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 16326 17290
imp 495 17291
imp 17292 89
imp 17272 17293
imp 17294 89
imp 17295 89
imp 16949 17296
imp 17297 89
imp 17298 17290
imp 16326 17299
imp 495 17300
imp 17001 16993
imp 387 17302
imp 1660 17303
all 17304
spec 478 17 2738
spec 17305 6 17306
spec 17301 1 17307
mp 383 17308 2738
spec 483 5 2738
mp 1259 17309 17310
mp 1286 17311 2738
= 1264 0
imp 17313 191
= 304 756
imp 17315 89
all 17316
imp 17317 89
= 8 15137
imp 17319 89
all 17320
imp 17321 89
s 15137
+ 17323 1
= 17324 691
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 17322 17329
imp 17330 89
imp 17331 89
imp 16980 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17318 17337
imp 1660 17338
imp 17339 89
imp 17314 17340
imp 17341 89
imp 17342 89
imp 16966 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 503 1254
imp 17235 1254
imp 15133 527
all 17351
all 17352
imp 17353 15153
imp 17354 89
imp 17355 89
imp 232 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 17254
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17240 17369
imp 495 17370
imp 17371 89
imp 17350 17372
imp 17373 89
imp 17374 89
imp 17349 17375
imp 17376 89
spec 17346 6 2738
imp 1665 17271
imp 191 17271
imp 14084 15756
imp 17381 89
imp 17382 89
imp 232 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
= 169 691
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
imp 204 17396
imp 17397 89
imp 17398 89
imp 17391 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 308 17404
imp 1660 17405
imp 17406 89
imp 17380 17407
imp 17408 89
imp 17409 89
imp 17379 17410
imp 17411 89
= 9198 1264
imp 17413 89
all 17414
imp 17415 89
+ 10412 1
= 17417 5
imp 17418 89
all 17419
imp 17420 89
= 8 10412
imp 17422 89
all 17423
imp 17424 89
= 452 1
imp 17425 17426
imp 17421 17427
spec 214 798 2738
spec 17428 256 17429
= 17246 5
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
imp 17435 17244
spec 490 256 2738
spec 17436 798 17437
mp 17157 17438 2738
mp 17416 17430 17439
mp 1269 17440 2738
imp 752 416
all 17442
all 17443
= 16873 758
imp 17445 89
all 17446
imp 17447 89
+ 763 10414
= 17 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17448 17454
imp 17455 89
imp 17456 89
imp 17444 17457
imp 17458 89
imp 17459 89
imp 232 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17364 17412
imp 1660 17469
imp 12403 393
= 169 310
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
imp 204 17476
imp 17477 89
imp 17478 89
imp 15812 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 308 17484
imp 12399 17485
imp 17486 89
imp 855 17487
imp 17488 89
imp 17489 89
imp 17471 17490
imp 17491 89
imp 16980 17492
imp 12399 17493
all 17494
spec 880 112 2738
spec 17495 6 17496
spec 17470 798 17497
mp 495 17498 2738
= 16901 15139
imp 17500 89
all 17501
imp 17502 89
+ 15144 16899
= 17 17504
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
imp 17503 17509
imp 17510 89
imp 17511 89
imp 17353 17512
imp 17513 89
imp 17514 89
imp 232 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 558 17523
= 14087 758
imp 17525 89
all 17526
imp 17527 89
+ 763 14085
= 17 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17528 17534
imp 17535 89
imp 17536 89
imp 15787 17537
imp 17538 89
imp 17539 89
imp 232 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 16980 17548
all 17549
spec 1248 112 2738
spec 17550 5 17551
spec 17524 1 17552
mp 447 17553 2738
mp 17468 17499 17554
subst 17412 798 256 17441 17555
mp 17377 17378 17556
intro 17557
mp 17348 2738 17558
intro 17559
imp 17235 393
imp 558 17254
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17240 17566
imp 495 17567
imp 17568 89
imp 17561 17569
imp 17570 89
imp 17571 89
imp 504 17572
imp 17573 89
spec 17346 5 2738
imp 17313 505
imp 1712 17332
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 17318 17581
imp 1660 17582
imp 17583 89
imp 17576 17584
imp 17585 89
imp 17586 89
imp 1666 17587
imp 17588 89
imp 17250 17589
imp 17244 17590
imp 558 17591
imp 17318 17592
imp 1660 17593
= 304 15137
imp 17595 89
all 17596
imp 17597 89
= 756 0
imp 17599 393
= 8 11860
imp 17601 89
all 17602
imp 17603 89
s 11860
+ 17605 1
= 17606 310
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 17604 17611
imp 17612 89
imp 17613 89
imp 15812 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17598 17619
imp 12399 17620
imp 17621 89
imp 17600 17622
imp 17623 89
imp 17624 89
imp 17471 17625
imp 17626 89
imp 17328 17627
imp 17322 17628
imp 16980 17629
imp 17598 17630
imp 12399 17631
all 17632
= 330 310
imp 17634 89
all 17635
imp 17636 89
imp 12486 393
= 563 401
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 562 17643
imp 17644 89
imp 17645 89
imp 14457 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 499 17651
imp 12482 17652
imp 17653 89
imp 506 17654
imp 17655 89
imp 17656 89
imp 17638 17657
imp 17658 89
imp 17637 17659
imp 451 17660
imp 12556 17661
imp 499 17662
imp 12482 17663
all 17664
all 17665
spec 592 112 2738
spec 17666 256 17667
spec 17633 5 17668
spec 17594 1 17669
mp 495 17670 2738
spec 483 168 2738
mp 17240 17671 17672
mp 447 17673 2738
= 330 1264
imp 17675 89
all 17676
imp 17677 89
= 25 420
imp 17679 89
all 17680
imp 17681 89
imp 1746 108
imp 17682 17683
spec 125 1 2738
spec 124 168 17685
spec 17684 256 17686
mp 1263 17687 2738
spec 102 168 2738
mp 17678 17688 17689
mp 17150 17674 17690
mp 17156 17691 2738
mp 17574 17575 17692
intro 17693
mp 17348 2738 17694
intro 17695
mp 17157 17560 17696
intro 17697
dne 17698
intro 17699
mp 1269 2738 2738
intro 17701
intro 17702
mp 1271 2738 17703
intro 17704
dne 17705
mp 1269 17700 17706
intro 17707
mp 1263 2738 2738
intro 17709
intro 17710
mp 1271 2738 17711
intro 17712
dne 17713
mp 1263 17708 17714
intro 17715
mp 1272 2738 2738
intro 17717
intro 17718
mp 1274 2738 17719
intro 17720
dne 17721
mp 1272 17716 17722
intro 17723
mp 447 2738 2738
intro 17725
intro 17726
mp 1274 2738 17727
intro 17728
dne 17729
mp 447 17724 17730
intro 17731
mp 1275 17732 2738
mp 17348 2738 17733
intro 17734
gen 17735
mp 1277 17312 17736
intro 17737
dne 17738
mp 17270 2738 17739
intro 17740
gen 17741
mp 1288 2738 17742
intro 17743
dne 17744
intro 17745
gen 17746
mp 17178 17234 17747
intro 17748
gen 17749
mp 1292 17139 17750
intro 17751
* 127 395
s 17753
+ 17754 1
= 17755 15139
imp 17756 89
all 17757
imp 17758 89
+ 15144 17753
= 17 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17759 17765
imp 17766 89
imp 17767 89
imp 15640 17768
imp 17769 89
imp 17770 89
imp 232 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
* 252 309
s 17780
+ 17781 1
= 17782 11862
imp 17783 89
all 17784
imp 17785 89
+ 11867 17780
= 17 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17786 17792
imp 17793 89
imp 17794 89
imp 15743 17795
imp 17796 89
imp 17797 89
imp 232 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
= 7 958
imp 17807 89
all 17808
imp 17809 89
* 1 958
+ 17811 5
= 395 17812
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 17810 17817
imp 17818 89
imp 17819 251
imp 11853 17820
all 17821
all 17822
imp 17823 89
imp 17794 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
all 17830
imp 1084 251
imp 11937 17832
all 17833
all 17834
imp 17835 89
imp 11956 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
= 511 1154
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
imp 1152 17849
imp 17850 89
imp 17851 251
imp 399 17852
all 17853
all 17854
imp 17855 89
imp 435 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
all 17864
all 17865
spec 1177 5 2738
spec 17866 1 17867
spec 1175 329 17868
spec 17844 10390 17869
* 395 400
s 17871
+ 17872 1
= 17873 11943
imp 17874 89
all 17875
imp 17876 89
+ 11948 17871
= 17 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
imp 17877 17883
imp 17884 89
imp 17885 89
imp 15856 17886
imp 17887 89
imp 17888 89
imp 232 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 14160 12420
all 17898
all 17899
* 309 511
s 17901
+ 17902 1
= 17903 14166
imp 17904 89
all 17905
imp 17906 89
+ 14171 17901
= 17 17908
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
imp 17907 17913
imp 17914 89
imp 17915 89
imp 17900 17916
imp 17917 89
imp 17918 89
imp 232 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
= 112 225
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 223 17932
imp 17933 89
= 252 244
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 242 17939
imp 17940 89
= 252 1677
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 1676 17946
imp 17947 89
imp 17941 17948
imp 11937 17949
all 17950
all 17951
= 112 17878
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
imp 17877 17957
imp 17958 89
imp 17959 89
imp 17952 17960
imp 17961 89
imp 17962 89
imp 17934 17963
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
spec 17925 5 2738
spec 17966 1 2738
= 217 4939
imp 17971 89
all 17972
imp 17973 89
* 1 4939
+ 17975 51
= 127 17976
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
imp 17974 17981
imp 17982 89
= 304 748
imp 17984 89
all 17985
imp 17986 89
= 304 4369
imp 17988 89
all 17989
imp 17990 89
= 7 4915
imp 17992 89
all 17993
imp 17994 89
* 1 4915
+ 17996 5
= 252 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17995 18002
imp 18003 89
= 7 5029
imp 18005 89
all 18006
imp 18007 89
* 1 5029
+ 18009 5
= 112 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18008 18015
imp 18016 89
imp 18004 18017
imp 17991 18018
spec 17822 0 2738
spec 18019 51 18020
spec 483 252 2738
mp 17987 18021 18022
mp 17983 18023 2738
mp 232 2738 18024
imp 3825 89
* 256 252
s 18027
= 514 18028
imp 18029 89
all 18030
imp 18031 89
* 1 18028
+ 18033 512
= 395 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18032 18039
imp 18040 89
+ 256 1
= 18042 2277
imp 18043 89
all 18044
imp 18045 89
= 1265 2020
imp 18047 89
all 18048
imp 18049 89
* 1264 395
s 18051
= 7 18052
imp 18053 89
all 18054
imp 18055 89
* 1 18052
+ 18057 5
= 309 18058
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 18056 18063
imp 18064 89
* 1264 127
s 18066
= 7 18067
imp 18068 89
all 18069
imp 18070 89
* 1 18067
+ 18072 5
= 252 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18071 18078
imp 18079 89
imp 18065 18080
imp 18050 18081
* 1 400
imp 1161 17819
imp 14160 18084
all 18085
spec 18086 6 2738
spec 18082 18083 18087
= 1265 6
imp 18089 89
all 18090
imp 18091 89
imp 4633 18092
spec 175 6 2738
spec 18093 309 18094
mp 1605 18095 2738
mp 18046 18088 18096
* 329 395
s 18098
= 7 18099
imp 18100 89
all 18101
imp 18102 89
* 1 18099
+ 18104 5
= 309 18105
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 18103 18110
imp 18111 89
= 1672 18052
imp 18113 89
all 18114
imp 18115 89
+ 18057 1670
= 309 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18116 18122
imp 18123 89
imp 18112 18124
imp 11352 18125
* 256 309
s 18127
= 12407 18128
imp 18129 89
all 18130
imp 18131 89
* 1 18128
+ 18133 12405
= 400 18134
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18132 18139
imp 18140 89
imp 1161 18141
imp 11529 18142
all 18143
spec 18144 5 2738
spec 18126 1 18145
mp 1605 18146 2738
all 18086
imp 14211 1194
all 18149
all 18150
= 330 2020
imp 18152 89
all 18153
imp 18154 89
imp 683 18112
imp 18155 18156
imp 18151 18157
= 169 3278
imp 18159 89
all 18160
imp 18161 89
* 168 511
s 18163
= 7 18164
imp 18165 89
all 18166
imp 18167 89
* 1 18164
+ 18169 5
= 1669 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18168 18175
imp 18176 89
imp 18177 1161
imp 18162 18178
all 18179
all 18180
imp 17819 1161
imp 14160 18182
imp 18181 18183
all 18184
* 168 1669
s 18186
= 7 18187
imp 18188 89
all 18189
imp 18190 89
* 1 18187
+ 18192 5
= 2154 18193
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 18191 18198
imp 18199 89
imp 18200 1193
imp 1069 18201
all 18202
all 18203
imp 1084 1193
imp 1201 18205
imp 18204 18206
all 18207
all 18208
* 168 2154
s 18210
= 7 18211
imp 18212 89
all 18213
imp 18214 89
* 1 18211
+ 18216 5
= 2012 18217
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 18215 18222
imp 18223 89
= 1669 1077
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 1075 18229
imp 18230 89
imp 18224 18231
imp 1069 18232
all 18233
all 18234
= 400 1125
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
imp 1123 18240
imp 18241 89
imp 18242 18177
imp 1201 18243
imp 18235 18244
all 18245
all 18246
all 18247
* 168 2012
s 18249
= 7 18250
imp 18251 89
all 18252
imp 18253 89
* 1 18250
+ 18255 5
= 2160 18256
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
imp 18254 18261
imp 18262 89
imp 18263 1084
imp 1069 18264
all 18265
all 18266
imp 1208 18200
imp 1201 18268
imp 18267 18269
all 18270
all 18271
all 18272
all 18273
= 2756 1186
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 1184 18279
imp 18280 89
imp 18281 1084
imp 1069 18282
all 18283
all 18284
= 2012 1077
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
imp 1075 18290
imp 18291 89
imp 1208 18292
imp 1201 18293
imp 18285 18294
all 18295
all 18296
all 18297
all 18298
all 18299
spec 1217 252 2738
spec 18300 127 18301
spec 18274 112 18302
spec 18248 17 18303
spec 18209 4369 18304
spec 18185 5 18305
spec 18158 1 18306
mp 18148 18307 2738
mp 11853 18308 2738
mp 251 18309 2738
mp 17819 18147 18310
mp 18041 18097 18311
intro 18312
= 25 400
imp 18314 89
all 18315
imp 18316 89
imp 1447 4633
imp 121 18318
spec 210 5 2738
spec 18319 309 18320
spec 6012 309 6013
mp 11853 18322 2738
mp 18317 18321 18323
mp 18026 18324 2738
mp 1605 18313 18325
mp 526 2738 18326
intro 18327
* 17 1669
s 18329
+ 18330 1
* 17140 127
s 18332
= 18331 18333
imp 18334 89
all 18335
imp 18336 89
* 1 18333
+ 18338 18329
= 252 18339
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
imp 18337 18344
imp 18345 89
subst 1406 5 309 2738 5924
* 14215 127
s 18348
= 1672 18349
imp 18350 89
all 18351
imp 18352 89
* 1 18349
+ 18354 1670
= 252 18355
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 18353 18360
imp 18361 89
* 2277 112
s 18363
= 7 18364
imp 18365 89
all 18366
imp 18367 89
* 1 18364
+ 18369 5
= 127 18370
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 18368 18375
imp 18376 89
= 4370 18364
imp 18378 89
all 18379
imp 18380 89
+ 18369 309
= 127 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 18381 18387
imp 18388 89
* 2020 127
s 18390
= 2278 18391
imp 18392 89
all 18393
imp 18394 89
* 1 18391
+ 18396 400
= 252 18397
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
imp 18395 18402
imp 18403 89
= 7 18391
imp 18405 89
all 18406
imp 18407 89
+ 18396 5
= 252 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18408 18414
imp 18415 89
imp 18416 6850
imp 18404 18417
* 2022 252
s 18419
= 169 18420
imp 18421 89
all 18422
imp 18423 89
* 1 18420
+ 18425 17
= 395 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18424 18431
imp 18432 89
= 7 18420
imp 18434 89
all 18435
imp 18436 89
+ 18425 5
= 395 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 18437 18443
imp 18444 89
imp 18445 104
imp 18433 18446
all 18447
= 169 18099
imp 18449 89
all 18450
imp 18451 89
+ 18104 17
= 309 18453
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 18452 18458
imp 18459 89
imp 18112 104
imp 18460 18461
all 18462
all 18463
= 400 664
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 662 18469
imp 18470 89
= 400 676
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 675 18476
imp 18477 89
imp 18478 104
imp 18471 18479
all 18480
all 18481
all 18482
spec 689 112 2738
spec 18483 17 18484
spec 18464 309 18485
spec 18448 395 18486
spec 18418 1 18487
* 2277 252
s 18489
= 4370 18490
imp 18491 89
all 18492
imp 18493 89
* 1 18490
+ 18495 309
= 395 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18494 18501
imp 18502 89
= 2278 2277
imp 18504 89
all 18505
imp 18506 89
= 2021 2020
imp 18508 89
all 18509
imp 18510 89
* 2020 395
s 18512
= 7 18513
imp 18514 89
all 18515
imp 18516 89
* 1 18513
+ 18518 5
= 309 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18517 18524
imp 18525 89
imp 18526 18416
imp 18511 18527
spec 18086 309 2738
spec 18528 395 18529
spec 92 4369 2738
mp 18507 18530 18531
mp 18503 18532 2738
mp 18389 18488 18533
= 169 1002
imp 18535 89
all 18536
imp 18537 89
* 1 1002
+ 18539 17
= 252 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18538 18545
imp 18546 89
subst 18547 5 309 2738 2738
mp 18377 18534 18548
subst 18362 395 1 18549 2738
subst 18346 309 5 18347 18550
mp 526 2738 18551
intro 18552
mp 18026 18328 18553
intro 18554
dne 18555
intro 18556
intro 18557
gen 18558
gen 18559
mp 15743 2738 18560
mp 17794 18561 2738
intro 18562
mp 17797 18025 18563
intro 18564
mp 17800 17970 18565
intro 18566
mp 17968 17969 18567
intro 18568
intro 18569
mp 17823 2738 2738
intro 18571
intro 18572
mp 17825 2738 18573
intro 18574
dne 18575
mp 17823 18570 18576
intro 18577
mp 17794 2738 2738
intro 18579
intro 18580
mp 17825 2738 18581
intro 18582
dne 18583
mp 17794 18578 18584
intro 18585
mp 17826 18586 2738
mp 17927 2738 18587
intro 18588
gen 18589
mp 17828 2738 18590
intro 18591
dne 18592
mp 17897 2738 18593
intro 18594
gen 18595
mp 17831 17870 18596
intro 18597
dne 18598
intro 18599
mp 435 2738 2738
intro 18601
intro 18602
mp 821 2738 18603
intro 18604
dne 18605
mp 435 18600 18606
intro 18607
mp 820 2738 2738
intro 18609
intro 18610
mp 821 2738 18611
intro 18612
dne 18613
mp 820 18608 18614
intro 18615
mp 822 2738 2738
intro 18617
intro 18618
mp 824 2738 18619
intro 18620
dne 18621
mp 822 18616 18622
intro 18623
mp 232 2738 2738
intro 18625
intro 18626
mp 824 2738 18627
intro 18628
dne 18629
mp 232 18624 18630
intro 18631
mp 825 18632 2738
mp 17806 2738 18633
intro 18634
gen 18635
mp 827 2738 18636
intro 18637
dne 18638
mp 17779 2738 18639
intro 18640
gen 18641
mp 830 2738 18642
intro 18643
dne 18644
intro 18645
gen 18646
gen 18647
gen 18648
mp 1249 17752 18649
intro 18650
* 329 309
s 18652
= 7 18653
imp 18654 89
all 18655
imp 18656 89
* 1 18653
+ 18658 5
= 400 18659
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
imp 18657 18664
imp 18665 89
imp 18666 89
all 18667
imp 1193 89
all 18669
imp 18670 89
= 1669 244
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 242 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
all 18681
spec 746 395 2738
spec 18682 252 18683
spec 18671 5 18684
= 169 18653
imp 18686 89
all 18687
imp 18688 89
+ 18658 17
= 400 18690
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
imp 18689 18695
imp 18696 89
* 420 400
s 18698
= 7 18699
imp 18700 89
all 18701
imp 18702 89
* 1 18699
+ 18704 5
= 511 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
imp 18703 18710
imp 18711 89
= 169 961
imp 18713 89
all 18714
imp 18715 89
* 1 961
+ 18717 17
= 395 18718
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
imp 18716 18723
imp 18724 89
= 7 961
imp 18726 89
all 18727
imp 18728 89
+ 18717 5
= 395 18730
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
imp 18729 18735
imp 18736 89
* 420 395
s 18738
= 169 18739
imp 18740 89
all 18741
imp 18742 89
* 1 18739
+ 18744 17
= 309 18745
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
imp 18743 18750
imp 18751 89
= 7 18739
imp 18753 89
all 18754
imp 18755 89
+ 18744 5
= 309 18757
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
imp 18756 18762
imp 18763 89
imp 18764 104
imp 18752 18765
* 531 309
s 18767
= 169 18768
imp 18769 89
all 18770
imp 18771 89
* 1 18768
+ 18773 17
= 400 18774
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
imp 18772 18779
imp 18780 89
= 7 18768
imp 18782 89
all 18783
imp 18784 89
+ 18773 5
= 400 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18785 18791
imp 18792 89
imp 18793 104
imp 18781 18794
all 18795
* 329 400
s 18797
= 169 18798
imp 18799 89
all 18800
imp 18801 89
* 1 18798
+ 18803 17
= 511 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 18802 18809
imp 18810 89
= 7 18798
imp 18812 89
all 18813
imp 18814 89
+ 18803 5
= 511 18816
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 18815 18821
imp 18822 89
imp 18823 104
imp 18811 18824
all 18825
all 18826
= 1669 664
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 662 18832
imp 18833 89
= 1669 676
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
imp 675 18839
imp 18840 89
imp 18841 104
imp 18834 18842
all 18843
all 18844
all 18845
spec 689 252 2738
spec 18846 127 18847
spec 18827 17 18848
spec 18796 1 18849
spec 18766 5 18850
imp 18712 18764
imp 16191 18852
imp 399 18178
all 18854
spec 18855 17 2738
spec 18853 1 18856
mp 16183 18857 2738
mp 18666 18858 2738
mp 18737 18851 18859
mp 18725 18860 2738
subst 18712 1 5 18861 2738
mp 18697 2738 18862
intro 18863
gen 18864
mp 18668 18685 18865
intro 18866
dne 18867
intro 18868
intro 18869
intro 18870
gen 18871
gen 18872
gen 18873
gen 18874
gen 18875
gen 18876
gen 18877
mp 1218 18651 18878
intro 18879
imp 562 908
imp 308 18881
all 18882
+ 252 17
+ 18884 1
= 18885 5
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
imp 18883 18890
imp 18891 89
imp 18892 89
imp 308 18893
imp 18894 89
imp 18895 89
all 18896
+ 395 112
+ 18898 1
= 18899 5
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 911 18904
imp 18905 89
imp 18906 89
imp 308 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
spec 921 113 2738
spec 18912 5 18913
imp 1193 251
imp 510 18915
all 18916
all 18917
imp 18918 89
imp 1522 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 1161 1132
imp 399 18928
all 18929
all 18930
imp 18931 89
all 18932
imp 1716 908
imp 308 18934
all 18935
imp 1193 1132
imp 510 18937
all 18938
all 18939
imp 18940 89
all 18941
imp 18942 89
imp 12308 18943
imp 18936 18944
imp 308 18945
= 10297 5
imp 18947 89
all 18948
imp 18949 89
imp 18177 1132
imp 1069 18951
all 18952
all 18953
imp 18954 89
all 18955
imp 18956 89
imp 18950 18957
imp 911 18958
imp 308 18959
all 18960
= 10308 5
imp 18962 89
all 18963
imp 18964 89
= 2154 1077
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 1075 18970
imp 18971 89
imp 18972 1132
imp 1069 18973
all 18974
all 18975
imp 18976 89
all 18977
imp 18978 89
imp 18965 18979
imp 911 18980
imp 308 18981
all 18982
all 18983
spec 1145 127 2738
spec 18984 112 18985
spec 18961 17 18986
spec 18946 1 18987
mp 308 18988 2738
mp 18883 18989 2738
= 1661 18884
imp 18991 89
all 18992
imp 18993 89
= 10222 18898
imp 18995 89
all 18996
imp 18997 89
imp 18903 12308
imp 18998 18999
= 10297 17
imp 19001 89
all 19002
imp 19003 89
imp 108 18950
imp 19004 19005
all 19006
spec 125 127 2738
spec 19007 13453 19008
spec 19000 1 19009
= 13453 13453
spec 18992 5 2738
refl 13453
law 19013
mp 19011 19012 19014
intro 19015
mp 18994 19010 19016
mp 18889 19017 2738
mp 5020 18990 19018
imp 18177 251
imp 1605 19020
all 19021
all 19022
imp 19023 89
imp 1926 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
* 531 112
s 19033
= 563 19034
imp 19035 89
all 19036
imp 19037 89
* 1 19034
+ 19039 127
= 5 19040
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
imp 19038 19045
imp 19046 89
= 127 17812
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 17810 19052
imp 19053 89
= 112 17812
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 17810 19059
imp 19060 89
imp 19054 19061
imp 510 19062
all 19063
all 19064
imp 19065 89
imp 19047 19066
imp 19067 89
imp 19068 89
all 19069
imp 1716 993
imp 308 19071
all 19072
imp 11582 1055
imp 308 19074
all 19075
* 748 127
s 19077
= 169 19078
imp 19079 89
all 19080
imp 19081 89
* 1 19078
+ 19083 17
= 5 19084
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
imp 19082 19089
imp 19090 89
= 252 1077
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
imp 1075 19096
imp 19097 89
imp 19098 1091
imp 1605 19099
all 19100
all 19101
imp 19102 89
imp 19091 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 451 19108
imp 19076 19109
imp 499 19110
imp 451 949
imp 308 19112
all 19113
= 5 18718
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 18716 19119
imp 19120 89
= 395 1154
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 1152 19126
imp 19127 89
= 112 1154
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
imp 1152 19133
imp 19134 89
imp 19128 19135
imp 1069 19136
all 19137
all 19138
imp 19139 89
imp 19121 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 562 19145
imp 19114 19146
imp 945 19147
all 19148
spec 1107 1 2738
spec 1106 5 19150
spec 19149 112 19151
spec 19111 17 19152
mp 387 19153 2738
mp 19073 19154 2738
= 18899 17
imp 19156 89
all 19157
imp 19158 89
= 113 18898
imp 19160 89
all 19161
imp 19162 89
+ 309 127
= 128 19164
imp 19165 89
all 19166
imp 19167 89
+ 19164 1
= 19169 5
imp 19170 89
all 19171
imp 19172 89
imp 19173 1117
imp 19168 19174
spec 12317 18884 12318
spec 19175 5 19176
+ 17 252
= 19178 18884
spec 19161 252 2738
spec 13492 252 13493
mp 19179 19180 19181
intro 19182
mp 19163 19177 19183
mp 19159 19184 2738
mp 117 19155 19185
imp 18200 251
imp 6033 19187
all 19188
all 19189
imp 19190 89
imp 11499 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
spec 19197 1 2738
imp 1193 19061
imp 510 19201
all 19202
all 19203
imp 19204 89
imp 19047 19205
imp 19206 89
spec 19027 17 2738
mp 19047 2738 2738
= 252 18105
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
imp 18103 19214
imp 19215 89
= 127 18105
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 18103 19221
imp 19222 89
imp 19216 19223
imp 11333 19224
= 252 1154
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
imp 1152 19230
imp 19231 89
imp 19128 19232
imp 6033 19233
all 19234
spec 19235 5 2738
spec 19225 1 19236
mp 510 19237 2738
* 329 511
s 19239
= 7 19240
imp 19241 89
all 19242
imp 19243 89
* 1 19240
+ 19245 5
= 1669 19246
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
imp 19244 19251
imp 19252 89
imp 19253 19216
imp 11333 19254
imp 18200 19128
imp 6033 19256
all 19257
spec 19258 5 2738
spec 19255 1 19259
mp 510 19260 2738
mp 1193 19261 2738
mp 19054 19238 19262
intro 19263
intro 19264
gen 19265
gen 19266
mp 19204 19209 19267
intro 19268
mp 19207 19208 19269
intro 19270
mp 19029 19200 19271
intro 19272
intro 19273
mp 19065 2738 2738
intro 19275
intro 19276
mp 19067 2738 19277
intro 19278
dne 19279
mp 19065 19274 19280
intro 19281
intro 19209
intro 19283
mp 19067 2738 19284
intro 19285
dne 19286
mp 19047 19282 19287
intro 19288
mp 19068 19289 2738
mp 19199 2738 19290
intro 19291
gen 19292
mp 19070 19186 19293
intro 19294
dne 19295
mp 19032 2738 19296
intro 19297
gen 19298
mp 18933 19019 19299
intro 19300
dne 19301
intro 19302
mp 18889 2738 2738
intro 19304
intro 19305
mp 18891 2738 19306
intro 19307
dne 19308
mp 18889 19303 19309
intro 19310
mp 18883 2738 2738
intro 19312
intro 19313
mp 18891 2738 19314
intro 19315
dne 19316
mp 18883 19311 19317
intro 19318
mp 18892 2738 2738
intro 19320
intro 19321
mp 18894 2738 19322
intro 19323
dne 19324
mp 18892 19319 19325
intro 19326
mp 308 2738 2738
intro 19328
intro 19329
mp 18894 2738 19330
intro 19331
dne 19332
mp 308 19327 19333
intro 19334
mp 18895 19335 2738
mp 18927 2738 19336
intro 19337
gen 19338
mp 18897 18914 19339
intro 19340
dne 19341
gen 19342
gen 19343
gen 19344
gen 19345
mp 1178 18880 19346
intro 19347
imp 1161 19061
imp 6537 19349
all 19350
all 19351
imp 19352 89
all 19353
imp 19354 89
imp 451 19355
all 19356
= 25 17
imp 19358 89
all 19359
imp 19360 89
spec 19356 5 2738
spec 92 5 2738
mp 19361 19362 19363
intro 19364
= 169 420
imp 19366 89
all 19367
imp 19368 89
imp 19369 19349
all 19370
all 19371
imp 19372 89
all 19373
imp 19374 89
imp 1000 19375
imp 19356 19376
all 19377
= 2 17
imp 19379 89
all 19380
imp 19381 89
imp 236 1133
all 19383
all 19384
imp 19385 89
all 19386
imp 19387 89
imp 19382 19388
ind 19356
= 0 244
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 242 19395
imp 19396 89
imp 17819 19397
imp 236 19398
all 19399
all 19400
spec 19386 0 2738
= 169 17
imp 19403 89
all 19404
imp 19405 89
spec 181 5 2738
= 330 0
imp 19408 89
all 19409
imp 19410 89
imp 97 4633
imp 19411 19412
= 563 17
imp 19414 89
all 19415
imp 19416 89
imp 108 1746
imp 19417 19418
all 19419
spec 125 6 2738
spec 19420 0 19421
spec 19413 5 19422
mp 236 19423 2738
spec 97 5 2738
mp 19382 19424 19425
mp 19406 19407 19426
intro 19427
dne 19428
intro 19429
intro 19430
gen 19431
gen 19432
mp 19401 19402 19433
intro 19434
intro 19435
mp 19389 19390 19436
mp 451 2738 2738
= 169 531
imp 19439 89
all 19440
imp 19441 89
imp 1193 1091
imp 19442 19443
all 19444
all 19445
imp 19446 89
all 19447
imp 19448 89
imp 18112 89
all 19450
imp 1161 89
all 19452
imp 19453 89
= 511 244
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 242 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
all 19464
spec 746 252 2738
spec 19465 127 19466
spec 19454 5 19467
imp 18177 19135
imp 752 19469
all 19470
all 19471
imp 19472 89
all 19473
imp 19474 89
* 420 252
s 19476
= 169 19477
imp 19478 89
all 19479
imp 19480 89
* 1 19477
+ 19482 17
= 5 19483
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
imp 19481 19488
imp 19489 89
imp 19232 19135
imp 399 19491
all 19492
all 19493
imp 19494 89
imp 19490 19495
imp 19496 89
imp 19497 89
all 19498
= 59 395
imp 19500 89
all 19501
imp 19502 89
imp 1716 19503
imp 308 19504
all 19505
* 531 395
s 19507
= 169 19508
imp 19509 89
all 19510
imp 19511 89
* 1 19508
+ 19513 17
= 5 19514
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 19512 19519
imp 19520 89
= 395 1186
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 1184 19526
imp 19527 89
= 112 1186
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
imp 1184 19533
imp 19534 89
imp 19528 19535
imp 510 19536
all 19537
all 19538
imp 19539 89
imp 19521 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 1716 19545
imp 19506 19546
imp 1647 19547
= 59 309
imp 19549 89
all 19550
imp 19551 89
imp 451 19552
imp 308 19553
all 19554
= 5 18690
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 18689 19560
imp 19561 89
= 309 18170
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
imp 18168 19567
imp 19568 89
= 112 18170
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 18168 19574
imp 19575 89
imp 19569 19576
imp 1069 19577
all 19578
all 19579
imp 19580 89
imp 19562 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 11582 19586
imp 19555 19587
imp 2307 19588
all 19589
= 400 1077
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 1075 19595
imp 19596 89
imp 19597 1091
imp 1069 19598
all 19599
all 19600
imp 19601 89
imp 1065 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 451 19607
imp 1058 19608
imp 499 19609
all 19610
all 19611
spec 1107 5 2738
spec 19612 112 19613
spec 19590 17 19614
spec 19548 1 19615
mp 945 19616 2738
imp 11607 19503
imp 308 19618
spec 19619 1 2738
mp 308 19620 2738
imp 5020 108
imp 12542 19622
spec 124 112 17685
spec 19623 252 19624
mp 562 19625 2738
mp 12304 19626 2738
mp 11582 19621 19627
intro 19628
intro 19629
gen 19630
mp 952 19617 19631
= 10297 127
imp 19633 89
all 19634
imp 19635 89
imp 18965 108
imp 18317 19637
spec 124 395 17685
spec 19638 112 19639
* 420 309
s 19641
= 7 19642
imp 19643 89
all 19644
imp 19645 89
* 1 19642
+ 19647 5
= 400 19648
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
imp 19646 19653
imp 19654 89
imp 19655 12001
imp 1193 12044
all 19657
= 8 1669
imp 19659 89
all 19660
imp 19661 89
imp 18678 19662
all 19663
all 19664
spec 1112 395 2738
spec 19665 252 19666
spec 19658 17 19667
spec 19656 1 19668
mp 18112 19669 2738
mp 11607 19640 19670
mp 19636 19671 2738
mp 562 19632 19672
imp 18200 19535
imp 15133 19674
all 19675
all 19676
imp 19677 89
all 19678
imp 19679 89
spec 19678 1 2738
imp 3513 89
= 330 309
imp 19683 89
all 19684
imp 19685 89
= 395 18816
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
imp 18815 19691
imp 19692 89
= 127 18816
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
imp 18815 19698
imp 19699 89
imp 19693 19700
imp 19686 19701
= 252 18170
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 18168 19707
imp 19708 89
imp 19569 19709
imp 1605 19710
all 19711
spec 19712 5 2738
spec 19702 1 19713
mp 399 19714 2738
* 329 1669
s 19716
= 7 19717
imp 19718 89
all 19719
imp 19720 89
* 1 19717
+ 19722 5
= 2154 19723
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 19721 19728
imp 19729 89
imp 19730 19693
imp 19686 19731
imp 18224 19569
imp 1605 19733
all 19734
spec 19735 5 2738
spec 19732 1 19736
mp 399 19737 2738
mp 18177 19738 2738
mp 19232 19715 19739
intro 19740
spec 18319 252 18320
spec 6012 252 6013
mp 752 19743 2738
mp 12328 19742 19744
mp 19682 19745 2738
mp 399 19741 19746
mp 19135 2738 19747
intro 19748
* 6 400
s 19750
= 169 19751
imp 19752 89
all 19753
imp 19754 89
* 1 19751
+ 19756 17
= 127 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
imp 19755 19762
imp 19763 89
subst 1406 5 252 2738 5924
* 748 511
s 19766
= 7 19767
imp 19768 89
all 19769
imp 19770 89
* 1 19767
+ 19772 5
= 1669 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19771 19778
imp 19779 89
* 4369 400
s 19781
= 7 19782
imp 19783 89
all 19784
imp 19785 89
* 1 19782
+ 19787 5
= 127 19788
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 19786 19793
imp 19794 89
= 563 19767
imp 19796 89
all 19797
imp 19798 89
+ 19772 127
= 1669 19800
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 19799 19805
imp 19806 89
* 4369 1669
s 19808
= 1717 19809
imp 19810 89
all 19811
imp 19812 89
* 1 19809
+ 19814 252
= 2154 19815
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
imp 19813 19820
imp 19821 89
= 7 19809
imp 19823 89
all 19824
imp 19825 89
+ 19814 5
= 2154 19827
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
imp 19826 19832
imp 19833 89
imp 19834 4870
imp 19822 19835
* 2277 2154
s 19837
= 169 19838
imp 19839 89
all 19840
imp 19841 89
* 1 19838
+ 19843 17
= 2012 19844
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 19842 19849
imp 19850 89
= 7 19838
imp 19852 89
all 19853
imp 19854 89
+ 19843 5
= 2012 19856
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
imp 19855 19861
imp 19862 89
imp 19863 104
imp 19851 19864
all 19865
* 329 2012
s 19867
= 169 19868
imp 19869 89
all 19870
imp 19871 89
* 1 19868
+ 19873 17
= 2160 19874
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
imp 19872 19879
imp 19880 89
= 7 19868
imp 19882 89
all 19883
imp 19884 89
+ 19873 5
= 2160 19886
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 19885 19891
imp 19892 89
imp 19893 104
imp 19881 19894
all 19895
all 19896
= 2756 664
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 662 19902
imp 19903 89
= 2756 676
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
imp 675 19909
imp 19910 89
imp 19911 104
imp 19904 19912
all 19913
all 19914
all 19915
spec 689 511 2738
spec 19916 400 19917
spec 19897 252 19918
spec 19866 112 19919
spec 19836 1 19920
mp 19807 19921 2738
mp 19780 19922 2738
subst 19795 112 1 19923 2738
intro 19924
* 6 1669
s 19926
= 169 19927
imp 19928 89
all 19929
imp 19930 89
* 1 19927
+ 19932 17
= 2154 19933
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
imp 19931 19938
imp 19939 89
refl 252
law 19941
subst 4775 252 5 19765 19942
subst 19940 5 252 19943 2738
mp 19780 19925 19944
subst 19764 252 5 19765 19945
mp 19135 2738 19946
intro 19947
mp 19682 19749 19948
intro 19949
dne 19950
intro 19951
intro 19952
gen 19953
gen 19954
mp 19472 19681 19955
intro 19956
intro 19957
mp 19494 2738 2738
intro 19959
intro 19960
mp 19496 2738 19961
intro 19962
dne 19963
mp 19494 19958 19964
intro 19965
mp 19490 2738 2738
intro 19967
intro 19968
mp 19496 2738 19969
intro 19970
dne 19971
mp 19490 19966 19972
intro 19973
mp 19497 19974 2738
mp 19680 2738 19975
intro 19976
gen 19977
mp 19499 19673 19978
intro 19979
dne 19980
mp 19475 2738 19981
intro 19982
gen 19983
mp 19451 19468 19984
intro 19985
dne 19986
mp 19449 2738 19987
intro 19988
gen 19989
mp 19354 19438 19990
intro 19991
dne 19992
intro 19993
= 25 168
imp 19995 89
all 19996
imp 19997 89
imp 186 108
imp 19998 19999
spec 124 193 17685
spec 20000 17 20001
spec 102 1 2738
mp 102 20002 20003
mp 1000 20004 2738
mp 451 19994 20005
intro 20006
intro 20007
gen 20008
mp 19378 19437 20009
mp 19357 19365 20010
intro 20011
intro 20012
intro 20013
gen 20014
gen 20015
gen 20016
gen 20017
mp 1146 19348 20018
intro 20019
mp 248 2738 2738
intro 20021
intro 20022
mp 250 2738 20023
intro 20024
dne 20025
+ 5 243
= 20027 127
spec 12540 243 2738
* 5 658
+ 17 20030
= 20031 1
subst 4696 127 244 2738 12375
spec 10024 243 10025
subst 20032 244 127 20033 20034
mp 20028 20029 20035
intro 20036
mp 12542 2738 20037
intro 20038
gen 20039
mp 247 20026 20040
intro 20041
dne 20042
intro 20043
gen 20044
gen 20045
gen 20046
gen 20047
mp 1113 20020 20048
intro 20049
s 16444
* 20051 1
* 19477 17
s 20053
= 20052 20054
imp 20055 89
all 20056
imp 20057 89
imp 1360 20058
all 20059
imp 20060 89
all 20061
imp 204 949
imp 308 20063
all 20064
* 6 395
s 20066
* 20067 1
* 18099 17
s 20069
= 20068 20070
imp 20071 89
all 20072
imp 20073 89
imp 1000 20074
all 20075
imp 20076 89
all 20077
imp 20078 89
imp 20065 20079
imp 945 20080
spec 1017 17 2738
spec 20081 5 20082
mp 499 20083 2738
mp 1058 20084 2738
= 330 19477
imp 20086 89
all 20087
imp 20088 89
+ 19482 112
= 5 20090
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 20089 20095
imp 20096 89
imp 1161 19135
imp 399 20098
all 20099
all 20100
imp 20101 89
imp 20097 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
* 658 5
s 20108
* 657 252
+ 20110 17
* 20109 20111
+ 252 20112
= 20113 664
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 662 20118
imp 20119 89
* 19508 112
s 20121
* 19507 309
+ 20123 127
* 20122 20124
+ 309 20125
= 20126 1077
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 1075 20131
imp 20132 89
imp 1084 20133
imp 1069 20134
all 20135
all 20136
imp 20137 89
imp 20120 20138
imp 20139 89
s 643
* 237 127
+ 20142 5
* 20141 20143
+ 127 20144
spec 20105 20145 2738
= 25 657
imp 20147 89
all 20148
imp 20149 89
imp 121 6011
spec 175 5 2738
spec 20151 237 20152
= 128 657
imp 20154 89
all 20155
imp 20156 89
= 25 127
imp 20158 89
all 20159
imp 20160 89
imp 5020 121
imp 12258 20162
spec 12918 112 12919
spec 20163 237 20164
mp 20161 20165 2738
+ 4914 1
= 20167 657
imp 20168 89
all 20169
imp 20170 89
= 128 4914
imp 20172 89
all 20173
imp 20174 89
= 1661 4925
imp 20176 89
all 20177
imp 20178 89
= 5561 5
imp 20180 89
all 20181
imp 20182 89
imp 20183 5020
imp 20179 20184
= 10222 17
imp 20186 89
all 20187
imp 20188 89
imp 108 12308
imp 20189 20190
all 20191
spec 125 112 2738
spec 20192 4938 20193
spec 20185 237 20194
= 112 4938
imp 4870 5020
spec 110 112 2738
spec 20197 4938 20198
= 1 4914
refl 4938
law 20201
subst 20200 4938 112 4975 20202
mp 20196 20199 20203
mp 20175 20195 20204
= 5561 421
imp 20206 89
all 20207
imp 20208 89
imp 5020 20209
imp 16330 20210
= 304 531
imp 20212 89
all 20213
imp 20214 89
= 5648 532
imp 20216 89
all 20217
imp 20218 89
imp 108 20219
imp 20215 20220
all 20221
= 5648 148
imp 20223 89
all 20224
imp 20225 89
imp 108 20226
imp 499 20227
all 20228
all 20229
spec 157 51 2738
spec 20230 168 20231
spec 20222 112 20232
spec 20211 112 20233
spec 483 17 2738
mp 16326 20234 20235
mp 5016 20236 5074
mp 20171 20205 20237
mp 20157 20166 20238
mp 20150 20153 20239
mp 662 2738 20240
* 1 20143
+ 20242 127
* 20243 238
+ 20244 5
= 20145 20245
spec 20115 20243 2738
s 1032
* 20248 20111
+ 252 20249
* 1 20111
+ 20251 252
* 20252 658
+ 20253 17
= 20250 20254
* 19477 1
s 20256
* 19476 395
+ 20258 5
* 20257 20259
+ 395 20260
* 1 20259
+ 20262 395
* 20263 19477
+ 20264 5
= 20261 20265
all 20266
* 19508 1
s 20268
* 19507 17
+ 20270 5
* 20269 20271
+ 17 20272
* 1 20271
+ 20274 17
* 20275 19508
+ 20276 5
= 20273 20277
all 20278
all 20279
spec 1030 237 2738
spec 20280 127 20281
spec 20267 5 20282
spec 20255 1 20283
mp 20246 20247 20284
intro 20285
mp 20117 20241 20286
intro 20287
mp 20120 2738 20288
* 1071 1
= 20290 20125
imp 20291 89
all 20292
imp 20293 89
* 18653 1
= 20295 5
imp 20296 89
all 20297
imp 20298 89
+ 400 5
= 20300 18690
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 18689 20305
imp 20306 89
imp 20299 20307
imp 18697 20308
+ 20258 112
* 20054 20310
= 169 18699
imp 20312 89
all 20313
imp 20314 89
+ 18704 17
= 511 20316
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
imp 20315 20321
imp 20322 89
* 18699 1
= 20324 5
imp 20325 89
all 20326
imp 20327 89
+ 511 5
= 20329 20316
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
imp 20315 20334
imp 20335 89
imp 20328 20336
imp 20323 20337
all 20338
= 169 19240
imp 20340 89
all 20341
imp 20342 89
+ 19245 17
= 1669 20344
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
imp 20343 20349
imp 20350 89
* 19240 1
= 20352 5
imp 20353 89
all 20354
imp 20355 89
+ 1669 5
= 20357 20344
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 20343 20362
imp 20363 89
imp 20356 20364
imp 20351 20365
all 20366
all 20367
= 2154 664
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
imp 662 20373
imp 20374 89
+ 2154 5
= 20376 664
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 662 20381
imp 20382 89
imp 1036 20383
imp 20375 20384
all 20385
all 20386
all 20387
spec 1050 395 2738
spec 20388 252 20389
spec 20368 5 20390
spec 20339 1 20391
spec 20309 20311 20392
mp 1084 20393 2738
= 20290 20122
imp 20395 89
all 20396
imp 20397 89
* 748 309
s 20399
* 20400 127
s 20401
= 20295 20402
imp 20403 89
all 20404
imp 20405 89
* 20402 5
= 20295 20407
imp 20408 89
all 20409
imp 20410 89
imp 20406 20411
= 20324 17
imp 20413 89
all 20414
imp 20415 89
= 20324 69
imp 20417 89
all 20418
imp 20419 89
imp 20416 20420
all 20421
spec 893 20051 2738
spec 20422 20054 20423
spec 20412 20310 20424
* 6 309
s 20426
* 20427 1
= 20428 20402
imp 20429 89
all 20430
imp 20431 89
imp 6183 20432
spec 20433 5 2738
mp 1069 20434 2738
mp 20398 20425 20435
mp 20294 20394 20436
intro 20437
intro 20438
gen 20439
gen 20440
mp 20137 20289 20441
intro 20442
mp 20140 20146 20443
intro 20444
mp 20107 2738 20445
intro 20446
gen 20447
mp 20062 20085 20448
intro 20449
dne 20450
intro 20451
intro 20452
intro 20453
gen 20454
gen 20455
gen 20456
gen 20457
mp 1108 20050 20458
intro 20459
mp 662 2738 2738
intro 20461
intro 20462
mp 670 2738 20463
intro 20464
dne 20465
mp 662 2738 20466
mp 668 2738 2738
intro 20468
intro 20469
mp 670 2738 20470
intro 20471
dne 20472
+ 395 17
= 20474 20090
imp 20475 89
all 20476
imp 20477 89
= 20256 17
imp 20479 89
all 20480
+ 309 112
+ 19513 127
= 20482 20483
imp 20484 89
all 20485
imp 20486 89
* 8 19477
+ 20488 112
= 20474 20489
spec 20485 8 2738
* 18 19508
+ 20492 127
= 13491 20493
* 5 19477
+ 20495 112
subst 3369 395 20496 2738 8088
* 17 19508
+ 20498 127
+ 20499 1
= 20500 20493
* 19508 5
= 1 20502
refl 20256
law 20504
subst 20503 20256 17 2738 20505
subst 1387 17 20256 20506 15897
+ 20499 20502
= 20508 1
* 1 10357
* 5 10357
+ 253 112
+ 20511 20512
+ 5 20513
+ 9999 20514
+ 20510 20515
+ 1 20516
= 1 20493
= 20493 1
+ 20511 253
+ 5 20520
+ 9999 20521
+ 20510 20522
+ 1 20523
+ 20524 112
* 5 10364
* 17 10364
+ 20527 15888
+ 17 20528
+ 691 20529
+ 20526 20530
+ 5 20531
+ 20532 127
= 20533 1
+ 20523 112
+ 1 20535
+ 20531 127
+ 5 20537
= 20538 8
= 20537 1
+ 20522 112
+ 20510 20541
+ 20530 127
+ 20526 20543
+ 20526 1
= 20544 20545
= 20543 1
+ 20521 112
+ 9999 20548
+ 20529 127
+ 691 20550
= 20551 10007
= 20550 1
+ 20520 112
+ 5 20554
+ 20528 127
+ 17 20556
= 20557 25
+ 20528 1
+ 15888 1
+ 20527 20560
= 20559 20561
* 112 10491
+ 20563 5
+ 20564 1
+ 20563 8
= 20565 20566
all 20567
spec 23 20511 2738
spec 20568 253 20569
spec 20562 112 20570
refl 20555
law 20572
subst 20558 20554 20513 20571 20573
+ 20529 1
+ 17 20559
= 20575 20576
+ 112 8
= 159 20578
all 20579
spec 23 5 2738
spec 20580 20520 20581
spec 20577 112 20582
subst 20553 20555 20514 20574 20583
refl 20549
law 20585
subst 20552 20548 20514 20584 20586
+ 20530 1
+ 691 20575
= 20588 20589
spec 10079 20521 10080
spec 20590 112 20591
subst 20547 20549 20515 20587 20592
refl 20542
law 20594
subst 20546 20541 20515 20593 20595
+ 20531 1
+ 20526 20588
= 20597 20598
* 17 10491
+ 20600 5
+ 20601 1
+ 20600 8
= 20602 20603
all 20604
spec 23 20510 2738
spec 20605 20522 20606
spec 20599 112 20607
subst 20540 20542 20516 20596 20608
refl 20536
law 20610
subst 20539 20535 20516 20609 20611
+ 20532 1
+ 5 20597
= 20613 20614
spec 23 1 2738
spec 22 20523 20616
spec 20615 112 20617
subst 20534 20536 20517 20612 20618
= 20493 4951
= 20492 1
+ 10357 252
+ 51 20622
* 13 20623
+ 5 17
+ 10364 395
+ 51 20626
* 20625 20627
= 20628 1
+ 20510 9999
+ 1 20630
+ 20631 20521
+ 20526 691
+ 5 20633
+ 20634 20529
= 20635 1
+ 20630 20521
+ 1 20637
+ 20633 20529
+ 5 20639
= 20640 8
+ 20633 1
+ 20526 10007
= 20642 20643
spec 20605 9999 20606
spec 20644 20521 20645
refl 20638
law 20647
subst 20641 20637 20523 20646 20648
+ 20634 1
+ 5 20642
= 20650 20651
spec 22 20630 20616
spec 20652 20521 20653
subst 20636 20638 20524 20649 20654
* 1 20623
* 5 20623
+ 20656 20657
* 5 20627
* 17 20627
+ 20659 20660
= 20661 1
+ 20631 20657
+ 20634 20660
= 20664 20650
= 20660 1
* 5 51
* 5 20622
+ 20667 20668
* 17 20626
+ 11761 20670
= 20671 1
+ 5 20668
+ 17 20670
= 20674 25
+ 10364 1
* 17 20676
+ 20527 70
= 20677 20678
* 112 8
+ 148 882
= 20680 20681
all 20682
spec 74 5 2738
spec 20683 10357 20684
spec 20679 252 20685
refl 20673
law 20687
subst 20675 20668 20520 20686 20688
+ 1 20670
= 20671 20690
refl 20669
law 20692
subst 20691 20667 5 15081 20693
subst 20672 20673 20521 20689 20694
* 17 304
+ 11761 70
= 20696 20697
spec 20683 51 20684
spec 20698 20622 20699
subst 20666 20669 20521 20695 20700
refl 20663
law 20702
subst 20665 20657 20521 20701 20703
+ 1 20660
= 20661 20705
= 20659 1
* 1 20622
+ 52 20708
* 5 20626
+ 20667 20710
= 20711 1
+ 1 20708
+ 5 20710
= 20714 8
* 5 20676
+ 20526 59
= 20716 20717
spec 74 1 2738
spec 73 10357 20719
spec 20718 252 20720
refl 20713
law 20722
subst 20715 20708 20630 20721 20723
+ 1 20710
= 20711 20725
spec 53 1 2738
refl 20709
law 20728
subst 20726 52 1 20727 20729
subst 20712 20713 20631 20724 20730
* 5 304
+ 20667 59
= 20732 20733
spec 73 51 20719
spec 20734 20622 20735
subst 20707 20709 20631 20731 20736
refl 20658
law 20738
subst 20706 20656 20631 20737 20739
subst 20662 20663 20632 20704 20740
* 20625 1
+ 59 70
= 20742 20743
spec 80 1 2738
spec 79 5 20745
spec 20744 20623 20746
subst 20629 20658 20632 20741 20747
subst 20629 20632 20524 20655 20748
* 13 19477
* 20625 19508
= 20751 20742
= 19508 1
+ 20622 51
+ 20626 51
= 20755 1
+ 51 252
+ 10357 20757
+ 10364 304
+ 51 20676
= 20759 20760
+ 10491 8
+ 10491 1
+ 5 20763
= 20762 20764
all 20765
spec 34 10357 2738
spec 20766 51 20767
spec 20761 252 20768
+ 10357 15418
+ 395 51
+ 10364 20771
= 20772 20676
spec 10224 51 10225
refl 20770
law 20775
subst 20773 15418 20757 20774 20776
+ 20626 1
+ 10364 10222
= 20778 20779
+ 10491 5
+ 20781 1
= 20782 20762
all 20783
spec 23 10357 2738
spec 20784 252 20785
spec 20780 51 20786
subst 20756 20770 20758 20777 20787
subst 20756 20758 20623 20769 20788
s 20622
= 1 20755
+ 20622 0
s 20792
+ 20626 0
s 20794
= 20795 193
add0 20622
law 20797
refl 20793
law 20799
subst 20796 20792 20622 20798 20800
addS 20622 0
law 20802
subst 20756 20793 20790 20801 20803
refl 20754
law 20805
subst 20791 20754 20790 20804 20806
= 19508 193
= 19507 1
* 15405 252
* 20757 395
= 20811 1
+ 252 10357
spec 10224 10357 10225
+ 4925 10357
+ 4996 10364
+ 1 10364
= 20816 20817
refl 20815
law 20819
subst 20818 4925 252 5876 20820
* 20757 1
+ 55 9850
= 20822 20823
spec 11836 127 11837
spec 20824 252 20825
subst 20812 20815 20813 20821 20826
subst 20812 20813 20622 20814 20827
= 19507 10053
= 531 1
= 1 15418
= 15418 1
= 15006 193
refl 4961
law 20834
subst 20833 4960 127 5911 20835
addS 127 0
law 20837
subst 20832 4961 420 20836 20838
refl 4955
law 20840
subst 20831 4955 420 20839 20841
subst 20830 4955 15405 15421 20842
refl 19476
law 20844
subst 20829 420 15405 20843 20845
subst 20809 20810 20622 20828 20846
refl 19477
law 20848
subst 20808 19476 20622 20847 20849
subst 20753 20790 20754 20807 20850
subst 20753 20754 20623 20789 20851
refl 20750
law 20853
subst 20752 19477 20623 20852 20854
= 20492 19513
spec 10024 1 10025
refl 20488
law 20858
subst 20856 8 13 20857 20859
subst 20621 20750 20624 20855 20860
subst 20621 20624 20524 20749 20861
refl 20489
law 20863
subst 20620 20488 20524 20862 20864
subst 20519 20525 20517 20619 20865
subst 20518 20489 20517 20866 20864
+ 20514 20631
+ 15888 127
+ 20527 20869
+ 17 20870
+ 20871 20634
= 20872 1
+ 9999 20513
+ 20510 20874
+ 1 20875
+ 5 20876
+ 691 20870
+ 20526 20878
+ 5 20879
+ 17 20880
= 20881 1
+ 5 20875
+ 1 20883
+ 17 20879
+ 5 20885
= 20886 8
= 20885 1
+ 5 20874
+ 20510 20889
+ 17 20878
+ 20526 20891
= 20892 20545
+ 17 10007
= 20894 10074
+ 5 113
= 20578 20896
all 20897
spec 34 5 2738
spec 20898 9999 20899
spec 20895 20513 20900
refl 20890
law 20902
subst 20893 20889 20515 20901 20903
+ 17 20545
+ 20526 25
= 20905 20906
spec 20898 20510 20899
spec 20907 20874 20908
subst 20888 20890 20516 20904 20909
refl 20884
law 20911
subst 20887 20883 20516 20910 20912
spec 20898 1 20899
spec 32 20875 20914
subst 20882 20884 20517 20913 20915
+ 20513 20631
+ 5 20917
+ 20870 20634
+ 17 20919
= 20920 25
= 20919 1
+ 9999 20512
+ 20510 20923
+ 1 20924
+ 20511 20925
+ 691 20869
+ 20526 20927
+ 5 20928
+ 20527 20929
= 20930 1
+ 20511 20924
+ 1 20932
+ 20527 20928
+ 5 20934
= 20935 8
= 20934 1
+ 20511 20923
+ 20510 20938
+ 20527 20927
+ 20526 20940
= 20941 20545
+ 20527 10007
+ 20527 1
+ 691 20944
= 20943 20945
+ 20563 1
+ 5 20947
= 20566 20948
all 20949
spec 34 20511 2738
spec 20950 9999 20951
spec 20946 20512 20952
refl 20939
law 20954
subst 20942 20938 20874 20953 20955
+ 20527 20545
+ 20526 20944
= 20957 20958
spec 20950 20510 20951
spec 20959 20923 20960
subst 20937 20939 20875 20956 20961
refl 20933
law 20963
subst 20936 20932 20875 20962 20964
+ 20527 8
+ 5 20944
= 20966 20967
spec 20950 1 20951
spec 20968 20924 20969
subst 20931 20933 20876 20965 20970
+ 20512 20631
+ 20511 20972
+ 20869 20634
+ 20527 20974
= 20975 20944
= 20974 1
+ 9999 112
+ 20510 20978
+ 1 20979
+ 253 20980
+ 691 127
+ 20526 20982
+ 5 20983
+ 15888 20984
= 20985 1
+ 253 20979
+ 1 20987
+ 15888 20983
+ 5 20989
= 20990 8
= 20989 1
+ 253 20978
+ 20510 20993
+ 15888 20982
+ 20526 20995
= 20996 20545
+ 15888 10007
+ 691 20560
= 20998 20999
+ 16899 8
+ 16899 1
+ 5 21002
= 21001 21003
all 21004
spec 34 253 2738
spec 21005 9999 21006
spec 21000 112 21007
refl 20994
law 21009
subst 20997 20993 20923 21008 21010
+ 15888 20545
+ 20526 20560
= 21012 21013
spec 21005 20510 21006
spec 21014 20978 21015
subst 20992 20994 20924 21011 21016
refl 20988
law 21018
subst 20991 20987 20924 21017 21019
+ 15888 8
+ 5 20560
= 21021 21022
spec 21005 1 21006
spec 21023 20979 21024
subst 20986 20988 20925 21020 21025
+ 112 20631
+ 253 21027
+ 127 20634
+ 15888 21029
= 21030 20560
= 21029 1
+ 112 20630
+ 1 21033
+ 127 20633
+ 5 21035
= 21036 8
= 21035 1
+ 112 9999
+ 20510 21039
+ 127 691
+ 20526 21041
= 21042 20545
spec 4952 9999 4953
refl 21040
law 21045
subst 21043 21039 20978 21044 21046
+ 127 20545
+ 20526 128
= 21048 21049
+ 252 8
+ 5 1661
= 21051 21052
all 21053
spec 34 112 2738
spec 21054 20510 21055
spec 21050 9999 21056
subst 21038 21040 20979 21047 21057
refl 21034
law 21059
subst 21037 21033 20979 21058 21060
spec 21054 1 21055
spec 15412 20630 21062
subst 21032 21034 20980 21061 21063
refl 21028
law 21065
subst 21031 21027 20980 21064 21066
+ 20869 1
+ 15888 128
= 21068 21069
+ 16899 5
+ 21071 1
= 21072 21001
all 21073
spec 23 253 2738
spec 21074 112 21075
spec 21070 20631 21076
subst 20977 21028 20981 21067 21077
subst 20977 20981 20925 21026 21078
refl 20973
law 21080
subst 20976 20972 20925 21079 21081
+ 20870 1
+ 20527 21068
= 21083 21084
spec 20568 20512 20569
spec 21085 20631 21086
subst 20922 20973 20926 21082 21087
subst 20922 20926 20876 20971 21088
refl 20918
law 21090
subst 20921 20917 20876 21089 21091
+ 20871 1
+ 17 21083
= 21093 21094
spec 20580 20513 20581
spec 21095 20631 21096
subst 20873 20918 20877 21092 21097
subst 20873 20877 20517 20916 21098
+ 20514 20256
+ 20871 20502
= 21101 21093
= 20502 1
* 20623 1
* 20627 5
= 21105 1
* 20622 1
+ 55 21107
* 20626 5
+ 218 21109
= 21110 1
+ 1 21107
+ 5 21109
= 21113 8
= 21109 1
* 10357 1
+ 21116 9850
* 10364 5
+ 21118 9617
= 21119 1
+ 20510 9850
+ 20526 9617
= 21122 20545
refl 21121
law 21124
subst 21123 9850 9999 10056 21125
= 21119 10238
= 21118 1
* 127 9999
* 252 691
= 21130 1
* 15297 252
* 253 1
* 5 9850
= 21133 21134
spec 85 127 15293
spec 21135 252 21136
* 6538 252
* 9565 395
= 21139 10053
spec 10472 1 10473
refl 21138
law 21142
subst 21140 6538 15297 21141 21143
= 1 21139
spec 10536 1 10537
spec 15307 252 21146
subst 21145 21138 21129 21147 21143
subst 21131 21138 21132 21144 21148
subst 21131 21132 20510 21137 21149
* 127 9850
* 252 9617
= 21152 9850
refl 21151
law 21154
subst 21153 9850 9999 10056 21155
spec 10551 1 10552
subst 21128 21151 21129 21156 21157
subst 21128 21129 20510 21150 21158
refl 21117
law 21160
subst 21127 21116 20510 21159 21161
subst 21120 21121 20630 21126 21162
* 20626 1
+ 10549 10052
= 21164 21165
* 20781 1
* 10491 1
+ 21168 59
= 21167 21169
all 21170
spec 80 10357 2738
spec 21171 252 21172
spec 21166 1 21173
subst 21115 21117 20630 21163 21174
refl 21112
law 21176
subst 21114 21107 20630 21175 21177
+ 1 21109
= 21110 21179
refl 21108
law 21181
subst 21180 55 1 6620 21182
subst 21111 21112 20631 21178 21183
* 20627 1
+ 55 21164
= 21185 21186
spec 11836 20622 11837
spec 21187 1 21188
subst 21106 21108 20631 21184 21189
= 20502 64
subst 21191 19477 20623 20852 20505
subst 21103 21104 20631 21190 21192
refl 21100
law 21194
subst 21102 20256 20631 21193 21195
+ 1 20502
= 20508 21197
= 20499 1
= 20499 4951
= 20498 1
= 20498 70
refl 20495
law 21203
subst 21202 19477 20623 20852 21204
subst 21201 20657 20521 20701 21205
refl 20496
law 21207
subst 21200 20495 20521 21206 21208
subst 21199 20548 20514 20584 21209
+ 20496 20256
refl 21211
law 21212
subst 21198 20496 20514 21210 21213
subst 20509 21100 20868 21196 21214
subst 20509 20868 20517 21099 21215
subst 20509 20517 20489 20867 21216
subst 20501 20256 17 20507 21217
subst 20494 20496 395 20497 21218
mp 20490 20491 21219
intro 21220
mp 20487 2738 21221
intro 21222
gen 21223
mp 20481 2738 21224
intro 21225
dne 21226
mp 20478 2738 21227
intro 21228
gen 21229
mp 667 20473 21230
intro 21231
dne 21232
mp 1041 20467 21233
intro 21234
intro 21235
intro 21236
gen 21237
gen 21238
gen 21239
gen 21240
gen 21241
mp 1051 20460 21242
intro 21243
* 422 1430
+ 112 21245
= 21246 1
* 1 355
* 1 9114
* 112 112
* 17 21250
* 1 21251
+ 17 9114
+ 5 21253
+ 21252 21254
+ 21249 21255
+ 21248 21256
+ 64 21257
* 5 1430
+ 21259 112
* 21260 420
+ 21261 17
= 1 21262
= 21262 1
+ 21252 21253
+ 21249 21265
+ 21248 21266
+ 64 21267
+ 21268 5
* 5 10390
* 5 6621
* 127 127
* 112 21272
* 5 21273
+ 112 6621
+ 21274 21275
+ 21271 21276
+ 21270 21277
+ 1307 21278
+ 21279 17
= 21280 1
+ 21267 5
+ 64 21282
+ 21278 17
+ 1307 21284
= 21285 13390
= 21284 1
+ 21266 5
+ 21248 21288
+ 21277 17
+ 21270 21290
+ 21270 1
= 21291 21292
= 21290 1
+ 21265 5
+ 21249 21295
+ 21276 17
+ 21271 21297
+ 21271 1
= 21298 21299
= 21297 1
+ 21253 5
+ 21252 21302
+ 21275 17
+ 21274 21304
+ 21274 1
= 21305 21306
= 21304 1
+ 5 9114
+ 17 21309
+ 112 25
+ 17 113
= 21311 21312
spec 15413 5 15414
spec 21313 9114 21314
+ 9114 5
+ 17 21316
+ 6621 17
+ 112 21318
= 21319 113
+ 1 6621
= 9128 21321
spec 15 9114 2738
spec 21322 5 21323
refl 21317
law 21325
subst 21320 21316 21309 21324 21326
+ 21275 1
+ 112 9128
= 21328 21329
spec 15430 9114 15431
spec 21330 5 21331
subst 21308 21317 21310 21327 21332
subst 21308 21310 21254 21315 21333
refl 21303
law 21335
subst 21307 21302 21254 21334 21336
+ 21276 1
+ 21274 21328
= 21338 21339
* 252 252
* 127 21341
* 17 21342
+ 21343 5
+ 21344 1
+ 21343 8
= 21345 21346
all 21347
spec 23 21252 2738
spec 21348 21253 21349
spec 21340 5 21350
subst 21301 21303 21255 21337 21351
refl 21296
law 21353
subst 21300 21295 21255 21352 21354
+ 21277 1
+ 21271 21338
= 21356 21357
+ 10369 1
+ 10358 8
= 21359 21360
all 21361
spec 23 21249 2738
spec 21362 21265 21363
spec 21358 5 21364
subst 21294 21296 21256 21355 21365
refl 21289
law 21367
subst 21293 21288 21256 21366 21368
+ 21278 1
+ 21270 21356
= 21370 21371
* 17 1219
+ 21373 5
+ 21374 1
+ 21373 8
= 21375 21376
all 21377
spec 23 21248 2738
spec 21378 21266 21379
spec 21372 5 21380
subst 21287 21289 21257 21369 21381
refl 21283
law 21383
subst 21286 21282 21257 21382 21384
+ 21279 1
+ 1307 21370
= 21386 21387
+ 21316 1
+ 9114 8
= 21389 21390
all 21391
spec 23 64 2738
spec 21392 21267 21393
spec 21388 5 21394
subst 21281 21283 21258 21385 21395
= 21262 42
= 21261 1
+ 21249 17
+ 64 21399
* 21400 4947
+ 21271 112
+ 1307 21402
* 21403 15405
= 21404 1
+ 64 21248
+ 21406 21266
+ 1307 21270
+ 21408 1
+ 1307 21292
= 21409 21410
spec 21392 21248 21393
spec 21411 21266 21412
* 64 4947
* 21399 4947
+ 21414 21415
* 1307 15405
* 21402 15405
+ 21417 21418
= 21419 1
+ 21406 21415
+ 21408 21418
= 21422 21409
= 21418 1
+ 21249 21252
+ 21425 21253
+ 21271 21274
+ 21427 1
+ 21271 21306
= 21428 21429
spec 21362 21252 21363
spec 21430 21253 21431
* 21249 4947
* 17 4947
+ 21433 21434
* 21271 15405
* 112 15405
+ 21436 21437
= 21438 1
+ 21425 21434
+ 21427 21437
= 21441 21428
= 21437 1
+ 11761 9114
+ 11763 6621
= 21445 21321
refl 21444
law 21447
subst 21446 11761 17 11769 21448
spec 11781 112 11787
subst 21443 21444 21253 21449 21450
refl 21440
law 21452
subst 21442 21434 21253 21451 21453
+ 1 21437
= 21438 21455
= 21436 1
* 21249 51
* 21249 112
+ 21458 21459
* 21271 51
* 21271 127
+ 21461 21462
= 21463 1
+ 21249 21459
+ 21271 21462
= 21466 21299
= 21462 1
* 9114 112
* 1 21469
* 6621 127
* 5 21471
= 21472 59
* 6621 1
* 112 6538
= 21474 21475
spec 10421 112 10422
spec 21476 112 21477
refl 21470
law 21479
subst 21473 21469 21251 21478 21480
* 21271 1
* 5 21474
= 21482 21483
spec 85 9114 15293
spec 21484 112 21485
subst 21468 21470 21252 21481 21486
refl 21465
law 21488
subst 21467 21459 21252 21487 21489
+ 1 21462
= 21463 21491
spec 53 21249 2738
refl 21460
law 21494
subst 21492 21458 21249 21493 21495
subst 21464 21465 21425 21490 21496
* 21271 304
+ 21461 21482
= 21498 21499
* 10358 8
* 10358 5
* 10358 1
+ 21502 21503
= 21501 21504
all 21505
spec 74 21249 2738
spec 21506 51 21507
spec 21500 112 21508
subst 21457 21460 21425 21497 21509
refl 21435
law 21511
subst 21456 21433 21425 21510 21512
subst 21439 21440 21426 21454 21513
* 21402 1
+ 21482 882
= 21515 21516
* 10369 1
+ 21503 59
= 21518 21519
all 21520
spec 80 21249 2738
spec 21521 17 21522
spec 21517 4947 21523
subst 21424 21435 21426 21514 21524
subst 21424 21426 21266 21432 21525
refl 21421
law 21527
subst 21423 21415 21266 21526 21528
+ 1 21418
= 21419 21530
= 21417 1
* 64 51
* 64 112
+ 21533 21534
* 1307 51
* 1307 127
+ 21536 21537
= 21538 1
+ 64 21534
+ 1307 21537
= 21541 13390
* 1307 1
* 5 70
= 21543 21544
spec 85 5 15293
spec 21545 112 21546
refl 21540
law 21548
subst 21542 21534 21248 21547 21549
+ 1 21537
= 21538 21551
spec 53 64 2738
refl 21535
law 21554
subst 21552 21533 64 21553 21555
subst 21539 21540 21406 21550 21556
* 1307 304
+ 21536 21543
= 21558 21559
* 9114 8
* 9114 5
* 9114 1
+ 21562 21563
= 21561 21564
all 21565
spec 74 64 2738
spec 21566 51 21567
spec 21560 112 21568
subst 21532 21535 21406 21557 21569
refl 21416
law 21571
subst 21531 21414 21406 21570 21572
subst 21420 21421 21407 21529 21573
* 21403 1
+ 21543 21515
= 21575 21576
* 21316 1
+ 21563 59
= 21578 21579
all 21580
spec 80 64 2738
spec 21581 21399 21582
spec 21577 4947 21583
subst 21405 21416 21407 21574 21584
subst 21405 21407 21268 21413 21585
* 21400 329
* 21403 420
= 21588 21575
refl 21587
law 21590
subst 21589 329 4947 4982 21591
* 1 420
= 21261 21593
= 21260 1
+ 64 21249
+ 21596 17
+ 1307 21271
+ 21598 1
+ 1307 21299
= 21599 21600
spec 21392 21249 21393
spec 21601 17 21602
= 21260 13491
= 21259 1
* 1 21309
* 5 25
+ 1307 59
= 21607 21608
spec 73 5 20719
spec 21609 9114 21610
= 21259 59
= 1430 1
= 1430 42
spec 15298 17 15299
refl 1020
law 21616
subst 21614 934 9114 21615 21617
subst 21613 21316 21309 21324 21618
refl 1023
law 21620
subst 21612 1020 21309 21619 21621
subst 21605 21606 21596 21611 21622
refl 1024
law 21624
subst 21604 1023 21596 21623 21625
subst 21595 21597 21400 21603 21626
refl 1025
law 21628
subst 21594 1024 21400 21627 21629
subst 21398 21587 21401 21592 21630
subst 21398 21401 21268 21586 21631
refl 1026
law 21633
subst 21397 1025 21268 21632 21634
subst 21264 21269 21258 21396 21635
subst 21263 1026 21258 21636 21634
+ 21252 21309
+ 21249 21638
+ 21248 21639
+ 64 21640
+ 17 21641
+ 17 6621
+ 21274 21643
+ 21271 21644
+ 21270 21645
+ 1307 21646
+ 112 21647
= 21648 1
+ 17 21640
+ 64 21650
+ 112 21646
+ 1307 21652
= 21653 13390
= 21652 1
+ 17 21639
+ 21248 21656
+ 112 21645
+ 21270 21658
= 21659 21292
= 21658 1
+ 17 21638
+ 21249 21662
+ 112 21644
+ 21271 21664
= 21665 21299
= 21664 1
+ 21252 21310
+ 112 21643
+ 21274 21669
= 21670 21306
refl 21668
law 21672
subst 21671 21310 21254 21315 21673
+ 112 21306
+ 21274 113
= 21675 21676
spec 15413 21252 15414
spec 21677 21309 21678
subst 21667 21668 21255 21674 21679
refl 21663
law 21681
subst 21666 21662 21255 21680 21682
+ 112 21299
+ 21271 113
= 21684 21685
spec 15413 21249 15414
spec 21686 21638 21687
subst 21661 21663 21256 21683 21688
refl 21657
law 21690
subst 21660 21656 21256 21689 21691
+ 112 21292
+ 21270 113
= 21693 21694
spec 15413 21248 15414
spec 21695 21639 21696
subst 21655 21657 21257 21692 21697
refl 21651
law 21699
subst 21654 21650 21257 21698 21700
+ 112 13390
+ 1307 113
= 21702 21703
spec 15413 64 15414
spec 21704 21640 21705
subst 21649 21651 21258 21701 21706
= 21246 113
= 21245 1
+ 1 798
+ 51 21710
* 21711 21309
+ 5 452
+ 51 21713
* 21714 21643
= 21715 1
+ 21248 21425
+ 64 21717
+ 21309 21718
+ 21270 21427
+ 1307 21720
+ 21643 21721
= 21722 1
+ 21252 9114
+ 21249 21724
+ 21248 21725
+ 64 21726
+ 5 21727
+ 21274 6621
+ 21271 21729
+ 21270 21730
+ 1307 21731
+ 17 21732
= 21733 1
+ 5 21726
+ 64 21735
+ 17 21731
+ 1307 21737
= 21738 13390
= 21737 1
+ 5 21725
+ 21248 21741
+ 17 21730
+ 21270 21743
= 21744 21292
= 21743 1
+ 5 21724
+ 21249 21747
+ 17 21729
+ 21271 21749
= 21750 21299
+ 17 21306
+ 21274 25
= 21752 21753
spec 20898 21252 20899
spec 21754 9114 21755
refl 21748
law 21757
subst 21751 21747 21638 21756 21758
+ 17 21299
+ 21271 25
= 21760 21761
spec 20898 21249 20899
spec 21762 21724 21763
subst 21746 21748 21639 21759 21764
refl 21742
law 21766
subst 21745 21741 21639 21765 21767
+ 17 21292
+ 21270 25
= 21769 21770
spec 20898 21248 20899
spec 21771 21725 21772
subst 21740 21742 21640 21768 21773
refl 21736
law 21775
subst 21739 21735 21640 21774 21776
+ 17 13390
+ 1307 25
= 21778 21779
spec 20898 64 20899
spec 21780 21726 21781
subst 21734 21736 21641 21777 21782
+ 9114 21718
+ 5 21784
+ 6621 21721
+ 17 21786
= 21787 25
= 21786 1
+ 9114 21717
+ 64 21790
+ 6621 21720
+ 1307 21792
= 21793 13390
= 21792 1
+ 9114 21425
+ 21248 21796
+ 6621 21427
+ 21270 21798
= 21799 21292
= 21798 1
+ 9114 21252
+ 21249 21802
+ 6621 21274
+ 21271 21804
= 21805 21299
spec 21322 21252 21323
refl 21803
law 21808
subst 21806 21802 21724 21807 21809
+ 6621 21299
+ 21271 9128
= 21811 21812
+ 10357 8
+ 10357 1
+ 5 21815
= 21814 21816
all 21817
spec 34 9114 2738
spec 21818 21249 21819
spec 21813 21252 21820
subst 21801 21803 21725 21810 21821
refl 21797
law 21823
subst 21800 21796 21725 21822 21824
+ 6621 21292
+ 21270 9128
= 21826 21827
spec 21818 21248 21819
spec 21828 21425 21829
subst 21795 21797 21726 21825 21830
refl 21791
law 21832
subst 21794 21790 21726 21831 21833
+ 6621 13390
+ 1307 9128
= 21835 21836
spec 21818 64 21819
spec 21837 21717 21838
subst 21789 21791 21727 21834 21839
refl 21785
law 21841
subst 21788 21784 21727 21840 21842
+ 21643 1
+ 17 9128
= 21844 21845
spec 20580 9114 20581
spec 21846 21718 21847
subst 21723 21785 21728 21843 21848
subst 21723 21728 21641 21783 21849
* 51 21309
* 21710 21309
+ 21851 21852
* 51 21643
* 21713 21643
+ 21854 21855
= 21856 1
+ 21309 21852
+ 21643 21855
= 21859 21844
= 21855 1
+ 21248 21252
+ 21596 21862
+ 21270 21274
+ 21598 21864
= 21865 1
+ 21249 21862
+ 64 21867
+ 21271 21864
+ 1307 21869
= 21870 13390
+ 21271 21292
+ 21270 21299
= 21872 21873
+ 10358 1
+ 5 21875
= 21360 21876
all 21877
spec 34 21249 2738
spec 21878 21248 21879
spec 21874 21252 21880
refl 21868
law 21882
subst 21871 21867 21717 21881 21883
spec 21601 21862 21602
subst 21866 21868 21718 21884 21885
* 798 21309
+ 21606 21887
* 5 21643
* 452 21643
+ 21889 21890
= 21891 1
+ 21596 21887
+ 21598 21890
= 21894 21599
= 21890 1
* 798 5
* 798 9114
+ 21897 21898
* 452 17
* 452 6621
+ 21900 21901
= 21902 1
+ 21248 21898
+ 21270 21901
= 21905 21292
= 21901 1
* 112 9114
* 1 21908
* 127 6621
* 5 21910
= 21911 59
= 21910 1
* 934 112
* 1429 127
= 21915 15297
refl 21914
law 21917
subst 21916 934 9114 21615 21918
= 1 21915
* 1429 1
* 127 882
= 21921 21922
spec 15308 17 15309
spec 21923 112 21924
subst 21920 21914 21908 21925 21918
subst 21913 21914 21469 21919 21926
subst 21913 21469 21251 21478 21927
refl 21909
law 21929
subst 21912 21908 21251 21928 21930
spec 15292 9114 15294
subst 21907 21909 21252 21931 21932
refl 21904
law 21934
subst 21906 21898 21252 21933 21935
+ 1 21901
= 21902 21937
= 21900 1
* 1 148
* 5 146
= 21941 59
spec 15298 5 15299
refl 21940
law 21944
subst 21942 148 355 21943 21945
spec 15292 5 15294
subst 21939 21940 21248 21946 21947
refl 21899
law 21949
subst 21938 21897 21248 21948 21950
subst 21903 21904 21862 21936 21951
* 452 25
+ 21900 15290
= 21953 21954
* 10412 8
* 10412 5
* 10412 1
+ 21957 21958
= 21956 21959
all 21960
spec 74 798 2738
spec 21961 5 21962
spec 21955 9114 21963
subst 21896 21899 21862 21952 21964
refl 21893
law 21966
subst 21895 21887 21862 21965 21967
+ 1 21890
= 21891 21969
refl 21888
law 21971
subst 21970 21606 21596 21611 21972
subst 21892 21893 21863 21968 21973
* 21713 1
+ 59 15290
= 21975 21976
spec 79 798 20745
spec 21977 21309 21978
subst 21861 21888 21863 21974 21979
subst 21861 21863 21718 21886 21980
refl 21858
law 21982
subst 21860 21852 21718 21981 21983
+ 1 21855
= 21856 21985
= 21854 1
* 51 9114
+ 218 21988
* 51 6621
+ 5028 21990
= 21991 1
+ 5 21988
+ 17 21990
= 21994 25
spec 56 9114 2738
refl 21993
law 21997
subst 21995 21988 9114 21996 21998
+ 1 21990
= 21991 22000
spec 56 5 2738
refl 21989
law 22003
subst 22001 218 5 22002 22004
subst 21992 21993 21309 21999 22005
* 51 25
+ 5028 55
= 22007 22008
* 51 8
+ 218 55
= 22010 22011
all 22012
spec 74 51 2738
spec 22013 5 22014
spec 22009 9114 22015
subst 21987 21989 21309 22006 22016
refl 21853
law 22018
subst 21986 21851 21309 22017 22019
subst 21857 21858 21719 21984 22020
* 21714 1
+ 55 21975
= 22022 22023
spec 11836 21710 11837
spec 22024 21309 22025
subst 21716 21853 21719 22021 22026
subst 21716 21719 21641 21850 22027
* 21711 1020
* 21714 1430
= 22030 22022
refl 22029
law 22032
subst 22031 1020 21309 21619 22033
* 1 1430
= 21245 22035
= 422 1
+ 21710 51
+ 21713 51
= 22039 1
+ 51 798
+ 1 22041
+ 5 304
+ 51 8
= 22043 22044
spec 34 1 2738
spec 33 51 22046
spec 22045 798 22047
+ 798 51
+ 1 22049
+ 452 51
+ 5 22051
= 22052 8
+ 1 452
= 9198 22054
spec 15 798 2738
spec 22055 51 22056
refl 22050
law 22058
subst 22053 22049 22041 22057 22059
+ 21713 1
+ 5 9198
= 22061 22062
spec 22 798 20616
spec 22063 51 22064
subst 22040 22050 22042 22060 22065
subst 22040 22042 21711 22048 22066
s 21710
= 1 22039
+ 21710 0
s 22070
+ 21713 0
s 22072
= 22073 193
add0 21710
law 22075
refl 22071
law 22077
subst 22074 22070 21710 22076 22078
addS 21710 0
law 22080
subst 22040 22071 22068 22079 22081
refl 22038
law 22083
subst 22069 22038 22068 22082 22084
= 422 193
= 421 1
* 4947 1
* 15405 5
= 22089 1
+ 55 882
+ 218 1439
= 22092 1
+ 1 882
+ 5 1439
= 22095 8
refl 22094
law 22097
subst 22096 882 798 15300 22098
+ 1 1439
= 22092 22100
refl 22091
law 22102
subst 22101 55 1 6620 22103
subst 22093 22094 21710 22099 22104
* 15405 1
+ 55 6538
= 22106 22107
spec 11836 112 11837
spec 22108 1 22109
subst 22090 22091 21710 22105 22110
= 421 64
refl 616
law 22113
subst 22112 329 4947 4982 22114
subst 22087 22088 21710 22111 22115
refl 1019
law 22117
subst 22086 616 21710 22116 22118
subst 22037 22068 22038 22085 22119
subst 22037 22038 21711 22067 22120
refl 1021
law 22122
subst 22036 1019 21711 22121 22123
subst 21709 22029 21712 22034 22124
subst 21709 21712 21641 22028 22125
refl 1022
law 22127
subst 21708 1021 21641 22126 22128
subst 21247 21642 21258 21707 22129
subst 21247 21258 1026 21637 22130
gen 22131
gen 22132
gen 22133
gen 22134
mp 1031 21244 22135
intro 22136
imp 1000 20058
all 22138
imp 22139 89
all 22140
imp 22141 89
imp 204 22142
all 22143
spec 22143 1 2738
spec 92 1 2738
mp 92 22145 22146
intro 22147
imp 628 20058
all 22149
imp 22150 89
all 22151
imp 22152 89
imp 292 22153
imp 22143 22154
all 22155
imp 4623 1009
all 22157
imp 22158 89
all 22159
imp 22160 89
imp 97 22161
ind 22143
s 16379
* 22164 1
* 238 0
s 22166
= 22165 22167
imp 22168 89
all 22169
imp 22170 89
imp 4623 22171
all 22172
spec 22159 0 2738
mp 22173 22174 4647
intro 22175
intro 22176
mp 22162 22163 22177
spec 20000 5 20001
mp 102 22179 20003
mp 292 22180 2738
mp 204 2738 22181
* 19508 17
s 22183
= 20068 22184
imp 22185 89
all 22186
imp 22187 89
imp 16775 22188
all 22189
imp 22190 89
all 22191
imp 22192 89
* 961 5
= 22194 20257
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
all 22199
* 1071 5
= 22201 20269
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 1360 22208
imp 5016 22209
imp 19506 22210
imp 1647 22211
imp 11582 19552
imp 308 22213
all 22214
* 1148 5
s 20295
= 22216 22217
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
imp 292 22224
imp 12542 22225
imp 22215 22226
imp 2307 22227
all 22228
= 59 400
imp 22230 89
all 22231
imp 22232 89
imp 562 22233
imp 308 22234
all 22235
* 1180 5
* 18798 1
s 22238
= 22237 22239
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
imp 292 22246
imp 956 22247
imp 22236 22248
imp 2056 22249
all 22250
all 22251
spec 977 112 2738
spec 22252 17 22253
spec 22229 17 22254
spec 22212 5 22255
mp 945 22256 2738
mp 952 22257 2738
mp 13185 22258 13213
mp 1201 22259 2738
* 20400 17
s 22261
= 20428 22262
imp 22263 89
all 22264
imp 22265 89
imp 16790 22266
all 22267
imp 22268 89
all 22269
imp 22270 89
= 7 748
imp 22272 89
all 22273
imp 22274 89
* 19751 1
* 19782 17
s 22277
= 22276 22278
imp 22279 89
all 22280
imp 22281 89
imp 22275 22282
all 22283
imp 22284 89
all 22285
imp 22286 89
* 127 22262
+ 22288 17
* 20400 22289
s 22290
= 20428 22291
imp 22292 89
all 22293
imp 22294 89
imp 16790 22295
all 22296
* 17 20257
+ 22298 1
spec 22285 22299 2738
* 1180 1
= 22301 5
imp 22302 89
all 22303
imp 22304 89
s 20502
* 20122 22306
* 112 22306
+ 22308 5
* 19508 22309
s 22310
= 1 22291
* 20400 1
s 22313
* 127 22314
+ 22315 1
* 20400 22316
s 22317
* 20402 22314
= 22318 22319
* 19782 1
s 22321
* 5 22322
+ 22323 1
* 19782 22324
s 22325
* 19782 5
s 22327
* 22328 22322
= 22326 22329
all 22330
spec 988 19508 2738
spec 22331 112 22332
spec 22320 5 22333
refl 22311
law 22335
subst 22312 22311 22307 22334 22336
imp 4681 89
* 20402 22262
= 20428 22339
imp 22340 89
all 22341
imp 22342 89
* 19782 252
s 22344
= 22301 22345
imp 22346 89
all 22347
imp 22348 89
* 22345 5
= 22301 22350
imp 22351 89
all 22352
imp 22353 89
imp 22349 22354
= 20352 17
imp 22356 89
all 22357
imp 22358 89
= 20352 69
imp 22360 89
all 22361
imp 22362 89
imp 22359 22363
all 22364
* 193 395
s 22366
spec 893 22367 2738
spec 22365 20122 22368
spec 22355 22306 22369
= 22276 22345
imp 22371 89
all 22372
imp 22373 89
imp 6183 22374
spec 22375 1 2738
spec 210 1 2738
spec 209 127 22377
spec 896 1 2738
spec 895 127 22379
mp 16790 22380 2738
mp 1716 22378 22381
mp 22338 22382 2738
mp 1438 22376 22383
mp 20432 22370 22384
mp 22343 2738 22385
intro 22386
* 19782 112
s 22388
* 22345 22389
= 22276 22390
imp 22391 89
all 22392
imp 22393 89
subst 1950 1 127 2738 6463
* 748 400
s 22396
* 22397 1
= 22398 5
imp 22399 89
all 22400
imp 22401 89
* 22306 20122
= 1 22339
* 20402 1
* 1 20402
= 22405 22406
spec 66 20122 2738
spec 22407 22306 22408
refl 22307
law 22410
subst 22404 22307 22403 22409 22411
* 18768 1
= 22413 22262
imp 22414 89
all 22415
imp 22416 89
= 22398 22389
imp 22418 89
all 22419
imp 22420 89
* 22389 5
= 22398 22422
imp 22423 89
all 22424
imp 22425 89
imp 22421 22426
* 4369 511
s 22428
* 22429 1
= 22430 17
imp 22431 89
all 22432
imp 22433 89
= 22430 69
imp 22435 89
all 22436
imp 22437 89
imp 22434 22438
all 22439
spec 893 18739 2738
spec 22440 22306 22441
spec 22427 20122 22442
* 18739 17
= 22444 22306
spec 22415 17 2738
mp 22445 22446 2738
intro 22447
mp 22417 22443 22448
subst 22402 22403 22307 22412 22449
subst 22394 127 1 22395 22450
mp 22343 2738 22451
intro 22452
mp 22338 22387 22453
intro 22454
dne 22455
subst 22305 22307 22311 22337 22456
intro 22457
gen 22458
mp 22297 22300 22459
intro 22460
mp 22287 2738 22461
intro 22462
gen 22463
mp 22197 2738 22464
intro 22465
dne 22466
mp 22271 2738 22467
intro 22468
gen 22469
mp 22200 22260 22470
intro 22471
dne 22472
mp 22193 2738 22473
intro 22474
gen 22475
mp 22141 22182 22476
intro 22477
dne 22478
intro 22479
intro 22480
gen 22481
mp 22156 22178 22482
mp 22144 22148 22483
intro 22484
intro 22485
gen 22486
gen 22487
mp 1018 22137 22488
intro 22489
s 148
* 17 22491
+ 22492 5
* 112 22493
s 22494
= 22495 1
* 17 17
* 5 22497
* 1 22498
+ 13808 1307
+ 22499 22500
+ 51 22501
s 934
* 22503 22491
= 1 22504
= 22504 1
+ 51 1307
+ 51 13808
* 22507 22508
+ 51 9114
+ 51 355
* 22510 22511
= 22512 1
+ 22499 1307
+ 22508 22514
* 5 21251
+ 22516 9114
+ 22511 22517
= 22518 1
+ 13808 22514
+ 51 22520
+ 355 22517
+ 51 22522
= 22523 304
+ 22516 1
+ 355 22525
+ 355 1
+ 22516 22527
= 22526 22528
+ 10390 8
+ 5 10465
= 22530 22531
all 22532
spec 34 13808 2738
spec 22533 22499 22534
spec 22529 1307 22535
refl 22521
law 22537
subst 22524 22520 22501 22536 22538
+ 22511 1
+ 51 22527
= 22540 22541
+ 10004 1
= 22543 22044
all 22544
spec 23 51 2738
spec 22545 13808 22546
spec 22542 22514 22547
subst 22519 22521 22502 22539 22548
* 51 22508
* 1307 22508
+ 22550 22551
* 51 22511
* 9114 22511
+ 22553 22554
= 22555 1
+ 22508 22551
+ 22511 22554
= 22558 22540
= 22554 1
+ 1307 22499
spec 13392 22499 13393
* 1307 13808
+ 21536 22563
* 9114 51
* 9114 355
+ 22565 22566
= 22567 1
+ 1307 22563
+ 9114 22566
= 22570 9115
= 22566 1
* 1 22497
* 5 22573
* 5 21250
* 17 22575
= 22576 1
* 64 22497
spec 21545 22497 21546
* 59 22497
* 69 21250
* 1 21250
= 22581 22582
= 70 13808
spec 66 5 2738
spec 22584 1 22585
refl 22580
law 22587
subst 22583 59 64 22586 22588
= 1 22581
* 148 1
* 112 59
= 22591 22592
all 22593
spec 86 5 2738
spec 22594 1 22595
spec 84 22497 22596
subst 22590 22580 22574 22597 22588
subst 22577 22580 22578 22589 22598
subst 22577 22578 22499 22579 22599
* 17 13808
* 5 22601
* 112 355
* 17 22603
= 22604 70
= 22603 1
* 13808 17
* 355 1
* 5 882
= 22608 22609
spec 85 17 15293
spec 22610 17 22611
* 70 17
* 148 112
= 22614 798
spec 13383 1 13384
refl 22613
law 22617
subst 22615 70 13808 22616 22618
= 1 22614
spec 10421 1 10422
spec 22593 17 22621
subst 22620 22613 22601 22622 22618
subst 22606 22613 22607 22619 22623
subst 22606 22607 22573 22612 22624
refl 22602
law 22626
subst 22605 22601 22573 22625 22627
* 17 882
= 21563 22629
spec 22594 17 22595
spec 22630 13808 22631
subst 22572 22602 22574 22628 22632
subst 22572 22574 22499 22600 22633
refl 22569
law 22635
subst 22571 22563 22499 22634 22636
+ 1 22566
= 22567 22638
spec 53 1307 2738
refl 22564
law 22641
subst 22639 21536 1307 22640 22642
subst 22568 22569 22561 22637 22643
* 9114 304
+ 22565 21563
= 22645 22646
* 6621 8
* 6621 5
+ 22649 21474
= 22648 22650
all 22651
spec 74 1307 2738
spec 22652 51 22653
spec 22647 13808 22654
subst 22560 22564 22561 22644 22655
subst 22560 22561 22514 22562 22656
refl 22557
law 22658
subst 22559 22551 22514 22657 22659
+ 1 22554
= 22555 22661
= 22553 1
* 51 51
* 51 13808
+ 22664 22665
* 51 355
+ 22664 22667
= 22668 1
+ 51 22665
+ 51 22667
= 22671 304
spec 56 13808 2738
refl 22670
law 22674
subst 22672 22665 13808 22673 22675
+ 1 22667
= 22668 22677
spec 56 51 2738
refl 22666
law 22680
subst 22678 22664 51 22679 22681
subst 22669 22670 22508 22676 22682
* 51 304
+ 22664 55
= 22684 22685
spec 22013 51 22014
spec 22686 13808 22687
subst 22663 22666 22508 22683 22688
refl 22552
law 22690
subst 22662 22550 22508 22689 22691
subst 22556 22557 22515 22660 22692
* 22510 1
+ 55 21563
= 22694 22695
spec 11836 1307 11837
spec 22696 22508 22697
subst 22513 22552 22515 22693 22698
subst 22513 22515 22502 22549 22699
* 22507 979
* 22510 22491
= 22702 22694
= 22491 1
+ 13808 51
+ 1 355
= 22527 22706
spec 15 13808 2738
spec 22707 51 22708
s 13808
+ 355 51
= 1 22711
= 22711 1
+ 13808 0
s 22714
+ 355 0
s 22716
= 22717 193
add0 13808
law 22719
refl 22715
law 22721
subst 22718 22714 13808 22720 22722
addS 13808 0
law 22724
subst 22713 22715 22710 22723 22725
refl 22705
law 22727
subst 22712 22705 22710 22726 22728
= 22491 193
refl 979
law 22731
subst 22730 70 13808 22616 22732
subst 22704 22710 22705 22729 22733
subst 22704 22705 22508 22709 22734
refl 22701
law 22736
subst 22703 979 22508 22735 22737
* 1 22491
= 22504 22739
= 22503 1
+ 1307 51
spec 13392 51 13393
s 1307
+ 9114 51
= 1 22745
= 22745 1
+ 1307 0
s 22748
+ 9114 0
s 22750
= 22751 193
add0 1307
law 22753
refl 22749
law 22755
subst 22752 22748 1307 22754 22756
addS 1307 0
law 22758
subst 22747 22749 22744 22757 22759
refl 22742
law 22761
subst 22746 22742 22744 22760 22762
= 22503 193
refl 984
law 22765
subst 22764 69 1307 13385 22766
subst 22741 22744 22742 22763 22767
subst 22741 22742 22507 22743 22768
refl 985
law 22770
subst 22740 984 22507 22769 22771
subst 22506 22701 22509 22738 22772
subst 22506 22509 22502 22700 22773
subst 22505 985 22502 22774 22771
+ 22501 51
+ 355 9114
+ 22516 22777
+ 22778 51
= 22779 1
+ 51 22500
+ 22499 22781
+ 22516 304
+ 51 22525
= 22783 22784
* 17 21273
+ 22786 8
+ 22786 1
+ 5 22788
= 22787 22789
all 22790
spec 34 22499 2738
spec 22791 51 22792
spec 22785 22500 22793
+ 22500 51
+ 22499 22795
+ 22777 51
+ 22516 22797
= 22798 22525
= 22797 1
+ 13808 22507
+ 355 304
= 22802 22541
spec 22533 51 22534
spec 22803 1307 22804
+ 13808 22742
+ 355 22745
= 22807 22527
refl 22806
law 22809
subst 22808 22742 22507 22743 22810
+ 22777 1
+ 355 9115
= 22812 22813
+ 10390 5
+ 22815 1
= 22816 22530
all 22817
spec 23 13808 2738
spec 22818 1307 22819
spec 22814 51 22820
subst 22800 22806 22801 22811 22821
subst 22800 22801 22781 22805 22822
refl 22796
law 22824
subst 22799 22795 22781 22823 22825
+ 22778 1
+ 22516 22812
= 22827 22828
+ 22786 5
+ 22830 1
= 22831 22787
all 22832
spec 23 22499 2738
spec 22833 22500 22834
spec 22829 51 22835
subst 22780 22796 22782 22826 22836
subst 22780 22782 22502 22794 22837
s 22501
= 1 22779
+ 22501 0
s 22841
+ 22778 0
s 22843
= 22844 193
add0 22501
law 22846
refl 22842
law 22848
subst 22845 22841 22501 22847 22849
addS 22501 0
law 22851
subst 22780 22842 22839 22850 22852
refl 22776
law 22854
subst 22840 22776 22839 22853 22855
= 22495 193
= 22494 1
* 1 1307
+ 22859 5
+ 1 22860
* 17 22861
* 5 9114
+ 22863 17
+ 5 22864
* 112 22865
= 22866 1
* 17 22860
+ 70 22868
* 112 22864
+ 148 22870
= 22871 1
+ 13808 22868
+ 355 22870
= 22874 22527
= 22870 1
* 17 22859
+ 22877 69
* 112 22863
+ 22879 934
= 22880 1
+ 22499 69
+ 22516 934
= 22883 22525
refl 22882
law 22885
subst 22884 69 1307 13385 22886
= 22880 13502
= 22879 1
* 17 1307
* 1 22890
* 5 21908
= 22892 59
= 21908 1
* 1307 17
spec 22630 17 22631
* 69 17
= 21914 798
refl 22897
law 22899
subst 22898 69 1307 13385 22900
= 1 21914
* 934 1
* 112 70
= 22903 22904
spec 10421 5 10422
spec 22905 17 22906
subst 22902 22897 22890 22907 22900
subst 22894 22897 22895 22901 22908
subst 22894 22895 22498 22896 22909
refl 22891
law 22911
subst 22893 22890 22498 22910 22912
* 13808 1307
spec 22610 1307 22611
* 70 1307
* 148 9114
= 22917 21249
refl 22916
law 22919
subst 22918 70 13808 22616 22920
= 1 22917
spec 22593 1307 22621
subst 22922 22916 22877 22923 22920
subst 22889 22916 22914 22921 22924
subst 22889 22914 22891 22915 22925
subst 22889 22891 22499 22913 22926
refl 22878
law 22928
subst 22888 22877 22499 22927 22929
subst 22881 22882 22514 22887 22930
+ 22863 1
* 112 22932
+ 22879 882
= 22933 22934
spec 11785 22859 11786
spec 22935 5 22936
subst 22876 22878 22514 22931 22937
refl 22873
law 22939
subst 22875 22868 22514 22938 22940
+ 1 22870
= 22871 22942
refl 22869
law 22944
subst 22943 70 13808 22616 22945
subst 22872 22873 22520 22941 22946
spec 11785 1 11786
spec 20682 22860 22948
subst 22867 22869 22520 22947 22949
subst 22867 22520 22501 22536 22950
= 22494 882
= 22493 1
+ 22860 1
+ 22864 5
= 22955 1
+ 22859 13
+ 22863 8
+ 5 22932
= 22958 22959
* 17 6621
+ 22961 8
+ 22961 1
+ 5 22963
= 22962 22964
all 22965
spec 34 22859 2738
spec 22966 1 22967
spec 22960 5 22968
+ 22859 8
+ 22863 18
= 22971 22932
refl 22970
law 22973
subst 22972 8 13 20857 22974
+ 22864 1
+ 22863 25
= 22976 22977
+ 22961 5
+ 22979 1
= 22980 22962
all 22981
spec 23 22859 2738
spec 22982 5 22983
spec 22978 1 22984
subst 22956 22970 22957 22975 22985
subst 22956 22957 22861 22969 22986
= 22493 13
= 22492 1
* 5 22508
* 17 22511
= 22991 1
+ 5 22859
spec 10024 22859 10025
* 5 13808
+ 20667 22995
* 17 355
+ 11761 22997
= 22998 1
+ 5 22995
+ 17 22997
= 23001 25
= 22997 1
* 64 17
spec 21545 17 21546
* 59 17
* 69 112
= 23007 798
refl 23006
law 23009
subst 23008 59 64 22586 23010
= 1 23007
spec 84 17 22596
subst 23012 23006 22995 23013 23010
subst 23003 23006 23004 23011 23014
subst 23003 23004 22859 23005 23015
refl 23000
law 23017
subst 23002 22995 22859 23016 23018
+ 1 22997
= 22998 23020
refl 22996
law 23022
subst 23021 20667 5 15081 23023
subst 22999 23000 22993 23019 23024
spec 20698 13808 20699
subst 22992 22996 22993 23025 23026
subst 22992 22993 22860 22994 23027
= 22492 70
refl 980
law 23030
subst 23029 979 22508 22735 23031
subst 22989 22990 22860 23028 23032
refl 981
law 23034
subst 22988 980 22860 23033 23035
subst 22953 22954 22861 22987 23036
refl 982
law 23038
subst 22952 981 22861 23037 23039
subst 22858 22862 22501 22951 23040
refl 983
law 23042
subst 22857 982 22501 23041 23043
subst 22496 22839 22776 22856 23044
subst 22496 22776 22502 22838 23045
subst 22496 22502 985 22775 23046
gen 23047
gen 23048
gen 23049
mp 989 22490 23050
intro 23051
* 18099 5
* 18739 1
s 23054
= 23053 23055
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
= 58 252
imp 23063 89
all 23064
spec 19505 193 2738
spec 483 1 2738
mp 483 23066 23067
imp 1117 186
imp 6537 23069
spec 4636 17 4637
spec 23070 112 23071
+ 193 5
= 23073 17
spec 998 5 2738
+ 6 17
= 23076 1
+ 51 13
+ 168 5
= 1 23079
= 23079 1
+ 13487 5
= 23082 1
+ 51 18
= 23084 304
refl 22044
law 23086
subst 23085 8 13 20857 23087
+ 13487 1
+ 51 25
= 23089 23090
spec 22545 5 22546
spec 23091 1 23092
subst 23083 22044 23078 23088 23093
= 23079 13
refl 7
law 23096
subst 23095 6 10004 10046 23097
subst 23081 22543 23078 23094 23098
subst 23080 7 23078 23099 23097
+ 304 5
spec 22545 1 22546
spec 22544 5 23102
= 23076 42
refl 23073
law 23105
subst 23104 193 304 10278 23106
subst 23077 23101 23078 23103 23107
subst 23077 23078 7 23100 23108
subst 23077 7 17 2738 23109
mp 23074 23075 23110
intro 23111
mp 1000 23072 23112
mp 12459 23113 2738
mp 1360 23068 23114
* 19642 5
s 22413
= 23116 23117
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
* 18099 1
* 18098 18098
* 18098 23126
s 23127
= 23125 23128
imp 23129 89
all 23130
= 304 18098
imp 23132 89
all 23133
imp 23134 89
spec 932 957 2738
= 304 421
imp 23137 89
all 23138
imp 23139 89
imp 308 23140
imp 16330 23141
spec 816 168 2738
spec 23142 252 23143
mp 16326 23144 20235
mp 2307 23145 2738
mp 23135 23136 23146
* 531 400
s 23148
* 23149 5
s 22398
= 23150 23151
imp 23152 89
all 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
* 420 17
* 420 19641
* 23159 23160
+ 23161 5
* 19642 23162
= 23163 23117
imp 23164 89
all 23165
imp 23166 89
* 329 18098
* 12777 23168
+ 23169 1
spec 23156 23170 2738
* 18099 23170
* 18739 23169
s 23173
= 23172 23174
spec 23165 23169 2738
= 23163 1
* 18099 23169
+ 23178 23125
* 19642 23161
+ 23180 23116
= 23181 1
+ 23178 23128
* 19641 19641
* 19641 23184
s 23185
+ 23180 23186
= 23187 1
* 1070 23169
s 23189
+ 23178 23190
* 18652 23161
s 23192
+ 23180 23193
= 23194 1
+ 18099 1070
* 23196 23169
s 23197
+ 19642 18652
* 23199 23161
s 23200
* 1 23161
s 23202
= 23201 23203
= 1 18768
= 18768 1
+ 329 168
* 23207 395
s 23208
+ 420 329
* 23210 309
s 23211
= 23212 1
+ 18098 1070
s 23214
= 1 23199
+ 19642 1
+ 19641 1
s 23218
= 23217 23219
spec 11 18098 2738
spec 23220 1070 23221
refl 23196
law 23223
subst 23216 23196 23215 23222 23224
= 23212 193
* 23210 1
+ 600 616
= 23227 23228
+ 531 5
* 23230 1
* 531 1
+ 23232 59
= 23231 23233
all 23234
spec 80 329 2738
spec 23235 168 23236
spec 23229 395 23237
refl 23209
law 23239
subst 23226 23208 23214 23238 23240
subst 23213 23215 23196 23225 23241
s 15187
= 18768 23243
+ 329 17
s 23245
= 1 23210
addS 329 17
law 23248
refl 23207
law 23250
subst 23247 23207 23246 23249 23251
= 531 193
+ 420 112
= 1 23254
refl 23245
law 23256
subst 23255 23245 127 2738 23257
refl 420
law 23259
subst 23253 127 23245 23258 23260
subst 20830 23246 23207 23252 23261
refl 18739
law 23263
subst 23244 420 23207 23262 23264
subst 23206 23209 23196 23242 23265
subst 23205 18739 23196 23266 23264
refl 23198
law 23268
subst 23204 23196 18739 23267 23269
+ 23178 23189
s 23271
+ 23180 23192
s 23273
= 23274 193
= 1 23200
* 23199 1
* 19642 1
* 18652 1
+ 23278 23279
= 23277 23280
+ 23149 5
* 23282 1
* 23149 1
+ 23284 59
= 23283 23285
all 23286
spec 80 18099 2738
spec 23287 1070 23288
spec 23281 23169 23289
refl 23197
law 23291
subst 23276 23197 23271 23290 23292
refl 23272
law 23294
subst 23275 23271 23197 23293 23295
addS 23178 23189
law 23297
subst 23195 23272 23198 23296 23298
subst 23195 23198 23174 23270 23299
+ 23180 193
= 23187 23301
= 1 23192
= 23192 1
* 168 12777
* 395 23168
* 23305 23306
* 309 23160
* 1 23308
= 23309 23185
* 329 23159
= 1 23311
= 23311 1
* 329 16391
* 329 17
* 420 23315
= 23316 600
refl 23314
law 23318
subst 23317 16391 395 2738 23319
+ 22863 355
+ 1307 23321
+ 5 23322
= 1 23316
= 23316 1
+ 5 1307
* 4947 23326
* 15405 21253
= 23328 1
+ 23326 23321
+ 21253 1
+ 17 9115
= 23331 23332
spec 20580 1307 20581
spec 23333 23321 23334
* 51 23326
* 112 23326
+ 23336 23337
* 51 21253
* 127 21253
+ 23339 23340
= 23341 1
+ 23326 23337
+ 21253 23340
= 23344 23331
= 23340 1
+ 355 22863
= 10465 10391
spec 15 355 2738
spec 23348 22863 23349
* 112 1307
+ 148 23351
* 127 9114
+ 146 23353
= 23354 1
+ 355 23351
+ 10390 23353
= 23357 10465
= 23353 1
* 5 934
* 17 1429
= 23361 70
refl 23360
law 23363
subst 23362 934 9114 21615 23364
* 355 17
* 10390 1
* 17 6538
= 23367 23368
spec 22594 112 22595
spec 23369 17 23370
* 148 17
* 146 112
= 23373 798
refl 23372
law 23375
subst 23374 148 355 21943 23376
= 1 23373
* 146 1
* 127 70
= 23379 23380
spec 15308 5 15309
spec 23381 17 23382
subst 23378 23372 23351 23383 23376
subst 23359 23372 23366 23377 23384
subst 23359 23366 23360 23371 23385
subst 23359 23360 22863 23365 23386
refl 23356
law 23388
subst 23358 23351 22863 23387 23389
+ 1 23353
= 23354 23391
refl 23352
law 23393
subst 23392 148 355 21943 23394
subst 23355 23356 23347 23390 23395
* 127 25
+ 146 6538
= 23397 23398
* 252 8
+ 9565 9850
= 23400 23401
all 23402
spec 74 112 2738
spec 23403 5 23404
spec 23399 1307 23405
subst 23346 23352 23347 23396 23406
subst 23346 23347 23321 23350 23407
refl 23343
law 23409
subst 23345 23337 23321 23408 23410
+ 1 23340
= 23341 23412
= 23339 1
* 51 1307
+ 218 23415
+ 5028 21988
= 23417 1
+ 5 23415
+ 17 21988
= 23420 25
spec 56 1307 2738
refl 23419
law 23423
subst 23421 23415 1307 23422 23424
+ 1 21988
= 23417 23426
refl 23416
law 23428
subst 23427 218 5 22002 23429
subst 23418 23419 23326 23425 23430
spec 22009 1307 22015
subst 23414 23416 23326 23431 23432
refl 23338
law 23434
subst 23413 23336 23326 23433 23435
subst 23342 23343 23330 23411 23436
spec 22108 23326 22109
subst 23329 23338 23330 23437 23438
subst 23329 23330 23323 23335 23439
* 4947 16391
* 15405 23315
= 23442 22106
= 23315 1
* 13487 5
* 4947 17
= 23446 1
+ 218 69
+ 5028 934
= 23449 1
+ 5 69
+ 17 934
= 23452 25
refl 23451
law 23454
subst 23453 69 1307 13385 23455
= 23449 13502
refl 23448
law 23458
subst 23457 218 5 22002 23459
subst 23450 23451 23326 23456 23460
= 22088 22091
spec 11836 17 11837
spec 23462 5 23463
subst 23447 23448 23326 23461 23464
= 23315 13808
refl 16391
law 23467
subst 23466 168 13487 15395 23468
subst 23444 23445 23326 23465 23469
refl 23441
law 23471
subst 23443 16391 23326 23470 23472
* 1 23315
= 23316 23474
subst 23475 329 4947 4982 23319
subst 23325 23441 23327 23473 23476
subst 23325 23327 23323 23440 23477
subst 23324 23314 23323 23478 23319
+ 5 355
* 13487 23480
+ 17 10390
* 4947 23482
= 23483 1
+ 1307 22863
+ 23480 23485
+ 9114 22961
+ 23482 23487
= 23488 1
+ 355 23485
+ 5 23490
+ 10390 23487
+ 17 23492
= 23493 25
= 23492 1
+ 1307 23347
+ 10390 22961
+ 9114 23497
= 23498 9115
refl 23496
law 23500
subst 23499 23347 23321 23350 23501
+ 10390 9115
+ 9114 10465
= 23503 23504
+ 1219 8
+ 5 10466
= 23506 23507
all 23508
spec 34 355 2738
spec 23509 1307 23510
spec 23505 22863 23511
subst 23495 23496 23322 23502 23512
refl 23491
law 23514
subst 23494 23490 23322 23513 23515
+ 23482 1
+ 17 10465
= 23517 23518
spec 20580 355 20581
spec 23519 23485 23520
subst 23489 23491 23323 23516 23521
* 51 23480
* 17 23480
+ 23523 23524
* 51 23482
* 112 23482
+ 23526 23527
= 23528 1
+ 23480 23524
+ 23482 23527
= 23531 23517
= 23527 1
+ 69 22997
* 112 10390
+ 934 23535
= 23536 1
+ 1307 22997
+ 9114 23535
= 23539 9115
= 23535 1
* 1307 112
spec 22630 112 22631
* 934 127
= 23544 15297
refl 23007
law 23546
subst 23545 69 1307 13385 23547
= 1 23544
spec 22905 112 22906
subst 23549 23007 22997 23550 23547
subst 23541 23007 23542 23548 23551
subst 23541 23542 22863 23543 23552
refl 23538
law 23554
subst 23540 22997 22863 23553 23555
+ 1 23535
= 23536 23557
refl 23534
law 23559
subst 23558 69 1307 13385 23560
subst 23537 23538 23485 23556 23561
* 112 25
+ 934 882
= 23563 23564
spec 11785 5 11786
spec 23565 355 23566
subst 23533 23534 23485 23562 23567
refl 23530
law 23569
subst 23532 23524 23485 23568 23570
+ 1 23527
= 23528 23572
= 23526 1
+ 218 22667
* 51 10390
+ 5028 23576
= 23577 1
+ 5 22667
+ 17 23576
= 23580 25
spec 56 355 2738
refl 23579
law 23583
subst 23581 22667 355 23582 23584
+ 1 23576
= 23577 23586
refl 23575
law 23588
subst 23587 218 5 22002 23589
subst 23578 23579 23480 23585 23590
spec 22009 355 22015
subst 23574 23575 23480 23591 23592
refl 23525
law 23594
subst 23573 23523 23480 23593 23595
subst 23529 23530 23486 23571 23596
spec 23462 23480 23463
subst 23484 23525 23486 23597 23598
subst 23484 23486 23323 23522 23599
* 13487 12777
* 4947 23159
= 23602 22088
= 23159 1
* 4947 5
* 15405 17
= 23606 1
+ 218 148
+ 5028 146
= 23609 1
+ 5 148
+ 17 146
= 23612 25
refl 23611
law 23614
subst 23613 148 355 21943 23615
+ 1 146
= 23609 23617
refl 23608
law 23619
subst 23618 218 5 22002 23620
subst 23610 23611 23480 23616 23621
spec 22108 5 22109
subst 23607 23608 23480 23622 23623
= 23159 13808
refl 12777
law 23626
subst 23625 329 4947 4982 23627
subst 23604 23605 23480 23624 23628
refl 23601
law 23630
subst 23603 12777 23480 23629 23631
* 1 23159
= 23311 23633
refl 23305
law 23635
subst 23634 168 13487 15395 23636
subst 23313 23601 23481 23632 23637
subst 23313 23481 23323 23600 23638
subst 23313 23323 23314 23479 23639
subst 23313 23314 18098 23320 23640
subst 23312 23305 18098 23641 23636
* 19641 1
= 23643 23185
= 1 23308
= 23308 1
* 395 329
* 23647 18098
* 309 420
* 23649 19641
* 1 19641
= 23650 23651
= 10249 15187
spec 66 395 2738
spec 23653 329 23654
refl 23648
law 23656
subst 23652 23647 18098 23655 23657
= 1 23650
* 23649 1
* 309 600
= 23660 23661
* 10313 1
* 400 59
= 23663 23664
all 23665
spec 86 395 2738
spec 23666 329 23667
spec 23662 18098 23668
subst 23659 23648 23306 23669 23657
subst 23646 23648 23126 23658 23670
refl 23306
law 23672
subst 23645 23306 23126 23671 23673
refl 23127
law 23675
subst 23644 23126 23306 23674 23676
subst 23310 18098 23305 23642 23677
* 23159 1
* 18652 23679
* 23311 10249
= 23680 23681
* 18698 59
* 400 1
* 421 23684
= 23683 23685
all 23686
* 531 17
* 23688 59
* 532 70
= 23689 23690
all 23691
all 23692
spec 940 168 2738
spec 23693 395 23694
spec 23687 12777 23695
spec 23682 23168 23696
subst 23304 23307 23127 23678 23697
refl 23189
law 23699
subst 23303 23189 23127 23698 23700
refl 23183
law 23702
subst 23302 23127 23189 23701 23703
subst 23188 23191 23174 23300 23704
+ 23180 1
= 23181 23706
refl 23179
law 23708
subst 23707 23125 23128 2738 23709
subst 23182 23183 23174 23705 23710
+ 23161 1
* 19642 23712
+ 23180 23278
= 23713 23714
* 23149 8
+ 23150 23284
= 23716 23717
all 23718
spec 74 18099 2738
spec 23719 23169 23720
spec 23715 1 23721
subst 23177 23179 23174 23711 23722
mp 23175 23176 23723
intro 23724
mp 23167 23171 23725
intro 23726
mp 23158 2738 23727
intro 23728
gen 23729
mp 23131 23147 23730
intro 23731
dne 23732
mp 23124 2738 23733
intro 23734
gen 23735
mp 23065 23115 23736
intro 23737
dne 23738
mp 23062 2738 23739
intro 23740
gen 23741
mp 291 2738 23742
intro 23743
dne 23744
intro 23745
intro 23746
intro 23747
intro 23748
gen 23749
gen 23750
gen 23751
gen 23752
mp 978 23052 23753
intro 23754
* 1429 69
= 23756 1
* 112 83
* 112 69
* 127 23759
= 23760 1
* 112 21544
* 146 148
= 1 23763
spec 23381 70 23382
refl 936
law 23766
subst 23764 936 23762 23765 23767
= 23760 6538
= 23759 1
* 17 148
= 1 23771
= 23771 1
= 23771 70
refl 21544
law 23775
subst 23774 70 13808 22616 23776
subst 23773 22995 22859 23016 23777
subst 23772 21544 22859 23778 23776
* 17 64
= 23351 1
* 1 69
= 23360 59
refl 23782
law 23784
subst 23783 69 1307 13385 23785
* 13808 5
spec 22610 5 22611
* 70 5
= 23372 13808
refl 23789
law 23791
subst 23790 70 13808 22616 23792
= 1 23372
spec 22593 5 22621
subst 23794 23789 23780 23795 23792
subst 23781 23789 23787 23793 23796
subst 23781 23787 23782 23788 23797
subst 23781 23782 22859 23786 23798
= 23759 882
refl 83
law 23801
subst 23800 59 64 22586 23802
subst 23770 23780 22859 23799 23803
subst 23770 22859 21544 23779 23804
refl 23758
law 23806
subst 23769 83 21544 23805 23807
subst 23761 23762 936 23768 23808
spec 21923 59 21924
subst 23757 23758 936 23809 23810
gen 23811
gen 23812
gen 23813
gen 23814
mp 941 23755 23815
intro 23816
* 17 22497
s 23818
= 16394 23819
imp 23820 89
all 23821
imp 23822 89
s 59
* 6 23824
= 23825 927
spec 23821 23824 2738
s 64
* 193 23828
* 1 1
* 1 23830
s 23831
= 23829 23832
* 6 5
s 23834
* 17140 23835
= 23836 1
+ 23830 23831
+ 23830 23838
+ 23830 23839
+ 1 23840
+ 1 23841
+ 1 23842
+ 51 23843
+ 51 23844
* 193 193
* 193 23846
s 23847
* 6 6
* 6 23849
s 23850
= 1 23851
= 23851 1
+ 23844 51
+ 925 926
+ 925 23855
+ 925 23856
+ 5 23857
+ 5 23858
+ 5 23859
+ 51 23860
+ 23861 51
= 23862 1
+ 23843 51
+ 51 23864
+ 23860 51
+ 51 23866
= 23867 304
= 23866 1
+ 51 23842
+ 1 23870
spec 22045 23842 22047
+ 23842 51
+ 1 23873
+ 23859 51
+ 5 23875
= 23876 8
= 23875 1
+ 51 23841
+ 1 23879
spec 22045 23841 22047
+ 23841 51
+ 1 23882
+ 23858 51
+ 5 23884
= 23885 8
= 23884 1
+ 51 23840
+ 1 23888
spec 22045 23840 22047
+ 23840 51
+ 1 23891
+ 23857 51
+ 5 23893
= 23894 8
= 23893 1
+ 51 23839
+ 23830 23897
+ 925 304
+ 925 1
+ 51 23900
= 23899 23901
+ 22497 8
+ 22497 1
+ 5 23904
= 23903 23905
all 23906
spec 34 23830 2738
spec 23907 51 23908
spec 23902 23839 23909
+ 23839 51
+ 23830 23911
+ 23856 51
+ 925 23913
= 23914 23900
= 23913 1
+ 51 23838
+ 23830 23917
spec 23902 23838 23909
+ 23838 51
+ 23830 23920
+ 23855 51
+ 925 23922
= 23923 23900
= 23922 1
+ 51 23831
+ 23830 23926
spec 23902 23831 23909
+ 23831 51
+ 23830 23929
+ 926 51
+ 925 23931
= 23932 23900
+ 926 1
+ 1 926
= 23934 23935
spec 15 23831 2738
spec 23936 51 23937
refl 23930
law 23939
subst 23933 23929 23926 23938 23940
+ 23855 1
+ 925 23934
= 23942 23943
+ 22497 5
+ 23945 1
= 23946 23903
all 23947
spec 23 23830 2738
spec 23948 23831 23949
spec 23944 51 23950
subst 23925 23930 23927 23941 23951
subst 23925 23927 23917 23928 23952
refl 23921
law 23954
subst 23924 23920 23917 23953 23955
+ 23856 1
+ 925 23942
= 23957 23958
spec 23948 23838 23949
spec 23959 51 23960
subst 23916 23921 23918 23956 23961
subst 23916 23918 23897 23919 23962
refl 23912
law 23964
subst 23915 23911 23897 23963 23965
+ 23857 1
+ 925 23957
= 23967 23968
spec 23948 23839 23949
spec 23969 51 23970
subst 23896 23912 23898 23966 23971
subst 23896 23898 23888 23910 23972
refl 23892
law 23974
subst 23895 23891 23888 23973 23975
+ 23858 1
+ 5 23967
= 23977 23978
spec 22 23840 20616
spec 23979 51 23980
subst 23887 23892 23889 23976 23981
subst 23887 23889 23879 23890 23982
refl 23883
law 23984
subst 23886 23882 23879 23983 23985
+ 23859 1
+ 5 23977
= 23987 23988
spec 22 23841 20616
spec 23989 51 23990
subst 23878 23883 23880 23986 23991
subst 23878 23880 23870 23881 23992
refl 23874
law 23994
subst 23877 23873 23870 23993 23995
+ 23860 1
+ 5 23987
= 23997 23998
spec 22 23842 20616
spec 23999 51 24000
subst 23869 23874 23871 23996 24001
subst 23869 23871 23844 23872 24002
refl 23865
law 24004
subst 23868 23864 23844 24003 24005
+ 23861 1
+ 51 23997
= 24007 24008
spec 22545 23843 22546
spec 24009 51 24010
subst 23863 23865 23845 24006 24011
s 23844
= 1 23862
+ 23844 0
s 24015
+ 23861 0
s 24017
= 24018 193
add0 23844
law 24020
refl 24016
law 24022
subst 24019 24015 23844 24021 24023
addS 23844 0
law 24025
subst 23863 24016 24013 24024 24026
refl 23854
law 24028
subst 24014 23854 24013 24027 24029
= 23851 193
= 23850 1
+ 1 23830
+ 1 24033
+ 51 24034
* 304 24035
+ 5 925
+ 5 24037
+ 51 24038
* 10004 24039
= 24040 1
+ 1 23839
+ 24035 24042
+ 5 23856
+ 24039 24044
= 24045 1
+ 24034 24042
+ 51 24047
+ 24038 24044
+ 51 24049
= 24050 304
= 24049 1
+ 24033 24042
+ 1 24053
+ 24037 24044
+ 5 24055
= 24056 8
= 24055 1
+ 23830 24042
+ 1 24059
+ 925 24044
+ 5 24061
= 24062 8
+ 925 8
+ 5 23900
= 24064 24065
spec 23907 1 23908
spec 24066 23839 24067
refl 24060
law 24069
subst 24063 24059 23841 24068 24070
+ 24037 1
= 24072 24065
spec 22 23830 20616
spec 24073 24042 24074
subst 24058 24060 23842 24071 24075
refl 24054
law 24077
subst 24057 24053 23842 24076 24078
+ 24038 1
+ 5 24072
= 24080 24081
spec 22 24033 20616
spec 24082 24042 24083
subst 24052 24054 23843 24079 24084
refl 24048
law 24086
subst 24051 24047 23843 24085 24087
+ 24039 1
+ 51 24080
= 24089 24090
spec 22545 24034 22546
spec 24091 24042 24092
subst 24046 24048 23844 24088 24093
* 51 24035
* 1 24035
+ 24095 24096
* 51 24039
* 5 24039
+ 24098 24099
= 24100 1
+ 24035 24096
+ 24039 24099
= 24103 24089
= 24099 1
* 1 24034
+ 52 24106
* 5 24038
+ 20667 24108
= 24109 1
+ 1 24106
+ 5 24108
= 24112 8
= 24108 1
* 1 24033
+ 23830 24115
* 5 24037
+ 925 24117
= 24118 23900
* 5 8
+ 925 59
= 24120 24121
spec 73 1 20719
spec 24122 23830 24123
refl 24116
law 24125
subst 24119 24115 23838 24124 24126
spec 24122 24033 24123
subst 24114 24116 23839 24127 24128
refl 24111
law 24130
subst 24113 24106 23839 24129 24131
+ 1 24108
= 24109 24133
refl 24107
law 24135
subst 24134 52 1 20727 24136
subst 24110 24111 24042 24132 24137
spec 20734 24034 20735
subst 24105 24107 24042 24138 24139
refl 24102
law 24141
subst 24104 24096 24042 24140 24142
+ 1 24099
= 24100 24144
= 24098 1
* 51 24034
+ 22664 24147
* 51 24038
+ 22664 24149
= 24150 1
+ 51 24147
+ 51 24149
= 24153 304
= 24149 1
* 51 24033
+ 55 24156
* 51 24037
+ 218 24158
= 24159 1
+ 1 24156
+ 5 24158
= 24162 8
= 24158 1
* 51 23830
+ 55 24165
* 51 925
+ 218 24167
= 24168 1
+ 1 24165
+ 5 24167
= 24171 8
spec 56 23830 2738
refl 24170
law 24174
subst 24172 24165 23830 24173 24175
+ 1 24167
= 24168 24177
refl 24166
law 24179
subst 24178 55 1 6620 24180
subst 24169 24170 24033 24176 24181
spec 22013 1 22014
spec 22012 23830 24183
subst 24164 24166 24033 24182 24184
refl 24161
law 24186
subst 24163 24156 24033 24185 24187
+ 1 24158
= 24159 24189
refl 24157
law 24191
subst 24190 55 1 6620 24192
subst 24160 24161 24034 24188 24193
spec 22012 24033 24183
subst 24155 24157 24034 24194 24195
refl 24152
law 24197
subst 24154 24147 24034 24196 24198
+ 1 24149
= 24150 24200
refl 24148
law 24202
subst 24201 22664 51 22679 24203
subst 24151 24152 24035 24199 24204
spec 22686 24034 22687
subst 24146 24148 24035 24205 24206
refl 24097
law 24208
subst 24145 24095 24035 24207 24209
subst 24101 24102 24043 24143 24210
spec 11836 1 11837
spec 11835 24035 24212
subst 24041 24097 24043 24211 24213
subst 24041 24043 23844 24094 24214
* 304 23846
* 10004 23849
= 24217 11833
= 23849 1
* 304 304
* 10004 10004
= 24221 1
+ 304 24033
spec 22544 24033 23102
* 1 304
+ 22684 24225
* 51 10004
* 5 10004
+ 24227 24228
= 24229 1
+ 304 24225
+ 10004 24228
= 24232 22543
= 24228 1
+ 52 23830
+ 20667 925
+ 1 925
= 24236 24237
refl 24235
law 24239
subst 24238 52 1 20727 24240
spec 20734 1 20735
subst 24234 24235 24033 24241 24242
refl 24231
law 24244
subst 24233 24225 24033 24243 24245
+ 1 24228
= 24229 24247
= 24227 1
+ 22664 218
= 24250 1
+ 51 55
+ 51 218
= 24253 304
refl 24252
law 24255
subst 24254 55 1 6620 24256
+ 1 218
= 24250 24258
refl 22685
law 24260
subst 24259 22664 51 22679 24261
subst 24251 24252 304 24257 24262
spec 22686 1 22687
subst 24249 22685 304 24263 24264
refl 24226
law 24266
subst 24248 22684 304 24265 24267
subst 24230 24231 24223 24246 24268
spec 11835 304 24212
subst 24222 24226 24223 24269 24270
subst 24222 24223 24035 24224 24271
* 304 193
* 10004 6
= 24274 11833
refl 24273
law 24276
subst 24275 193 304 10278 24277
* 1 6
= 23849 24279
refl 23846
law 24281
subst 24280 193 304 10278 24282
subst 24219 24273 24220 24278 24283
subst 24219 24220 24035 24272 24284
refl 24216
law 24286
subst 24218 23846 24035 24285 24287
* 1 23849
= 23850 24289
refl 23847
law 24291
subst 24290 193 304 10278 24292
subst 24032 24216 24036 24288 24293
subst 24032 24036 23844 24215 24294
refl 23848
law 24296
subst 24031 23847 23844 24295 24297
subst 23853 24013 23854 24030 24298
subst 23853 23854 23845 24012 24299
subst 23852 23848 23845 24300 24297
+ 51 304
+ 51 24033
* 24302 24303
+ 51 10004
+ 51 24037
* 24305 24306
= 24307 1
+ 1 24042
+ 51 24309
+ 24303 24310
+ 5 24044
+ 51 24312
+ 24306 24313
= 24314 1
+ 24033 24310
+ 51 24316
+ 24037 24313
+ 51 24318
= 24319 304
= 24318 1
+ 23830 24310
+ 1 24322
+ 925 24313
+ 5 24324
= 24325 8
= 24324 1
+ 23830 24309
+ 51 24328
+ 925 24312
+ 51 24330
= 24331 304
= 24330 1
spec 24066 24042 24067
subst 24333 24060 23842 24071 24334
refl 24329
law 24336
subst 24332 24328 23842 24335 24337
spec 23902 24309 23909
subst 24327 24329 23870 24338 24339
refl 24323
law 24341
subst 24326 24322 23870 24340 24342
spec 24073 24310 24074
subst 24321 24323 23871 24343 24344
subst 24321 23871 23844 23872 24345
refl 24317
law 24347
subst 24320 24316 23844 24346 24348
+ 24306 1
+ 51 24072
= 24350 24351
spec 22545 24033 22546
spec 24352 24310 24353
subst 24315 24317 23845 24349 24354
* 51 24303
* 304 24303
+ 24356 24357
* 51 24306
* 10004 24306
+ 24359 24360
= 24361 1
+ 24303 24357
+ 24306 24360
= 24364 24350
= 24360 1
+ 1 23838
+ 24303 24367
+ 5 23855
+ 24306 24369
= 24370 1
+ 24033 24367
+ 51 24372
+ 24037 24369
+ 51 24374
= 24375 304
= 24374 1
+ 23830 24367
+ 1 24378
+ 925 24369
+ 5 24380
= 24381 8
spec 24066 23838 24067
refl 24379
law 24384
subst 24382 24378 24042 24383 24385
spec 24073 24367 24074
subst 24377 24379 24309 24386 24387
refl 24373
law 24389
subst 24376 24372 24309 24388 24390
spec 24352 24367 24353
subst 24371 24373 24310 24391 24392
* 1 24303
+ 24356 24394
* 5 24306
+ 24359 24396
= 24397 1
+ 24303 24394
+ 24306 24396
= 24400 24350
= 24396 1
+ 52 24115
+ 20667 24117
= 24404 1
+ 1 24115
+ 5 24117
= 24407 8
refl 24406
law 24409
subst 24408 24115 23838 24124 24410
+ 1 24117
= 24404 24412
refl 24403
law 24414
subst 24413 52 1 20727 24415
subst 24405 24406 24367 24411 24416
spec 20734 24033 20735
subst 24402 24403 24367 24417 24418
refl 24399
law 24420
subst 24401 24394 24367 24419 24421
+ 1 24396
= 24397 24423
= 24359 1
+ 22664 24156
+ 22664 24158
= 24427 1
+ 51 24156
+ 51 24158
= 24430 304
refl 24429
law 24432
subst 24431 24156 24033 24185 24433
= 24427 24189
refl 24426
law 24436
subst 24435 22664 51 22679 24437
subst 24428 24429 24303 24434 24438
spec 22686 24033 22687
subst 24425 24426 24303 24439 24440
refl 24395
law 24442
subst 24424 24356 24303 24441 24443
subst 24398 24399 24368 24422 24444
spec 11835 24303 24212
subst 24366 24395 24368 24445 24446
subst 24366 24368 24310 24393 24447
refl 24363
law 24449
subst 24365 24357 24310 24448 24450
+ 1 24360
= 24361 24452
refl 24358
law 24454
subst 24453 24356 24303 24441 24455
subst 24362 24363 24311 24451 24456
* 24305 1
+ 55 11833
= 24458 24459
spec 11836 304 11837
spec 24460 24303 24461
subst 24308 24358 24311 24457 24462
subst 24308 24311 23845 24355 24463
* 193 1
s 24465
* 24302 24466
* 24305 23835
= 24468 24458
= 23835 1
+ 24033 51
+ 24037 51
= 24472 1
+ 51 23830
+ 1 24474
spec 22045 23830 22047
+ 23830 51
+ 1 24477
+ 925 51
+ 5 24479
= 24480 8
= 23900 24237
spec 15 23830 2738
spec 24482 51 24483
refl 24478
law 24485
subst 24481 24477 24474 24484 24486
spec 24073 51 24074
subst 24473 24478 24475 24487 24488
subst 24473 24475 24303 24476 24489
s 24033
= 1 24472
+ 24033 0
s 24493
+ 24037 0
s 24495
= 24496 193
add0 24033
law 24498
refl 24494
law 24500
subst 24497 24493 24033 24499 24501
addS 24033 0
law 24503
subst 24473 24494 24491 24502 24504
refl 24471
law 24506
subst 24492 24471 24491 24505 24507
= 23835 193
= 23834 1
* 304 1
* 10004 5
= 24512 1
+ 55 23830
+ 218 925
= 24515 24237
refl 24514
law 24517
subst 24516 55 1 6620 24518
spec 11835 1 24212
subst 24513 24514 24033 24519 24520
= 23834 64
refl 24465
law 24523
subst 24522 193 304 10278 24524
subst 24510 24511 24033 24521 24525
refl 24466
law 24527
subst 24509 24465 24033 24526 24528
subst 24470 24491 24471 24508 24529
subst 24470 24471 24303 24490 24530
refl 24467
law 24532
subst 24469 24466 24303 24531 24533
* 1 23835
= 23836 24535
s 193
= 17140 1
+ 304 51
+ 10004 51
= 24540 1
+ 51 10260
+ 51 10023
= 24543 304
refl 24542
law 24545
subst 24544 10260 304 10262 24546
spec 22544 51 23102
subst 24541 24542 24302 24547 24548
s 304
= 1 24540
+ 304 0
s 24552
+ 10004 0
s 24554
= 24555 193
add0 304
law 24557
refl 24553
law 24559
subst 24556 24552 304 24558 24560
addS 304 0
law 24562
subst 24541 24553 24550 24561 24563
refl 24539
law 24565
subst 24551 24539 24550 24564 24566
= 17140 193
refl 24537
law 24569
subst 24568 193 304 10278 24570
subst 24538 24550 24539 24567 24571
subst 24538 24539 24302 24549 24572
* 24537 24466
refl 24574
law 24575
subst 24536 24537 24302 24573 24576
subst 23837 24467 24304 24534 24577
subst 23837 24304 23845 24464 24578
subst 23837 23845 23848 24301 24579
subst 23833 193 5 16759 24580
mp 23826 23827 24581
intro 24582
mp 23823 2738 24583
intro 24584
gen 24585
mp 196 16752 24586
intro 24587
dne 24588
intro 24589
gen 24590
mp 933 23817 24591
intro 24592
mp 192 16947 16628
intro 24594
gen 24595
mp 924 24593 24596
intro 24597
imp 1263 908
imp 308 24599
all 24600
imp 24601 912
imp 24602 89
imp 24603 89
imp 308 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 920 24609
all 24610
imp 1306 908
imp 308 24612
all 24613
imp 24614 200
imp 24615 89
imp 24616 89
imp 308 24617
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
ind 920
= 59 168
imp 24624 89
all 24625
imp 24626 89
imp 1306 24627
imp 308 24628
all 24629
imp 102 89
imp 24630 24631
imp 24632 89
imp 24633 89
imp 483 24634
imp 24635 89
spec 24620 193 2738
mp 483 2738 23067
spec 13082 0 14030
mp 308 24639 2738
mp 1306 24640 2738
mp 1302 17116 24641
intro 24642
dne 24643
intro 24644
intro 24645
gen 24646
mp 24630 2738 24647
mp 102 24648 20003
intro 24649
mp 24633 24638 24650
intro 24651
mp 24636 24637 24652
intro 24653
mp 24622 24623 24654
imp 17276 908
imp 308 24656
all 24657
imp 24658 17031
imp 24659 89
imp 24660 89
imp 308 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
* 5 168
= 304 24667
imp 24668 89
all 24669
imp 24670 89
* 17 329
= 59 24672
imp 24673 89
all 24674
imp 24675 89
imp 1263 24676
imp 308 24677
all 24678
= 113 24667
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
imp 24679 24684
imp 24685 89
imp 24686 89
imp 24671 24687
imp 24688 89
spec 24664 24279 2738
spec 816 1 2738
spec 815 6 24691
mp 308 24692 2738
mp 1259 24693 17310
mp 24671 2738 24694
= 1 168
imp 24696 89
= 70 112
imp 24698 89
all 24699
imp 24700 89
= 70 148
imp 24702 89
all 24703
imp 24704 89
imp 24701 24705
spec 893 1 2738
spec 892 5 24707
spec 24706 168 24708
imp 562 993
imp 308 24710
spec 24711 1 2738
mp 308 24712 2738
spec 895 17 22379
spec 209 168 22377
mp 1263 24715 2738
mp 24697 24716 2738
mp 628 24714 24717
mp 451 24713 24718
mp 908 24709 24719
mp 24676 2738 24720
intro 24721
= 64 24667
spec 24674 5 2738
= 13808 24672
subst 1950 1 168 2738 6463
* 1 329
= 616 24727
spec 66 168 2738
spec 24728 5 24729
subst 24725 168 1 24726 24730
mp 24723 24724 24731
intro 24732
mp 24676 2738 24733
intro 24734
mp 24697 24722 24735
intro 24736
dne 24737
intro 24738
intro 24739
gen 24740
mp 24679 2738 24741
= 8 24667
imp 24743 89
all 24744
imp 24745 89
spec 12317 1 12318
spec 12917 24279 24747
mp 121 24748 2738
spec 903 1 2738
spec 902 6 24750
mp 1259 24751 17310
mp 24746 24749 24752
mp 24683 24742 24753
intro 24754
mp 24686 24695 24755
intro 24756
mp 24689 24690 24757
intro 24758
intro 24759
mp 121 2738 2738
intro 24761
intro 24762
mp 913 2738 24763
intro 24764
dne 24765
mp 121 24760 24766
intro 24767
mp 911 2738 2738
intro 24769
intro 24770
mp 913 2738 24771
intro 24772
dne 24773
mp 911 24768 24774
intro 24775
mp 914 2738 2738
intro 24777
intro 24778
mp 916 2738 24779
intro 24780
dne 24781
mp 914 24776 24782
intro 24783
mp 916 2738 19330
intro 24785
dne 24786
mp 308 24784 24787
intro 24788
mp 917 24789 2738
mp 24666 2738 24790
intro 24791
gen 24792
mp 919 2738 24793
intro 24794
dne 24795
intro 24796
gen 24797
mp 24611 24655 24798
gen 24799
mp 922 24598 24800
intro 24801
+ 11761 1
= 24803 69
imp 24804 89
all 24805
imp 24806 89
= 25 11761
imp 24808 89
all 24809
imp 24810 89
= 113 11763
imp 24812 89
all 24813
imp 24814 89
= 12237 5
imp 24816 89
all 24817
imp 24818 89
imp 24819 121
imp 24815 24820
spec 12918 20667 12919
spec 24821 59 24822
= 5 20667
imp 1446 121
spec 110 5 2738
spec 24825 20667 24826
= 1 11761
refl 20667
law 24829
subst 24828 20667 5 15081 24830
mp 24824 24827 24831
mp 24811 24823 24832
= 12237 148
imp 24834 89
all 24835
imp 24836 89
imp 308 24837
imp 13185 24838
all 13191
= 8251 148
imp 24841 89
all 24842
imp 24843 89
imp 108 24844
imp 16370 24845
all 24846
all 24847
spec 157 5 2738
spec 24848 5 24849
spec 24840 51 24850
spec 24839 1 24851
mp 19361 24852 19363
mp 308 24853 2738
mp 24807 24833 24854
intro 24855
gen 24856
gen 24857
mp 904 24802 24858
intro 24859
+ 10027 1
= 24861 10023
imp 24862 89
all 24863
imp 24864 89
= 15428 18
imp 24866 89
all 24867
imp 24868 89
imp 24869 12915
all 24870
spec 166 5 2738
spec 24871 1 24872
spec 164 51 24873
= 169 10023
imp 24875 89
all 24876
imp 24877 89
= 24861 168
imp 24879 89
all 24880
imp 24881 89
+ 4950 1
= 24883 329
imp 24884 89
all 24885
imp 24886 89
= 24883 5
imp 24888 89
all 24889
imp 24890 89
imp 4633 24891
imp 24887 24892
+ 4955 1
= 24894 17
imp 24895 89
all 24896
imp 24897 89
= 24894 5
imp 24899 89
all 24900
imp 24901 89
imp 108 24902
imp 24898 24903
all 24904
spec 125 10023 2738
spec 24905 6 24906
spec 24893 10260 24907
= 10023 6
imp 10029 24891
spec 110 10023 2738
spec 24910 6 24911
refl 6
law 24913
subst 24696 6 10004 10046 24914
subst 10029 10004 6 24915 10026
mp 24909 24912 24916
mp 24882 24908 24917
= 7 10023
imp 24919 89
all 24920
imp 24921 89
imp 186 4633
imp 16378 24923
spec 19420 193 19421
spec 24924 10260 24925
mp 173 24926 2738
= 193 10260
imp 10259 186
spec 110 193 2738
spec 24929 10260 24930
subst 10263 10260 304 10262 10276
subst 10259 304 10260 24932 10278
mp 24928 24931 24933
mp 24922 24927 24934
mp 24878 24918 24935
mp 24865 24874 24936
intro 24937
gen 24938
gen 24939
mp 897 24860 24940
intro 24941
= 6538 934
imp 24943 89
all 24944
imp 24945 89
* 112 64
= 24947 69
spec 24944 64 2738
* 127 1307
= 24950 1
* 882 5
* 1439 17
= 24953 13808
refl 24952
law 24955
subst 24954 882 17 2738 24956
= 1 24953
spec 10420 5 15310
subst 24958 24952 24947 24959 24956
subst 24951 24952 69 24957 24960
mp 24948 24949 24961
intro 24962
mp 24946 2738 24963
intro 24964
gen 24965
mp 885 2738 24966
intro 24967
dne 24968
intro 24969
gen 24970
gen 24971
gen 24972
mp 894 24942 24973
intro 24974
= 7 355
imp 24976 89
all 24977
imp 24978 89
imp 503 505
= 330 253
imp 24981 89
all 24982
imp 24983 89
imp 24984 89
imp 451 24985
imp 24986 89
imp 24987 89
imp 15734 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 387 24993
imp 495 24994
imp 24995 89
imp 9113 24996
imp 24997 89
imp 24998 89
imp 24980 24999
imp 25000 89
imp 859 25001
imp 204 25002
imp 797 25003
imp 387 25004
imp 495 25005
imp 1665 393
= 563 691
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
imp 562 25012
imp 25013 89
imp 25014 89
imp 12473 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 499 25020
imp 1660 25021
imp 25022 89
imp 506 25023
imp 25024 89
imp 25025 89
imp 25007 25026
imp 25027 89
imp 24984 25028
imp 451 25029
imp 1554 25030
imp 499 25031
imp 1660 25032
all 25033
= 563 310
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
imp 562 25039
imp 25040 89
imp 25041 89
imp 15812 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
imp 499 25047
imp 12399 25048
imp 25049 89
imp 506 25050
imp 25051 89
imp 25052 89
imp 17471 25053
imp 25054 89
imp 16984 25055
imp 451 25056
imp 16980 25057
imp 499 25058
imp 12399 25059
all 25060
all 25061
spec 592 17 2738
spec 25062 1 25063
spec 25034 5 25064
spec 25006 1 25065
mp 383 25066 2738
imp 797 308
imp 1554 308
all 25069
spec 835 17 2738
spec 13080 17 13085
mp 1483 25072 13087
mp 383 25073 2738
mp 499 25071 25074
spec 25070 5 25075
spec 25068 1 25076
mp 831 25077 2738
mp 308 25067 25078
mp 831 25079 2738
mp 92 25080 22146
+ 219 1
= 25082 355
imp 25083 89
all 25084
imp 25085 89
= 7 219
imp 25087 89
all 25088
imp 25089 89
= 169 5029
imp 25091 89
all 25092
imp 25093 89
= 5030 5
imp 25095 89
all 25096
imp 25097 89
imp 25098 186
imp 25094 25099
s 55
spec 4636 25101 4637
spec 25100 13808 25102
= 193 25101
spec 24929 25101 24930
= 1 219
= 219 1
= 219 193
refl 25101
law 25109
subst 25108 55 1 6620 25110
subst 25107 193 10260 10277 25111
subst 25107 10260 304 10262 25112
subst 25106 25101 304 25113 25110
subst 10259 304 25101 25114 10278
mp 25104 25105 25115
mp 25090 25103 25116
= 1813 355
imp 25118 89
all 25119
imp 25120 89
= 25082 148
imp 25122 89
all 25123
imp 25124 89
= 5030 146
imp 25126 89
all 25127
imp 25128 89
imp 13165 25098
imp 25129 25130
+ 4939 1
= 25132 17
imp 25133 89
all 25134
imp 25135 89
= 25132 5
imp 25137 89
all 25138
imp 25139 89
imp 108 25140
imp 25136 25141
all 25142
spec 125 25101 2738
spec 25143 70 25144
spec 25131 13808 25145
= 5030 1439
imp 25147 89
all 25148
imp 25149 89
imp 108 25150
imp 387 25151
imp 495 25152
= 5030 9565
imp 25154 89
all 25155
imp 25156 89
imp 108 25157
imp 387 25158
imp 1660 25159
all 25160
spec 5047 17 5048
spec 25161 1 25162
spec 25153 1 25163
mp 383 25164 2738
mp 308 25165 25078
mp 92 25166 22146
mp 25125 25146 25167
spec 16022 13808 16023
mp 22584 25169 22616
mp 25121 25168 25170
mp 25086 25117 25171
mp 24979 25081 25172
intro 25173
intro 25174
gen 25175
gen 25176
gen 25177
mp 881 24975 25178
intro 25179
+ 23159 1
= 25181 148
imp 25182 89
all 25183
imp 25184 89
= 842 23159
imp 25186 89
all 25187
imp 25188 89
= 1565 19033
imp 25190 89
all 25191
imp 25192 89
+ 19033 1
= 25194 5
imp 25195 89
all 25196
imp 25197 89
= 1565 5
imp 25199 89
all 25200
imp 25201 89
imp 25198 25202
imp 25193 25203
= 15210 17
imp 25205 89
all 25206
imp 25207 89
= 15210 5
imp 25209 89
all 25210
imp 25211 89
imp 108 25212
imp 25208 25213
all 25214
spec 125 22491 2738
spec 25215 12777 25216
spec 25204 70 25217
+ 146 51
+ 25219 1
= 25220 23159
imp 25221 89
all 25222
imp 25223 89
= 842 25219
imp 25225 89
all 25226
imp 25227 89
+ 1563 51
= 1565 25229
imp 25230 89
all 25231
imp 25232 89
+ 25229 1
= 25234 5
imp 25235 89
all 25236
imp 25237 89
imp 25238 25202
imp 25233 25239
+ 148 51
spec 25215 25241 25216
spec 25240 12777 25242
= 22491 25241
= 841 1
imp 25245 25202
spec 110 22491 2738
spec 25246 25241 25247
= 1 25219
= 25219 1
spec 23348 51 23349
= 25219 10260
refl 25241
law 25253
subst 25252 148 355 21943 25254
subst 25250 22711 22511 25251 25255
subst 25249 25241 22511 25256 25254
s 355
+ 10390 51
= 1 25259
= 25259 1
+ 10390 0
s 25262
= 25263 193
add0 355
law 25265
refl 22717
law 25267
subst 25264 22716 355 25266 25268
addS 355 0
law 25270
subst 25261 22717 25258 25269 25271
refl 22711
law 25273
subst 25260 22711 25258 25272 25274
= 841 193
refl 22491
law 25277
subst 25276 148 355 21943 25278
subst 25245 25258 22711 25275 25279
subst 25245 22711 22511 25251 25280
subst 25245 22511 25241 25257 25281
mp 25244 25248 25282
mp 25228 25243 25283
+ 146 17
+ 25285 1
= 25286 23159
imp 25287 89
all 25288
imp 25289 89
= 25220 25285
imp 25291 89
all 25292
imp 25293 89
+ 1563 112
= 25234 25295
imp 25296 89
all 25297
imp 25298 89
+ 25295 1
= 25300 5
imp 25301 89
all 25302
imp 25303 89
imp 25304 25238
imp 25299 25305
+ 9578 51
+ 25307 1
= 25308 17
imp 25309 89
all 25310
imp 25311 89
= 25308 5
imp 25313 89
all 25314
imp 25315 89
imp 108 25316
imp 25312 25317
all 25318
+ 148 5
spec 125 25241 2738
spec 25319 25320 25321
spec 25306 12777 25322
= 147 146
imp 25324 89
all 25325
imp 25326 89
= 11301 1563
imp 25328 89
all 25329
imp 25330 89
= 25234 10347
imp 25332 89
all 25333
imp 25334 89
imp 308 25335
imp 25331 25336
+ 9578 1
= 25338 9578
imp 25339 89
all 25340
imp 25341 89
+ 9578 17
+ 25343 1
+ 9578 5
= 25344 25345
imp 25346 89
all 25347
imp 25348 89
imp 108 25349
imp 25342 25350
all 25351
= 2077 112
imp 25353 89
all 25354
imp 25355 89
+ 2076 17
+ 25357 1
= 25358 135
imp 25359 89
all 25360
imp 25361 89
imp 108 25362
imp 25356 25363
all 25364
all 25365
spec 144 148 2738
spec 25366 148 25367
spec 25352 51 25368
spec 25337 5 25369
spec 92 148 2738
mp 25327 25370 25371
mp 387 25372 2738
mp 25294 25323 25373
= 25320 12777
= 25285 1
imp 25376 25304
spec 110 25320 2738
spec 25377 12777 25378
= 1 23159
subst 25380 12777 23480 23629 23627
+ 355 5
spec 23348 5 23349
= 25285 42
refl 25320
law 25385
subst 25384 148 355 21943 25386
subst 25376 25382 23480 25383 25387
subst 25376 23480 12777 25381 25388
mp 25375 25379 25389
mp 25290 25374 25390
mp 25224 25284 25391
mp 25189 25218 25392
= 25194 1439
imp 25394 89
all 25395
imp 25396 89
imp 121 25397
imp 13617 25398
* 748 17
+ 25400 1
= 25401 9565
imp 25402 89
all 25403
imp 25404 89
imp 108 25405
imp 13627 25406
all 25407
* 4369 17
+ 25409 1
= 25410 148
imp 25411 89
all 25412
imp 25413 89
imp 108 25414
imp 13640 25415
all 25416
all 25417
spec 157 329 2738
spec 25418 17 25419
spec 25408 5 25420
spec 25399 1 25421
mp 840 25422 2738
mp 108 25423 2738
mp 25185 25393 25424
intro 25425
intro 25426
intro 25427
gen 25428
gen 25429
gen 25430
gen 25431
mp 853 25180 25432
intro 25433
imp 783 308
all 25435
imp 833 25436
all 25437
imp 720 308
all 25439
ind 833
imp 354 721
spec 723 5 2738
spec 25442 1 25443
mp 720 25444 2738
subst 1950 1 51 25445 6463
subst 308 51 1 25446 16151
intro 25447
gen 25448
mp 25440 25441 25449
= 5 15297
imp 25451 89
imp 15734 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
imp 15675 25457
imp 15129 89
imp 14940 25459
all 25460
spec 808 17 2738
spec 25461 5 25462
spec 25458 1 25463
mp 783 25464 2738
mp 799 2738 2738
intro 25466
intro 25467
mp 801 2738 25468
intro 25469
dne 25470
subst 1406 5 798 25471 5924
spec 815 112 24691
imp 15734 308
spec 25474 1 2738
mp 797 2738 2738
intro 25476
intro 25477
mp 801 2738 25478
intro 25479
dne 25480
mp 797 25475 25481
mp 308 25473 25482
mp 945 25483 2738
subst 308 798 5 25472 25484
mp 387 2738 25485
intro 25486
gen 25487
mp 804 25465 25488
intro 25489
dne 25490
intro 25491
gen 25492
intro 25493
gen 25494
mp 25438 25450 25495
intro 25496
gen 25497
mp 836 25434 25498
intro 25499
+ 22664 1
= 25501 69
imp 25502 89
all 25503
imp 25504 89
= 304 22664
imp 25506 89
all 25507
imp 25508 89
= 25501 5
imp 25510 89
all 25511
imp 25512 89
imp 25513 308
imp 25509 25514
spec 13083 22664 13084
spec 25515 59 25516
= 51 22664
= 51 1
imp 25519 308
spec 110 51 2738
spec 25520 22664 25521
= 1 22664
refl 22664
law 25524
subst 25523 22664 51 22679 25525
mp 25518 25522 25526
mp 25509 25517 25527
= 25501 148
imp 25529 89
all 25530
imp 25531 89
imp 308 25532
imp 499 25533
= 5648 1439
imp 25535 89
all 25536
imp 25537 89
imp 108 25538
imp 945 25539
all 25540
spec 20230 5 20231
spec 25541 51 25542
spec 25534 1 25543
mp 387 25544 2738
mp 308 25545 2738
mp 25505 25528 25546
intro 25547
intro 25548
gen 25549
gen 25550
mp 817 25500 25551
intro 25552
imp 15740 89
= 112 9999
imp 25555 89
imp 15778 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
s 23688
= 7 25562
imp 25563 89
all 25564
imp 25565 89
* 1 25562
+ 25567 5
= 112 25568
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
imp 25566 25573
imp 25574 89
imp 25575 89
all 25576
imp 17941 89
all 25578
imp 25579 89
all 25580
spec 746 5 2738
spec 25581 1 25582
spec 744 112 25583
= 127 10053
imp 25585 89
imp 15878 25586
imp 25587 89
imp 25588 89
all 25589
imp 25590 89
spec 25589 1 2738
= 127 225
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
imp 223 25597
imp 25598 89
= 395 244
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 242 25604
imp 25605 89
= 395 519
imp 25607 89
all 25608
imp 25609 89
imp 25610 89
imp 518 25611
imp 25612 89
imp 25606 25613
imp 1605 25614
all 25615
all 25616
= 169 1610
imp 25618 89
all 25619
imp 25620 89
+ 1615 17
= 127 25622
imp 25623 89
all 25624
imp 25625 89
imp 25626 89
imp 25621 25627
imp 25628 89
imp 25629 89
imp 25617 25630
imp 25631 89
imp 25632 89
imp 25599 25633
imp 25634 89
imp 25635 89
all 25636
imp 25637 89
spec 15776 17 2738
= 217 5029
imp 25640 89
all 25641
imp 25642 89
+ 18009 51
= 112 25644
imp 25645 89
all 25646
imp 25647 89
imp 25648 89
imp 25643 25649
imp 25650 89
* 256 127
s 25652
= 403 25653
imp 25654 89
all 25655
imp 25656 89
* 1 25653
+ 25658 401
= 252 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 25657 25664
imp 25665 89
imp 1208 25666
imp 510 25667
all 25668
all 25669
imp 25670 25576
imp 25671 89
imp 25672 89
imp 25651 25673
imp 25674 89
spec 25636 5 2738
mp 25651 2738 2738
= 330 2277
imp 25678 89
all 25679
imp 25680 89
* 1264 252
s 25682
= 514 25683
imp 25684 89
all 25685
imp 25686 89
* 1 25683
+ 25688 512
= 395 25689
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
imp 25687 25694
imp 25695 89
imp 18737 25696
imp 25681 25697
* 256 395
s 25699
= 1672 25700
imp 25701 89
all 25702
imp 25703 89
* 1 25700
+ 25705 1670
= 309 25706
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
imp 25704 25711
imp 25712 89
imp 1084 25713
imp 11937 25714
all 25715
spec 25716 5 2738
spec 25698 1 25717
= 10297 4369
imp 25719 89
all 25720
imp 25721 89
imp 18965 4633
imp 11333 25723
spec 19420 395 19421
spec 25724 748 25725
mp 510 25726 2738
spec 102 395 2738
mp 25722 25727 25728
mp 15133 25718 25729
mp 1208 25730 2738
intro 25731
intro 25732
gen 25733
gen 25734
mp 25670 2738 25735
mp 25575 25736 2738
intro 25737
mp 25672 25677 25738
intro 25739
mp 25675 25676 25740
intro 25741
mp 25638 25639 25742
intro 25743
mp 15778 2738 25744
* 15137 17
s 25746
= 693 25747
imp 25748 89
all 25749
imp 25750 89
* 1 25747
+ 25752 691
= 112 25753
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 25751 25758
imp 25759 89
= 563 25747
imp 25761 89
all 25762
imp 25763 89
+ 25752 127
= 112 25765
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
imp 25764 25770
imp 25771 89
* 11860 112
s 25773
= 1717 25774
imp 25775 89
all 25776
imp 25777 89
* 1 25774
+ 25779 252
= 127 25780
imp 25781 89
all 25782
imp 25783 89
imp 25784 89
imp 25778 25785
imp 25786 89
= 7 25774
imp 25788 89
all 25789
imp 25790 89
+ 25779 5
= 127 25792
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
imp 25791 25797
imp 25798 89
imp 25799 4870
imp 25787 25800
* 11941 127
s 25802
= 169 25803
imp 25804 89
all 25805
imp 25806 89
* 1 25803
+ 25808 17
= 252 25809
imp 25810 89
all 25811
imp 25812 89
imp 25813 89
imp 25807 25814
imp 25815 89
= 7 25803
imp 25817 89
all 25818
imp 25819 89
+ 25808 5
= 252 25821
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
imp 25820 25826
imp 25827 89
imp 25828 104
imp 25816 25829
all 25830
imp 18737 104
imp 18725 25832
all 25833
all 25834
= 309 664
imp 25836 89
all 25837
imp 25838 89
imp 25839 89
imp 662 25840
imp 25841 89
= 309 676
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
imp 675 25847
imp 25848 89
imp 25849 104
imp 25842 25850
all 25851
all 25852
all 25853
spec 689 17 2738
spec 25854 5 25855
spec 25835 420 25856
spec 25831 112 25857
spec 25801 9999 25858
mp 25772 25859 2738
= 2332 748
imp 25861 89
all 25862
imp 25863 89
* 748 112
s 25865
= 7 25866
imp 25867 89
all 25868
imp 25869 89
* 1 25866
+ 25871 5
= 127 25872
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
imp 25870 25877
imp 25878 89
= 312 25774
imp 25880 89
all 25881
imp 25882 89
+ 25779 310
= 127 25884
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
imp 25883 25889
imp 25890 89
imp 25879 25891
imp 25864 25892
imp 15133 25667
all 25894
spec 25895 127 2738
spec 25893 1 25896
spec 92 420 2738
mp 11933 25897 25898
mp 25575 25899 2738
mp 25760 25860 25900
mp 25555 25745 25901
intro 25902
mp 25558 25592 25903
intro 25904
mp 25591 2738 25905
intro 25906
gen 25907
mp 25577 25584 25908
intro 25909
dne 25910
intro 25911
mp 771 2738 2738
intro 25913
intro 25914
mp 773 2738 25915
intro 25916
dne 25917
mp 771 25912 25918
intro 25919
mp 755 2738 2738
intro 25921
intro 25922
mp 773 2738 25923
intro 25924
dne 25925
mp 755 25920 25926
intro 25927
mp 774 2738 2738
intro 25929
intro 25930
mp 776 2738 25931
intro 25932
dne 25933
mp 774 25928 25934
intro 25935
mp 776 2738 18627
intro 25937
dne 25938
mp 232 25936 25939
intro 25940
mp 777 25941 2738
mp 25561 2738 25942
intro 25943
gen 25944
mp 779 2738 25945
intro 25946
dne 25947
mp 25554 2738 25948
intro 25949
gen 25950
mp 782 2738 25951
intro 25952
dne 25953
intro 25954
gen 25955
gen 25956
gen 25957
mp 809 25553 25958
intro 25959
imp 651 89
all 25961
+ 1032 5
= 25963 17
imp 25964 89
all 25965
imp 25966 89
imp 25967 89
imp 675 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
* 193 5
spec 735 25974 2738
spec 25973 17 25975
imp 683 89
all 25977
imp 25978 89
spec 25977 1 2738
= 25963 252
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
imp 675 25985
imp 25986 89
imp 25987 683
* 958 1
+ 25989 5
= 25990 395
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
imp 17810 25995
imp 25996 89
imp 25997 17819
all 25998
= 644 309
imp 26000 89
all 26001
imp 26002 89
imp 26003 89
imp 242 26004
imp 26005 89
= 309 244
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
imp 242 26011
imp 26012 89
imp 26006 26013
all 26014
all 26015
spec 740 112 2738
spec 26016 17 26017
spec 25999 5 26018
spec 25988 1 26019
mp 651 26020 2738
mp 251 25980 26021
intro 26022
mp 25979 2738 26023
intro 26024
gen 26025
mp 25962 25976 26026
intro 26027
dne 26028
gen 26029
gen 26030
gen 26031
mp 747 25960 26032
intro 26033
mp 242 2738 2738
intro 26035
intro 26036
mp 650 2738 26037
intro 26038
dne 26039
mp 242 2738 26040
mp 648 2738 2738
intro 26042
intro 26043
mp 650 2738 26044
intro 26045
dne 26046
spec 666 1 2738
+ 20108 17
= 26049 42
= 1032 663
spec 66 238 2738
spec 26051 1 26052
refl 644
law 26054
subst 26050 643 243 26053 26055
= 1 26049
subst 26057 644 127 2738 26055
subst 4443 644 244 26056 26058
mp 245 26048 26059
intro 26060
mp 668 2738 26061
intro 26062
gen 26063
mp 647 26047 26064
intro 26065
dne 26066
mp 248 26041 26067
intro 26068
intro 26069
gen 26070
gen 26071
gen 26072
gen 26073
mp 741 26034 26074
intro 26075
= 629 168
imp 26077 89
all 26078
imp 26079 89
imp 26080 89
imp 628 26081
imp 26082 89
imp 26083 89
all 26084
imp 26085 89
imp 734 26086
all 26087
= 16760 0
imp 26089 89
all 26090
imp 26091 89
imp 26092 89
imp 4609 26093
imp 26094 89
imp 26095 89
all 26096
imp 26097 89
ind 734
+ 58 0
= 26100 0
imp 26101 89
all 26102
imp 26103 89
imp 26104 89
imp 483 26105
imp 26106 89
spec 26096 0 2738
* 193 0
+ 26109 0
= 26110 0
spec 26102 0 2738
* 6 0
+ 26113 0
= 26114 1
mul0 193
law 26116
add0 26109
law 26118
subst 26115 26109 0 26117 26119
mp 26111 26112 26120
intro 26121
mp 26104 24638 26122
intro 26123
mp 26107 26108 26124
intro 26125
mp 26098 26099 26126
+ 600 5
= 26128 329
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
imp 16775 26133
imp 26134 89
imp 26135 89
all 26136
imp 26137 89
mp 728 2738 2738
intro 26139
intro 26140
mp 730 2738 26141
intro 26142
dne 26143
+ 23232 5
= 26145 420
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
imp 16790 26150
imp 26151 89
imp 26152 89
all 26153
imp 26154 89
= 6 329
imp 26156 89
= 18042 420
imp 26158 89
all 26159
imp 26160 89
+ 600 168
= 26162 329
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 26161 26167
imp 26168 89
spec 26153 6 2738
imp 10022 89
= 1265 5
imp 26172 89
all 26173
imp 26174 89
imp 26171 26175
imp 4633 26176
spec 210 6 2738
spec 26177 329 26178
mp 19369 26179 2738
mp 26157 26180 2738
mp 26161 2738 26181
+ 616 6
= 26183 168
spec 26164 1 2738
+ 421 168
= 26186 1
s 629
+ 421 17
s 26189
= 26190 193
refl 26188
law 26192
subst 26191 629 17 2738 26193
addS 616 5
law 26195
subst 26187 26188 168 26194 26196
mp 26184 26185 26197
intro 26198
mp 26166 26182 26199
intro 26200
mp 26169 26170 26201
intro 26202
mp 26155 2738 26203
intro 26204
+ 600 0
= 26206 329
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
imp 16330 26211
imp 26212 89
spec 26153 0 2738
spec 483 112 2738
mp 16330 2738 26215
* 329 193
+ 26217 0
= 26218 168
spec 26208 193 2738
* 420 6
+ 26221 0
= 26222 1
+ 616 329
+ 421 420
= 26225 1
+ 64 1
+ 64 168
= 26227 26228
= 1 420
subst 24696 6 329 2738 24914
subst 26230 329 6 26231 13405
+ 58 6
refl 26233
law 26234
subst 26229 6 329 26232 26235
subst 26226 26183 168 26197 26236
mulS 329 1
law 26238
add0 26217
law 26240
subst 26223 26217 26224 26239 26241
subst 26223 26224 168 26237 26242
mp 26219 26220 26243
intro 26244
mp 26210 26216 26245
intro 26246
mp 26213 26214 26247
intro 26248
mp 26155 2738 26249
intro 26250
mp 26157 26205 26251
intro 26252
dne 26253
mp 26155 2738 26254
intro 26255
gen 26256
mp 727 26144 26257
intro 26258
dne 26259
intro 26260
mp 628 2738 2738
intro 26262
intro 26263
mp 730 2738 26264
intro 26265
dne 26266
mp 628 26261 26267
mp 26138 2738 26268
intro 26269
gen 26270
mp 733 2738 26271
intro 26272
dne 26273
intro 26274
gen 26275
mp 26088 26127 26276
gen 26277
mp 736 26076 26278
intro 26279
= 563 5029
imp 26281 89
all 26282
imp 26283 89
+ 18009 127
= 112 26285
imp 26286 89
all 26287
imp 26288 89
imp 26289 89
imp 26284 26290
imp 26291 89
imp 18017 2559
imp 26292 26293
= 169 4939
imp 26295 89
all 26296
imp 26297 89
+ 17975 17
= 127 26299
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
imp 26298 26304
imp 26305 89
= 7 4939
imp 26307 89
all 26308
imp 26309 89
+ 17975 5
= 127 26311
imp 26312 89
all 26313
imp 26314 89
imp 26315 89
imp 26310 26316
imp 26317 89
imp 26318 104
imp 26306 26319
all 26320
= 395 664
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 662 26326
imp 26327 89
= 395 676
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
imp 675 26333
imp 26334 89
imp 26335 104
imp 26328 26336
all 26337
all 26338
all 26339
spec 689 5 2738
spec 26340 1 26341
spec 687 0 26342
spec 26321 17 26343
spec 26294 51 26344
mp 342 26345 2738
mp 232 26346 2738
intro 26347
mp 342 2738 2738
intro 26349
intro 26350
mp 710 2738 26351
intro 26352
dne 26353
mp 342 26348 26354
intro 26355
mp 709 2738 2738
intro 26357
intro 26358
mp 710 2738 26359
intro 26360
dne 26361
mp 709 26356 26362
intro 26363
mp 711 2738 2738
intro 26365
intro 26366
mp 713 2738 26367
intro 26368
dne 26369
mp 711 26364 26370
intro 26371
mp 713 2738 18627
intro 26373
dne 26374
mp 232 26372 26375
intro 26376
mp 714 26377 2738
mp 2172 2738 26378
intro 26379
gen 26380
mp 716 2738 26381
intro 26382
dne 26383
mp 2166 2738 26384
intro 26385
gen 26386
mp 719 2738 26387
intro 26388
dne 26389
intro 26390
gen 26391
gen 26392
mp 724 26280 26393
intro 26394
+ 1032 17
= 26396 252
imp 26397 89
all 26398
imp 26399 89
imp 26400 89
imp 662 26401
imp 26402 89
+ 20256 112
= 26404 395
imp 26405 89
all 26406
imp 26407 89
imp 26408 89
imp 20089 26409
imp 26410 89
= 7 19477
imp 26412 89
all 26413
imp 26414 89
+ 20256 5
= 26416 395
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
imp 26415 26421
imp 26422 89
imp 26423 1446
imp 26411 26424
+ 20268 17
= 26426 309
imp 26427 89
all 26428
imp 26429 89
imp 26430 89
imp 19512 26431
imp 26432 89
= 7 19508
imp 26434 89
all 26435
imp 26436 89
+ 20268 5
= 26438 309
imp 26439 89
all 26440
imp 26441 89
imp 26442 89
imp 26437 26443
imp 26444 89
imp 26445 104
imp 26433 26446
all 26447
= 617 400
imp 26449 89
all 26450
imp 26451 89
imp 26452 89
imp 615 26453
imp 26454 89
= 629 400
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
imp 628 26460
imp 26461 89
imp 26462 104
imp 26455 26463
all 26464
all 26465
spec 641 127 2738
spec 26466 237 26467
spec 26448 5 26468
spec 26425 1 26469
+ 19482 5
= 395 26471
imp 26472 89
all 26473
imp 26474 89
imp 26475 89
imp 26415 26476
imp 26477 89
imp 26478 26423
+ 20290 5
= 26480 309
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
imp 1075 26485
imp 26486 89
imp 1084 26487
all 26488
= 400 244
imp 26490 89
all 26491
imp 26492 89
imp 26493 89
imp 242 26494
imp 26495 89
= 644 400
imp 26497 89
all 26498
imp 26499 89
imp 26500 89
imp 242 26501
imp 26502 89
imp 26496 26503
all 26504
all 26505
spec 655 127 2738
spec 26506 112 26507
spec 26489 17 26508
spec 26479 5 26509
mp 671 26510 2738
mp 26403 26470 26511
spec 26479 1 26509
mp 683 26513 2738
mp 25987 26512 26514
intro 26515
intro 26516
gen 26517
gen 26518
gen 26519
gen 26520
gen 26521
mp 690 26395 26522
intro 26523
mp 250 2738 26037
intro 26525
dne 26526
mp 242 2738 26527
spec 26398 1 2738
= 26049 1
subst 26530 244 127 20033 26056
mp 645 26529 26531
intro 26532
mp 26400 2738 26533
intro 26534
gen 26535
mp 247 20026 26536
intro 26537
dne 26538
mp 648 26528 26539
intro 26540
intro 26541
gen 26542
gen 26543
gen 26544
gen 26545
mp 656 26524 26546
intro 26547
imp 602 89
all 26549
= 598 26189
= 4951 13491
imp 26552 4714
spec 16489 17 16490
spec 26553 421 26554
+ 23688 127
= 26556 1
+ 23232 112
+ 23688 112
= 26558 26559
spec 11703 1 11704
= 330 531
imp 26562 89
all 26563
imp 26564 89
= 563 748
imp 26566 89
all 26567
imp 26568 89
+ 532 112
= 26570 395
+ 23232 127
= 26572 395
imp 26573 204
imp 26571 26574
imp 26569 26575
= 1717 4369
imp 26577 89
all 26578
imp 26579 89
+ 1609 127
= 26581 309
* 748 1
+ 26583 252
= 26584 309
imp 26585 204
imp 26582 26586
imp 26580 26587
all 26588
= 2332 2277
imp 26590 89
all 26591
imp 26592 89
+ 6037 252
= 26594 400
* 4369 1
+ 26596 17
= 26597 400
imp 26598 204
imp 26595 26599
imp 26593 26600
all 26601
all 26602
= 563 2020
imp 26604 89
all 26605
imp 26606 89
+ 11533 112
= 26608 511
* 2277 1
+ 26610 17
= 26611 511
imp 26612 204
imp 26609 26613
imp 26607 26614
all 26615
all 26616
all 26617
all 16420
spec 610 252 2738
spec 26619 127 26620
spec 26618 17 26621
spec 26603 112 26622
spec 26589 1 26623
spec 26576 5 26624
mp 26565 26625 2738
mp 602 26626 2738
mp 599 26627 2738
mp 108 26561 26628
= 1717 748
imp 26630 89
all 26631
imp 26632 89
= 26556 395
= 26558 395
imp 26635 451
imp 26634 26636
imp 26633 26637
= 2332 4369
imp 26639 89
all 26640
imp 26641 89
+ 1609 252
= 26643 309
+ 26583 127
= 26645 309
imp 26646 204
imp 26644 26647
imp 26642 26648
all 26649
= 4370 2277
imp 26651 89
all 26652
imp 26653 89
+ 6037 395
= 26655 400
imp 26656 26599
imp 26654 26657
all 26658
all 26659
spec 26618 112 26621
spec 26660 17 26661
spec 26650 5 26662
spec 26638 1 26663
mp 597 26664 2738
mp 599 26665 2738
mp 602 26666 2738
mp 204 26629 26667
subst 1406 5 1 26668 5924
subst 1950 1 5 26669 6463
refl 26189
law 26671
subst 26560 5 1 26670 26672
= 1 26570
refl 601
law 26675
subst 26674 601 252 2738 26676
subst 3106 601 26189 26673 26677
subst 26557 252 26189 26678 2738
mp 26551 26555 26679
mp 4680 2738 26680
intro 26681
gen 26682
mp 26550 2738 26683
intro 26684
dne 26685
mp 37 2738 26686
intro 26687
gen 26688
mp 620 2738 26689
intro 26690
dne 26691
intro 26692
mp 633 2738 2738
intro 26694
intro 26695
mp 635 2738 26696
intro 26697
dne 26698
mp 633 26693 26699
intro 26700
mp 635 2738 26264
intro 26702
dne 26703
mp 628 26701 26704
intro 26705
mp 636 26706 2738
intro 26707
mp 621 2738 2738
intro 26709
intro 26710
mp 623 2738 26711
intro 26712
dne 26713
mp 621 26708 26714
intro 26715
intro 16806
intro 26717
mp 623 2738 26718
intro 26719
dne 26720
mp 615 26716 26721
intro 26722
mp 624 26723 2738
intro 26724
intro 26725
gen 26726
gen 26727
gen 26728
gen 26729
mp 642 26548 26730
intro 26731
s 26556
+ 26733 1
= 26734 26556
imp 26735 89
all 26736
imp 26737 89
spec 181 598 2738
+ 26570 1
= 26740 26556
imp 26741 89
all 26742
imp 26743 89
= 26734 26570
imp 26745 89
all 26746
imp 26747 89
+ 25865 252
s 26749
+ 26750 1
+ 25400 127
= 26751 26752
imp 26753 89
all 26754
imp 26755 89
+ 26752 1
= 26757 5
imp 26758 89
all 26759
imp 26760 89
= 26751 5
imp 26762 89
all 26763
imp 26764 89
imp 26761 26765
imp 26756 26766
* 4369 127
+ 26768 395
s 26769
+ 26770 1
= 26771 17
imp 26772 89
all 26773
imp 26774 89
= 26771 5
imp 26776 89
all 26777
imp 26778 89
imp 108 26779
imp 26775 26780
all 26781
s 598
spec 125 26783 2738
spec 26782 601 26784
spec 26767 598 26785
+ 23688 531
+ 26787 1
= 26788 26570
imp 26789 89
all 26790
imp 26791 89
= 26734 26787
imp 26793 89
all 26794
imp 26795 89
+ 25865 748
= 26751 26797
imp 26798 89
all 26799
imp 26800 89
+ 26797 1
= 26802 5
imp 26803 89
all 26804
imp 26805 89
imp 26806 26765
imp 26801 26807
spec 26782 26225 26784
spec 26808 601 26809
+ 23688 420
+ 26811 1
= 26812 26787
imp 26813 89
all 26814
imp 26815 89
= 26734 26811
imp 26817 89
all 26818
imp 26819 89
+ 25865 531
= 26751 26821
imp 26822 89
all 26823
imp 26824 89
+ 26821 1
= 26826 5
imp 26827 89
all 26828
imp 26829 89
imp 26830 26765
imp 26825 26831
+ 421 329
spec 26782 26833 26784
spec 26832 26225 26834
= 26783 26833
= 26733 1
imp 26837 26765
spec 110 26783 2738
spec 26838 26833 26839
= 1 26811
addS 421 112
law 26842
refl 26833
law 26844
subst 26841 26833 26783 26843 26845
mp 26836 26840 26846
mp 26820 26835 26847
+ 23688 1
= 26849 23688
imp 26850 89
all 26851
imp 26852 89
+ 25865 1
= 26854 25865
imp 26855 89
all 26856
imp 26857 89
+ 25865 5
= 26826 26859
imp 26860 89
all 26861
imp 26862 89
imp 4897 26863
imp 26858 26864
+ 26768 1
= 26866 26768
imp 26867 89
all 26868
imp 26869 89
+ 26768 17
+ 26871 1
+ 26768 5
= 26872 26873
imp 26874 89
all 26875
imp 26876 89
imp 108 26877
imp 26870 26878
all 26879
+ 18489 1
= 26881 112
imp 26882 89
all 26883
imp 26884 89
+ 18489 17
+ 26886 1
= 26887 135
imp 26888 89
all 26889
imp 26890 89
imp 108 26891
imp 26885 26892
all 26893
all 26894
spec 144 421 2738
spec 26895 421 26896
spec 26880 329 26897
spec 26865 420 26898
spec 92 421 2738
mp 26853 26899 26900
mp 597 26901 2738
mp 26816 26848 26902
mp 26796 26810 26903
+ 532 1
= 26905 26570
imp 26906 89
all 26907
imp 26908 89
= 26788 532
imp 26910 89
all 26911
imp 26912 89
= 26802 25400
imp 26914 89
all 26915
imp 26916 89
= 25401 5
imp 26918 89
all 26919
imp 26920 89
imp 26921 26806
imp 26917 26922
+ 26768 4369
+ 26924 1
= 26925 17
imp 26926 89
all 26927
imp 26928 89
= 26925 5
imp 26930 89
all 26931
imp 26932 89
imp 108 26933
imp 26929 26934
all 26935
spec 125 26225 2738
spec 26936 600 26937
spec 26923 601 26938
* 531 168
+ 26940 1
= 26941 532
imp 26942 89
all 26943
imp 26944 89
= 26788 26940
imp 26946 89
all 26947
imp 26948 89
* 748 329
= 26802 26950
imp 26951 89
all 26952
imp 26953 89
+ 26950 1
= 26955 5
imp 26956 89
all 26957
imp 26958 89
imp 26959 26806
imp 26954 26960
spec 26936 26221 26937
spec 26961 600 26962
= 26225 26221
= 26787 1
imp 26965 26806
spec 110 26225 2738
spec 26966 26221 26967
= 1 26940
mulS 420 5
law 26970
refl 26221
law 26972
subst 26969 26221 26225 26971 26973
mp 26964 26968 26974
mp 26949 26963 26975
= 26955 1609
imp 26977 89
all 26978
imp 26979 89
imp 4633 26980
imp 25864 26981
= 4370 4369
imp 26983 89
all 26984
imp 26985 89
= 25410 6037
imp 26987 89
all 26988
imp 26989 89
imp 108 26990
imp 26986 26991
all 26992
= 2278 112
imp 26994 89
all 26995
imp 26996 89
* 2277 17
+ 26998 1
= 26999 148
imp 27000 89
all 27001
imp 27002 89
imp 108 27003
imp 26997 27004
all 27005
all 27006
spec 157 420 2738
spec 27007 420 27008
spec 26993 6 27009
spec 26982 1 27010
mp 11933 27011 25898
mp 186 27012 2738
mp 26945 26976 27013
mp 26913 26939 27014
= 601 601
spec 26907 17 2738
mp 27016 27017 26676
intro 27018
mp 26909 27015 27019
mp 26792 26904 27020
mp 26748 26786 27021
= 601 598
= 26570 1
imp 27024 26761
spec 110 601 2738
spec 27025 598 27026
= 1 26556
refl 598
law 27029
subst 27028 598 252 2738 27030
subst 27024 252 598 27031 2738
mp 27023 27027 27032
mp 26744 27022 27033
mp 26738 26739 27034
intro 27035
mp 186 27036 13322
intro 27037
dne 27038
intro 27039
intro 27040
intro 27041
gen 27042
gen 27043
gen 27044
gen 27045
gen 27046
gen 27047
mp 611 26732 27048
intro 27049
imp 5020 1253
imp 1660 27051
spec 17094 112 17095
spec 27052 51 27053
mp 495 27054 2738
mp 503 27055 2738
mp 1855 17089 27056
intro 27057
dne 27058
intro 27059
mp 504 2738 27060
= 113 0
imp 27062 89
all 27063
imp 27064 89
imp 1117 308
imp 945 27066
spec 13083 17 13084
spec 27067 0 27068
mp 499 27069 2738
imp 2559 1117
spec 110 17 2738
spec 27071 0 27072
mp 505 27073 2738
mp 27065 27070 27074
mp 1302 17116 27075
intro 27076
dne 27077
intro 27078
mp 506 2738 27079
spec 574 1 2738
mp 456 19438 2738
intro 27082
mp 459 17725 27083
intro 27084
mp 462 27081 27085
intro 27086
intro 27087
intro 27088
mp 578 27080 27089
intro 27090
mp 581 27061 27091
intro 27092
intro 27093
intro 27094
intro 27095
intro 27096
intro 27097
gen 27098
gen 27099
gen 27100
gen 27101
mp 593 27050 27102
intro 27103
mp 186 2738 13322
intro 27105
dne 27106
intro 27107
gen 27108
gen 27109
mp 491 27104 27110
intro 27111
imp 1950 89
spec 209 5 22377
imp 912 451
spec 206 5 2738
spec 27115 1 27116
mp 200 27117 2738
mp 204 27114 27118
spec 24825 1 24826
subst 1950 1 5 2738 6463
mp 104 27120 27121
mp 108 2738 27122
intro 27123
mp 27113 27119 27124
intro 27125
gen 27126
gen 27127
mp 487 27112 27128
intro 27129
gen 16650
mp 484 27130 27131
intro 27132
mp 470 2738 2738
intro 27134
intro 27135
mp 472 2738 27136
intro 27137
dne 27138
mp 467 2738 2738
intro 27140
intro 27141
mp 469 27139 27142
intro 27143
dne 27144
mp 383 27145 2738
mp 387 27146 2738
intro 27147
intro 27148
intro 27149
gen 27150
gen 27151
gen 27152
mp 479 27133 27153
intro 27154
imp 709 276
imp 27156 89
imp 27157 89
imp 232 27158
imp 27159 89
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
all 27164
imp 27165 89
= 7 5028
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
imp 308 27171
imp 27172 89
imp 27173 89
imp 27166 27174
imp 27175 89
spec 366 51 2738
spec 287 5 2738
mp 27166 2738 27178
= 1 5028
refl 218
law 27181
subst 27180 218 5 22002 27182
subst 186 5 218 27183 2738
mp 27170 19328 27184
intro 27185
mp 27173 27179 27186
intro 27187
mp 27176 27177 27188
intro 27189
intro 27190
intro 27191
mp 370 16723 27192
intro 27193
mp 373 17088 27194
intro 27195
intro 27196
gen 27197
gen 27198
mp 379 27155 27199
intro 27200
= 51 225
imp 27202 89
all 27203
imp 27204 89
imp 27205 89
imp 223 27206
imp 27207 89
= 51 244
imp 27209 89
all 27210
imp 27211 89
imp 27212 89
imp 242 27213
imp 27214 89
s 452
+ 27216 1
= 27217 258
imp 27218 89
all 27219
imp 27220 89
+ 263 452
= 51 27222
imp 27223 89
all 27224
imp 27225 89
imp 27226 89
imp 27221 27227
imp 27228 89
imp 27215 27229
imp 236 27230
all 27231
all 27232
imp 27208 89
imp 27233 27234
imp 27235 89
imp 27236 89
imp 27208 27237
imp 27238 89
imp 27239 89
all 27240
imp 27241 89
spec 285 51 2738
s 22664
= 217 27244
imp 27245 89
all 27246
imp 27247 89
* 1 27244
+ 27249 51
= 51 27250
imp 27251 89
all 27252
imp 27253 89
imp 27254 89
imp 27248 27255
imp 27256 89
* 168 51
s 27258
= 7 27259
imp 27260 89
all 27261
imp 27262 89
* 1 27259
+ 27264 5
= 51 27265
imp 27266 89
all 27267
imp 27268 89
imp 27269 89
imp 27263 27270
imp 27271 89
+ 25258 1
* 256 51
s 27274
= 27273 27275
imp 27276 89
all 27277
imp 27278 89
* 1 27275
+ 27280 355
= 51 27281
imp 27282 89
all 27283
imp 27284 89
imp 27285 89
imp 27279 27286
imp 27287 89
imp 27272 27288
imp 236 27289
all 27290
all 27291
imp 27257 89
imp 27292 27293
imp 27294 89
imp 27295 89
imp 27257 27296
imp 27297 89
spec 27240 51 2738
+ 216 0
= 27300 27244
spec 27246 0 2738
= 27300 1
= 1 27244
= 27244 1
= 27244 193
refl 27244
law 27307
subst 27306 22664 51 22679 27308
subst 27305 216 11757 11806 27309
subst 27304 27244 11757 27310 27308
+ 11757 0
add0 11757
law 27313
= 27300 5874
refl 27300
law 27316
subst 27315 216 11757 11806 27317
subst 27303 27312 11757 27314 27318
subst 27303 11757 27244 27311 27319
mp 27301 27302 27320
intro 27321
mp 27248 2738 27322
* 0 27244
+ 27324 51
= 51 27325
spec 27252 0 2738
= 1 27325
= 27325 1
= 27325 10260
= 27324 1
* 0 11757
spec 49 11757 2738
= 27324 48
refl 27324
law 27335
subst 27334 27244 11757 27310 27336
subst 27331 27332 0 27333 27337
refl 27325
law 27339
subst 27330 27324 0 27338 27340
subst 27329 16155 51 16156 27341
subst 27328 27325 51 27342 27340
mp 27326 27327 27343
intro 27344
mp 27254 27323 27345
intro 27346
mp 27257 2738 27347
mp 27292 2738 19433
mp 27257 27349 27347
intro 27350
mp 27295 27348 27351
intro 27352
mp 27298 27299 27353
intro 27354
mp 27242 27243 27355
intro 27356
gen 27357
mp 288 27201 27358
intro 27359
spec 19420 1 19421
spec 4635 5 27361
spec 18319 1 18320
mp 108 27363 2738
mp 187 27364 2738
mp 186 27362 27365
mp 204 27366 2738
mp 19406 19407 27367
intro 27368
dne 27369
intro 27370
intro 27371
gen 27372
gen 27373
mp 215 27360 27374
intro 27375
spec 838 1 2738
+ 420 5
= 27378 1
= 1 133
refl 135
law 27381
subst 27380 135 17 2738 27382
subst 1387 17 135 27383 15897
= 27378 128
+ 51 13491
+ 112 193
+ 127 6
= 1 27388
= 27388 1
+ 127 10004
= 27391 1
+ 51 13453
= 27393 304
spec 4952 1 4953
refl 15408
law 27396
subst 27394 113 13491 27395 27397
+ 127 304
+ 51 128
= 27399 27400
spec 21054 51 21055
spec 27401 1 27402
subst 27392 15408 27386 27398 27403
= 27388 128
refl 27387
law 27406
subst 27405 193 304 10278 27407
subst 27390 15407 27386 27404 27408
subst 27389 27387 27386 27409 27407
+ 4947 1
+ 15405 5
= 27412 1
+ 15405 1
= 27414 27400
spec 22545 112 22546
spec 27415 1 27416
subst 27413 15408 27386 27398 27417
= 27378 13
refl 330
law 27420
subst 27419 329 4947 4982 27421
subst 27379 27411 27386 27418 27422
subst 27379 27386 27387 27410 27423
subst 27385 193 5 16759 27424
subst 27379 135 17 27384 27425
mp 1739 27377 27426
intro 27427
mp 840 2738 27428
intro 27429
gen 27430
mp 196 16948 27431
intro 27432
dne 27433
mp 1742 2738 27434
intro 27435
= 112 113
subst 27437 0 1 14496 15118
subst 2559 25 5 2738 27438
mp 37 2738 27439
intro 27440
dne 27441
mp 1742 2738 27442
intro 27443
mp 192 27436 27444
intro 27445
dne 27446
mp 1742 2738 27447
intro 27448
gen 27449
mp 107 2738 27450
intro 27451
dne 27452
intro 27453
intro 27454
gen 27455
gen 27456
mp 211 27376 27457
intro 27458
= 8 168
imp 27460 89
all 27461
imp 27462 89
imp 488 27463
all 27464
imp 206 27465
all 27466
imp 97 89
imp 27468 1306
all 27469
ind 206
mp 97 2738 4641
intro 27472
dne 27473
intro 27474
gen 27475
mp 27470 27471 27476
= 25 329
imp 27478 89
all 27479
imp 27480 89
spec 175 1 2738
spec 174 17 27482
imp 17031 562
spec 27484 1 2738
imp 1117 16354
spec 175 17 2738
spec 27486 1 27487
mp 121 27488 2738
subst 1746 193 5 16759 27489
mp 1742 2738 27490
intro 27491
mp 912 27485 27492
mp 451 27483 27493
subst 17276 193 5 16759 27494
mp 27481 2738 27495
intro 27496
gen 27497
mp 196 16948 27498
intro 27499
dne 27500
mp 27463 2738 27501
intro 27502
spec 97 6 2738
subst 1263 0 1 14496 27504
mp 27463 2738 27505
intro 27506
mp 192 27503 27507
intro 27508
dne 27509
intro 27510
gen 27511
intro 27512
gen 27513
mp 27467 27477 27514
mp 207 27459 27515
intro 27516
= 193 0
imp 27518 89
= 6 193
imp 27520 89
all 27521
imp 27522 89
imp 27519 27523
imp 198 27524
all 27525
imp 297 89
= 0 193
imp 27528 89
all 27529
imp 27530 89
imp 27527 27531
ind 198
mp 297 2738 5068
intro 27534
dne 27535
intro 27536
mp 27532 27533 27537
= 193 193
spec 27521 1 2738
refl 193
law 27541
mp 27539 27540 27542
intro 27543
intro 27544
intro 27545
gen 27546
mp 27526 27538 27547
mp 199 27517 27548
intro 27549
mp 186 27362 2738
spec 110 1 2738
spec 109 5 27552
subst 1406 5 1 2738 5924
mp 1950 27553 27554
mp 204 27551 27555
mp 19406 19407 27556
intro 27557
intro 27558
gen 27559
gen 27560
mp 190 27550 27561
intro 27562
nz 1
law 27564
+ 5 193
= 27566 10030
+ 1 6
= 27568 5874
imp 27569 1254
= 10050 13
= 168 5
imp 27571 27572
all 27573
spec 46 193 2738
spec 27574 0 27575
spec 27570 5 27576
+ 17 6
= 27578 1
= 1 10032
refl 10030
law 27581
subst 27580 10030 5 10036 27582
subst 23081 5 10030 27583 2738
+ 17 10004
= 27585 1
+ 17 304
= 27587 23090
spec 20898 51 20899
spec 27588 1 27589
subst 27586 22044 23078 23088 27590
= 27578 25
refl 27566
law 27593
subst 27592 193 304 10278 27594
subst 27579 22043 23078 27591 27595
subst 27579 23078 7 23100 27596
subst 27579 7 10030 27584 27597
mp 27567 27577 27598
mp 27518 27565 27599
mp 89 2738 27600
intro 27601
gen 27602
mp 179 2738 27603
intro 27604
dne 27605
intro 27606
gen 27607
mp 182 27563 27608
intro 27609
spec 16376 1 2738
= 13594 193
= 1 135
refl 25
law 27614
subst 27613 25 5 2738 27615
subst 1406 5 25 27616 5924
= 13594 1
+ 51 42
s 25
= 1 13595
= 13595 1
+ 42 51
+ 5 112
+ 27624 51
= 27625 1
+ 1 13487
spec 22045 17 22047
+ 1 10027
+ 5 4950
= 27630 8
refl 27629
law 27632
subst 27631 10027 13487 15382 27633
+ 27624 1
= 27635 20896
spec 22 17 20616
spec 27636 51 27637
subst 27626 27629 27627 27634 27638
subst 27626 27627 27619 27628 27639
s 42
= 1 27625
+ 42 0
s 27643
+ 27624 0
s 27645
= 27646 193
add0 42
law 27648
refl 27644
law 27650
subst 27647 27643 42 27649 27651
addS 42 0
law 27653
subst 27626 27644 27641 27652 27654
refl 27623
law 27656
subst 27642 27623 27641 27655 27657
= 13595 193
spec 13492 1 13493
refl 27620
law 27661
subst 27659 25 42 27660 27662
subst 27622 27641 27623 27658 27663
subst 27622 27623 27619 27640 27664
subst 27621 27620 27619 27665 27662
+ 4947 5
= 27667 1
+ 51 135
= 27669 304
refl 23090
law 27671
subst 27670 25 42 27660 27672
= 27411 15408
spec 22545 17 22546
spec 27674 1 27675
subst 27668 23090 27619 27673 27676
= 13594 13
refl 169
law 27679
subst 27678 168 13487 15395 27680
subst 27618 23089 27619 27677 27681
subst 27618 27619 27620 27666 27682
subst 27612 25 5 27617 27683
mp 170 27611 27684
intro 27685
mp 16378 2738 27686
intro 27687
gen 27688
mp 107 2738 27689
intro 27690
dne 27691
intro 27692
gen 27693
gen 27694
mp 176 27610 27695
intro 27696
spec 130 1 2738
+ 113 5
= 27699 18
= 15428 113
= 13453 112
imp 27701 27702
= 18885 8
= 18884 5
imp 27704 27705
all 27706
spec 40 113 2738
spec 27707 17 27708
spec 27703 5 27709
+ 13453 17
= 27711 1
+ 1 27624
+ 133 5
= 1 27714
= 27714 1
+ 15351 5
= 27717 1
+ 5 13491
spec 32 112 20914
+ 17 13453
= 27721 25
refl 20896
law 27723
subst 27722 113 13491 27395 27724
+ 15351 1
+ 17 128
= 27726 27727
spec 20580 112 20581
spec 27728 1 27729
subst 27718 20896 27719 27725 27730
subst 27718 27719 27713 27720 27731
= 27714 13
spec 4952 5 4953
refl 159
law 27735
subst 27733 135 27624 27734 27736
subst 27716 27635 27713 27732 27737
subst 27715 159 27713 27738 27736
+ 13491 5
+ 5 127
+ 27741 17
= 27742 1
+ 1 135
+ 5 133
= 27745 8
refl 27744
law 27747
subst 27746 135 27624 27734 27748
+ 27741 1
= 27750 15411
spec 22 112 20616
spec 27751 5 27752
subst 27743 27744 27713 27749 27753
= 27711 42
refl 27699
law 27756
subst 27755 113 13491 27395 27757
subst 27712 27740 27713 27754 27758
subst 27712 27713 159 27739 27759
subst 27712 159 18 2738 27760
mp 27700 27710 27761
mp 114 27698 27762
intro 27763
mp 132 2738 27764
intro 27765
gen 27766
mp 162 2738 27767
intro 27768
dne 27769
intro 27770
gen 27771
gen 27772
gen 27773
mp 167 27697 27774
intro 27775
= 11301 146
imp 27777 89
all 27778
imp 27779 89
= 25338 1563
imp 27781 89
all 27782
imp 27783 89
+ 355 6538
+ 1563 27785
= 27786 146
spec 27782 27785 2738
+ 10390 64
+ 9578 27789
= 27790 798
= 1 20474
refl 1037
law 27793
subst 27792 1037 127 2738 27794
subst 4696 127 1037 27795 12375
* 20474 5
+ 10390 27797
+ 9578 27798
* 20474 1
= 27799 27800
= 1 13453
refl 113
law 27803
subst 27802 113 17 2738 27804
subst 1387 17 113 27805 15897
= 27799 1
+ 355 1219
+ 9999 27808
+ 64 27809
* 1037 113
* 20474 13453
= 1 27812
= 27812 1
+ 5 252
* 27815 13491
+ 17 395
* 27817 27741
= 27818 1
+ 64 355
+ 9999 1219
+ 27820 27821
+ 1307 10390
+ 691 17753
+ 27823 27824
= 27825 1
+ 355 27821
+ 64 27827
+ 10390 27824
+ 1307 27829
= 27830 13390
+ 10390 10007
+ 691 10465
= 27832 27833
spec 23509 9999 23510
spec 27834 1219 27835
refl 27828
law 27837
subst 27831 27827 27809 27836 27838
+ 27823 1
+ 1307 10465
= 27840 27841
spec 21392 355 21393
spec 27842 27821 27843
subst 27826 27828 27810 27839 27844
* 5 13491
* 252 13491
+ 27846 27847
* 17 27741
* 395 27741
+ 27849 27850
= 27851 1
+ 27820 27847
+ 27823 27850
= 27854 27840
= 27850 1
+ 9850 1563
+ 9617 9578
= 27858 1
+ 9999 1563
+ 691 9578
= 27861 10007
spec 10054 112 10055
refl 27860
law 27864
subst 27862 1563 1219 27863 27865
+ 1 9578
= 27858 27867
refl 27857
law 27869
subst 27868 9850 9999 10056 27870
subst 27859 27860 27821 27866 27871
spec 10459 112 10460
subst 27856 27857 27821 27872 27873
refl 27853
law 27875
subst 27855 27847 27821 27874 27876
+ 1 27850
= 27851 27878
= 27849 1
+ 59 355
+ 69 10390
= 27882 10391
refl 27881
law 27884
subst 27883 59 64 22586 27885
spec 20683 1 20684
spec 72 112 27887
subst 27880 27881 27820 27886 27888
refl 27848
law 27890
subst 27879 27846 27820 27889 27891
subst 27852 27853 27822 27877 27892
* 27817 1
+ 70 10052
= 27894 27895
* 135 1
+ 882 59
= 27897 27898
all 27899
spec 80 5 2738
spec 27900 252 27901
spec 27896 13491 27902
subst 27819 27848 27822 27893 27903
subst 27819 27822 27810 27845 27904
* 27815 113
* 27817 13453
= 27907 27894
refl 27906
law 27909
subst 27908 113 13491 27395 27910
* 1 13453
= 27812 27912
spec 10224 5 10225
refl 27811
law 27915
subst 27913 1037 27815 27914 27916
subst 27814 27906 27816 27911 27917
subst 27814 27816 27810 27905 27918
subst 27813 27811 27810 27919 27916
+ 9999 355
+ 64 27921
+ 1219 27922
+ 691 10390
+ 1307 27924
+ 17753 27925
= 27926 1
+ 1219 27921
+ 64 27928
+ 17753 27924
+ 1307 27930
= 27931 13390
= 27930 1
+ 1219 355
+ 9999 27934
+ 17753 10390
+ 691 27936
= 27937 10007
+ 17753 1
+ 1 17753
= 27939 27940
spec 15 1219 2738
spec 27941 355 27942
refl 27935
law 27944
subst 27938 27934 27808 27943 27945
+ 17753 10007
+ 691 27939
= 27947 27948
+ 17780 8
+ 17780 1
+ 5 27951
= 27950 27952
all 27953
spec 34 1219 2738
spec 27954 9999 27955
spec 27949 355 27956
subst 27933 27935 27809 27946 27957
refl 27929
law 27959
subst 27932 27928 27809 27958 27960
+ 17753 13390
+ 1307 27939
= 27962 27963
spec 27954 64 27955
spec 27964 27921 27965
subst 27927 27929 27810 27961 27966
* 1037 1
+ 355 27968
+ 1219 27969
+ 17753 27798
= 27971 27939
= 27798 1
+ 64 9999
+ 355 27974
+ 1307 691
+ 10390 27976
= 27977 1
+ 355 9999
+ 64 27979
+ 10390 691
+ 1307 27981
= 27982 13390
spec 23348 9999 23349
refl 27980
law 27985
subst 27983 27979 27921 27984 27986
+ 10390 13390
= 27988 27841
spec 23509 64 23510
spec 27989 9999 27990
subst 27978 27980 27922 27987 27991
= 27798 10465
= 27797 1
* 27815 1
* 27817 5
= 27996 1
+ 59 9850
+ 69 9617
= 27999 1
+ 64 9850
+ 1307 9617
= 28002 13390
refl 28001
law 28004
subst 28003 9850 9999 10056 28005
= 27999 10238
refl 27998
law 28008
subst 28007 59 64 22586 28009
subst 28000 28001 27974 28006 28010
spec 27896 1 27902
subst 27997 27998 27974 28011 28012
= 27797 64
refl 27968
law 28015
subst 28014 1037 27815 27914 28016
subst 27994 27995 27974 28013 28017
refl 27969
law 28019
subst 27993 27968 27974 28018 28020
subst 27973 27975 27922 27992 28021
refl 27970
law 28023
subst 27972 27969 27922 28022 28024
+ 1 27798
= 27799 28026
+ 1563 27969
refl 28028
law 28029
subst 28027 1563 1219 27863 28030
subst 27807 27970 27923 28025 28031
subst 27807 27923 27810 27967 28032
subst 27807 27810 27811 27920 28033
subst 27801 113 17 27806 28034
subst 27791 1037 127 27796 28035
mp 27787 27788 28036
intro 28037
mp 27784 2738 28038
intro 28039
gen 28040
mp 116 2738 28041
intro 28042
dne 28043
mp 27780 2738 28044
intro 28045
gen 28046
mp 131 2738 28047
intro 28048
dne 28049
intro 28050
intro 28051
gen 28052
gen 28053
gen 28054
gen 28055
mp 158 27776 28056
intro 28057
+ 13563 1
= 28059 133
imp 28060 89
all 28061
imp 28062 89
+ 1566 1
= 28064 13563
imp 28065 89
all 28066
imp 28067 89
+ 13563 8
= 28069 133
spec 28066 8 2738
+ 1566 18
= 28072 13491
+ 20474 1
= 28072 28074
= 28072 1
+ 5 15402
+ 1 28077
+ 1037 113
+ 20474 13453
= 1 28080
= 28080 1
+ 27815 13491
+ 27817 27741
= 28084 1
+ 1 15402
+ 5 28086
spec 32 15402 20914
+ 252 13491
+ 5 28089
+ 395 27741
+ 17 28091
= 28092 25
= 28091 1
+ 1 13563
+ 5 1566
= 28096 8
spec 10224 112 10225
refl 28095
law 28099
subst 28097 13563 15402 28098 28100
+ 309 8
+ 5 10297
= 28102 28103
all 28104
spec 34 252 2738
spec 28105 1 28106
spec 15374 112 28107
subst 28094 28095 28086 28101 28108
refl 28090
law 28110
subst 28093 28089 28086 28109 28111
+ 27817 1
+ 17 10222
= 28113 28114
spec 20580 252 20581
spec 28115 13491 28116
subst 28085 28090 28087 28112 28117
subst 28085 28087 28078 28088 28118
+ 27815 113
+ 27817 13453
= 28121 28113
refl 28120
law 28123
subst 28122 113 13491 27395 28124
+ 1 13453
= 28080 28126
refl 28079
law 28128
subst 28127 1037 27815 27914 28129
subst 28082 28120 28083 28125 28130
subst 28082 28083 28078 28119 28131
subst 28081 28079 28078 28132 28129
+ 15402 13
+ 127 395
+ 28135 20625
= 28136 1
+ 1 27815
+ 112 28138
+ 5 27817
+ 127 28140
= 28141 1
+ 112 27815
+ 1 28143
+ 127 27817
+ 5 28145
= 28146 8
+ 127 25
= 28148 27727
spec 21054 5 21055
spec 28149 252 28150
refl 28144
law 28152
subst 28147 28143 28077 28151 28153
spec 15412 27815 21062
subst 28142 28144 28078 28154 28155
+ 252 13
+ 112 28157
+ 395 20625
+ 127 28159
= 28160 128
= 28159 1
+ 1 1037
+ 5 20474
= 28164 8
refl 28163
law 28166
subst 28165 1037 27815 27914 28167
spec 15374 5 28107
subst 28162 28163 28138 28168 28169
refl 28158
law 28171
subst 28161 28157 28138 28170 28172
+ 28135 1
+ 127 10222
= 28174 28175
+ 1037 1
= 28177 21051
all 28178
spec 23 112 2738
spec 28179 252 28180
spec 28176 13 28181
subst 28137 28158 28139 28173 28182
subst 28137 28139 28078 28156 28183
+ 15402 8
+ 28135 18
= 28186 28174
refl 28185
law 28188
subst 28187 8 13 20857 28189
+ 1 18
= 28072 28191
refl 28069
law 28193
subst 28192 13563 15402 28098 28194
subst 28076 28185 28134 28190 28195
subst 28076 28134 28078 28184 28196
subst 28076 28078 28079 28133 28197
subst 28075 113 17 27806 28198
subst 28073 1037 127 27796 28199
mp 28070 28071 28200
intro 28201
mp 28068 2738 28202
intro 28203
gen 28204
mp 116 2738 28205
intro 28206
dne 28207
mp 28063 2738 28208
intro 28209
gen 28210
mp 131 2738 28211
intro 28212
dne 28213
intro 28214
intro 28215
gen 28216
gen 28217
gen 28218
gen 28219
mp 145 28058 28220
intro 28221
= 15410 17
spec 16368 8 2738
+ 252 18
= 28225 1
= 28225 13
= 1 18884
subst 28228 13453 112 2738 19014
subst 4681 112 13453 28229 5125
+ 1 27741
+ 18884 5
= 1 28232
= 28232 1
+ 19178 5
= 28235 1
+ 5 4951
spec 32 127 20914
+ 17 1037
= 28239 25
spec 15363 1 15364
refl 15411
law 28242
subst 28240 128 4951 28241 28243
+ 19178 1
+ 17 1661
= 28245 28246
spec 20580 127 20581
spec 28247 1 28248
subst 28236 15411 28237 28244 28249
subst 28236 28237 28231 28238 28250
= 28232 13
spec 15363 5 15364
refl 15428
law 28254
subst 28252 13453 27741 28253 28255
subst 28234 27750 28231 28251 28256
subst 28233 15428 28231 28257 28255
+ 127 13
+ 252 20625
= 28260 1
+ 5 18884
= 28262 8
refl 28126
law 28264
subst 28263 13453 27741 28253 28265
spec 15375 1 15376
spec 21053 5 28267
subst 28261 28126 28231 28266 28268
= 28225 1661
refl 15410
law 28271
subst 28270 8 13 20857 28272
subst 28226 28259 28231 28269 28273
subst 28226 28231 15428 28258 28274
subst 28227 13453 112 28230 28275
subst 28226 113 17 27806 28276
mp 28223 28224 28277
intro 28278
mp 16370 2738 28279
intro 28280
gen 28281
mp 116 2738 28282
intro 28283
dne 28284
mp 12915 2738 28285
intro 28286
gen 28287
mp 116 2738 28288
intro 28289
dne 28290
intro 28291
intro 28292
gen 28293
gen 28294
gen 28295
mp 126 28222 28296
intro 28297
= 10030 1
spec 106 0 2738
= 10032 1
subst 28301 5 1 2738 10036
mp 28299 28300 28302
intro 28303
intro 28304
gen 28305
gen 28306
mp 111 28298 28307
intro 28308
= 10260 193
spec 100 51 2738
= 1 6
subst 28312 193 304 10278 27542
subst 10264 304 193 28313 10262
mp 28310 28311 28314
intro 28315
gen 28316
mp 103 28309 28317
intro 28318
spec 95 1 2738
mp 3 28320 13804
intro 28321
gen 28322
mp 98 28319 28323
intro 28324
= 5874 1
spec 90 0 2738
mp 28326 28327 10268
intro 28328
gen 28329
mp 93 28325 28330
intro 28331
* 69 193
* 5 193
* 17 28334
= 28333 28335
imp 84 28336
all 28337
* 59 0
* 5 16162
= 28339 28340
ind 84
* 69 0
= 28343 1
= 6580 70
= 1 6576
mul0 1
law 28347
refl 16162
law 28349
subst 28346 16162 0 28348 28350
refl 6576
law 28352
subst 28345 0 16162 28351 28353
= 1 6580
subst 28355 6576 0 6588 28353
subst 2723 6576 28340 28354 28356
mul0 59
law 28358
subst 28344 0 28340 28357 28359
mp 28341 28342 28360
* 934 6
= 28362 1
+ 82 69
* 934 5
+ 28365 934
= 28366 1
+ 83 69
+ 23759 934
= 28369 1
+ 59 5
* 17 28371
+ 69 17
* 112 28373
= 28374 882
= 1 1803
mulS 5 1
law 28377
refl 28334
law 28379
subst 28376 28334 28371 28378 28380
refl 28372
law 28382
subst 28375 28371 28334 28381 28383
= 1 28374
* 112 1343
+ 23759 882
= 28386 28387
spec 11785 59 11786
spec 28388 5 28389
subst 28385 28372 28368 28390 28383
subst 28370 28372 28335 28384 28391
= 28366 13502
refl 28364
law 28394
subst 28393 82 83 2738 28395
subst 28367 28368 28335 28392 28396
mulS 69 1
law 28398
subst 28363 28364 28335 28397 28399
intro 28400
gen 28401
mp 28338 28361 28402
gen 28403
gen 28404
mp 87 28332 28405
intro 28406
* 13460 5
= 28408 1
* 1 18
* 5 13460
= 28411 1
+ 13808 64
+ 355 1307
= 28414 1
+ 70 64
+ 148 1307
= 28417 1813
spec 66 1 2738
spec 65 5 28419
refl 28416
law 28421
subst 28418 64 59 28420 28422
= 28414 13380
spec 65 17 28419
refl 28413
law 28426
subst 28424 13808 70 28425 28427
subst 28415 28416 77 28423 28428
* 5 113
+ 355 59
= 28430 28431
spec 73 17 20719
spec 28432 5 28433
subst 28412 28413 77 28429 28434
* 13460 1
* 1 13460
= 28436 28437
spec 66 18 2738
spec 28438 1 28439
subst 28409 28410 77 28435 28440
gen 28441
gen 28442
gen 28443
mp 81 28407 28444
intro 28445
* 17 27566
* 17 193
+ 69 28448
= 28447 28449
imp 72 28450
all 28451
* 5 5874
+ 59 6576
= 28453 28454
ind 72
* 17 10030
= 28457 1
= 69 1
+ 59 0
+ 69 0
= 28461 1343
refl 28460
law 28463
subst 28462 0 6576 28356 28464
= 1 28461
add0 59
law 28467
subst 28466 28460 59 28468 28464
subst 28459 28460 28454 28465 28469
= 28457 70
refl 28453
law 28472
subst 28471 5874 1 10268 28473
subst 28458 59 28454 28470 28474
mp 28455 28456 28475
* 112 27578
= 28477 1
* 17 9
s 18
* 112 28480
= 28481 1
+ 68 17
* 112 18
+ 28484 112
= 28485 1
+ 71 17
+ 934 148
+ 28488 112
= 28489 1
+ 70 17
+ 69 28491
+ 148 112
+ 934 28493
= 28494 1361
* 112 6
= 1 28496
mulS 17 1
law 28498
refl 28448
law 28500
subst 28497 28448 28491 28499 28501
refl 28492
law 28503
subst 28495 28491 28448 28502 28504
+ 28488 1
+ 934 1813
= 28506 28507
+ 11287 1
+ 1429 8
= 28509 28510
all 28511
spec 23 69 2738
spec 28512 70 28513
spec 28508 17 28514
subst 28490 28492 28449 28505 28515
= 28485 13491
refl 28483
law 28518
subst 28517 68 71 2738 28519
subst 28486 28487 28449 28516 28520
mulS 17 8
law 28522
subst 28482 28483 28449 28521 28523
= 28477 882
addS 5 1
law 28526
refl 28447
law 28528
subst 28525 27566 9 28527 28529
subst 28478 28479 28449 28524 28530
intro 28531
gen 28532
mp 28452 28476 28533
gen 28534
gen 28535
mp 75 28446 28536
intro 28537
= 28334 25974
imp 65 28539
all 28540
= 16162 48
ind 65
= 6576 1
= 1 13806
refl 48
law 28546
subst 28545 48 0 10671 28547
subst 28544 0 48 28548 28348
mp 28542 28543 28549
= 1803 1
= 28373 1
+ 64 5
* 6 17
= 1 28554
spec 62 1 2738
spec 61 5 28556
refl 25974
law 28558
subst 28555 25974 28553 28557 28559
= 28373 42
refl 28371
law 28562
subst 28561 59 64 2738 28563
subst 28552 28553 25974 28560 28564
subst 28551 28371 25974 28565 28378
intro 28566
gen 28567
mp 28541 28550 28568
gen 28569
mp 67 28538 28570
intro 28571
* 6 193
+ 28334 193
= 28573 28574
imp 61 28575
all 28576
+ 16162 0
= 26109 28578
ind 61
= 26113 1
= 1 6577
add0 16162
law 28583
refl 28578
law 28585
subst 28582 28578 16162 28584 28586
subst 2723 16162 28578 28587 28351
subst 28581 0 28578 28588 26117
mp 28579 28580 28589
* 168 6
= 28591 1
+ 16391 168
= 28593 1
+ 60 6
+ 69 5
+ 28596 168
= 28597 1
+ 60 5
s 28599
+ 28596 17
s 28601
= 28602 1
+ 28371 1
s 28604
+ 28373 5
s 28606
= 28607 1
+ 28371 193
+ 28373 6
= 28610 27568
refl 28609
law 28612
subst 28611 28371 28334 28381 28613
= 1 28610
addS 28371 1
law 28616
subst 28615 28609 28605 28617 28613
subst 28608 28609 28574 28614 28618
= 28602 193
+ 28596 1
+ 1343 5
= 28621 28622
+ 1020 1
+ 1361 5
= 28624 28625
all 28626
spec 29 59 2738
spec 28627 1 28628
spec 28623 5 28629
refl 28600
law 28631
subst 28620 28599 28604 28630 28632
subst 28603 28605 28574 28619 28633
addS 60 5
law 28635
subst 28598 28600 28574 28634 28636
= 28593 10050
subst 28638 58 60 2738 26235
subst 28594 28595 28574 28637 28639
mulS 6 1
law 28641
subst 28592 26233 28574 28640 28642
intro 28643
gen 28644
mp 28577 28590 28645
gen 28646
mp 63 28572 28647
intro 28648
* 51 193
= 28650 193
imp 56 28651
all 28652
* 51 0
= 28654 0
ind 56
mul0 51
law 28657
mp 28655 28656 28658
* 51 6
= 28660 1
+ 55 51
+ 218 51
= 28663 1
+ 55 0
s 28665
+ 218 0
s 28667
= 28668 1
subst 25108 55 1 2738 25110
= 28668 193
add0 55
law 28672
refl 28666
law 28674
subst 28671 28665 55 28673 28675
subst 28669 25101 193 28670 28676
addS 55 0
law 28678
subst 28664 28666 193 28677 28679
mulS 51 1
law 28681
subst 28661 28662 193 28680 28682
intro 28683
gen 28684
mp 28653 28659 28685
mp 57 28649 28686
intro 28687
= 20667 1
+ 16162 1
+ 6576 5
= 28691 1
= 28691 13
refl 28690
law 28694
subst 28693 16162 0 28348 28695
subst 28692 2 1 13804 28696
mulS 1 0
law 28698
subst 28689 28690 1 28697 28699
gen 28700
mp 54 28688 28701
intro 28702
* 0 193
= 28704 0
imp 49 28705
all 28706
* 0 0
= 28708 0
ind 49
mul0 0
law 28711
mp 28709 28710 28712
* 0 6
= 28714 1
+ 48 0
+ 13806 0
= 28717 1
add0 48
law 28719
subst 28718 48 0 2738 28720
mulS 0 1
law 28722
subst 28715 28716 0 28721 28723
intro 28724
gen 28725
mp 28707 28713 28726
mp 50 28703 28727
intro 28728
= 113 25
imp 28730 4680
= 128 8
imp 28732 3100
all 28733
spec 40 17 2738
spec 28734 5 28735
spec 28731 1 28736
= 135 1
= 27624 1
spec 14 5 10261
subst 28739 13 8 28740 2738
subst 28738 42 8 28741 27660
mp 36 28737 28742
intro 28743
gen 28744
gen 28745
gen 28746
mp 47 28729 28747
intro 28748
+ 17 193
= 28750 27566
imp 28751 37
imp 38 28752
all 28753
= 10030 5874
imp 28755 104
ind 38
subst 28301 5874 1 10268 2738
subst 1446 10030 1 28758 27583
intro 28759
mp 28756 28757 28760
= 27620 9
inj 25 8
law 28763
+ 112 6
= 28765 1
subst 28766 27566 9 28527 2738
= 1 28765
addS 17 1
law 28769
refl 28750
law 28771
subst 28768 28750 27620 28770 28772
subst 27622 28750 9 28767 28773
mp 28762 28764 28774
mp 36 2738 28775
intro 28776
intro 28777
gen 28778
mp 28754 28761 28779
gen 28780
gen 28781
mp 41 28749 28782
intro 28783
+ 112 18
= 28785 1
+ 13460 5
= 28787 1
+ 20625 1
+ 17 112
+ 28790 1
= 28791 21312
spec 20580 17 20581
spec 28792 1 28793
= 28787 13
spec 13492 5 13493
refl 19
law 28797
subst 28795 18 20625 28796 28798
subst 28788 28789 31 28794 28799
= 1 28787
+ 13460 1
= 28802 21311
spec 15430 5 15431
spec 28803 1 28804
subst 28801 19 20 28805 28798
subst 28786 19 31 28800 28806
gen 28807
gen 28808
gen 28809
mp 35 28784 28810
intro 28811
+ 17 13
+ 135 17
= 1 28814
spec 15430 1 15431
spec 20579 5 28816
refl 26
law 28818
subst 28815 26 28813 28817 28819
= 28785 113
refl 20
law 28822
subst 28821 8 13 20857 28823
subst 28786 28813 26 28820 28824
subst 28788 20 26 28825 28805
gen 28826
gen 28827
gen 28828
mp 30 28812 28829
intro 28830
+ 18 193
+ 17 27566
= 28832 28833
imp 21 28834
all 28835
+ 8 0
+ 5 5874
= 28837 28838
ind 21
+ 18 0
= 28841 1
= 18 25
= 1 10030
refl 5874
law 28845
subst 28844 5874 1 10268 28846
refl 8
law 28848
subst 28843 1 5874 28847 28849
add0 8
law 28851
subst 28842 8 28838 28850 28852
mp 28839 28840 28853
+ 13460 6
= 28855 1
s 19
s 28787
= 28858 1
s 20
s 28785
= 28861 1
+ 17 9
+ 112 28480
= 28864 113
= 1 27578
subst 28866 27566 9 28527 27594
refl 28863
law 28868
subst 28865 9 27566 28867 28869
= 1 28864
addS 17 8
law 28872
subst 28871 28863 28860 28873 28869
subst 28862 28863 28833 28870 28874
= 28858 193
refl 28857
law 28877
subst 28876 19 20 2738 28878
subst 28859 28860 28833 28875 28879
addS 18 1
law 28881
subst 28856 28857 28833 28880 28882
intro 28883
gen 28884
mp 28836 28854 28885
gen 28886
gen 28887
mp 24 28831 28888
intro 28889
= 27566 23073
imp 14 28891
all 28892
= 5874 2
ind 14
+ 0 5
= 1 28896
refl 2
law 28898
subst 28897 2 1 13804 28899
subst 28299 1 2 28900 10268
mp 28894 28895 28901
= 28480 1
s 13
= 1 23076
spec 11 1 2738
spec 10 5 28906
subst 28905 23073 28904 28907 23106
= 28480 193
refl 9
law 28910
subst 28909 8 13 2738 28911
subst 28903 28904 23073 28908 28912
subst 27579 9 23073 28913 28527
intro 28914
gen 28915
mp 28893 28902 28916
gen 28917
mp 16 28890 28918
intro 28919
+ 6 193
s 27566
= 28921 28922
imp 10 28923
all 28924
+ 193 0
= 28926 10265
ind 10
+ 6 0
= 28929 1
subst 27520 1 5874 28847 27542
add0 193
law 28932
subst 28930 193 10265 28931 28933
mp 28927 28928 28934
+ 168 6
= 28936 1
s 7
s 23079
= 28939 1
s 9
s 28480
= 28942 193
refl 28941
law 28944
subst 28943 9 27566 28867 28945
= 28939 193
refl 28938
law 28948
subst 28947 7 9 2738 28949
subst 28940 28941 28922 28946 28950
addS 6 1
law 28952
subst 28937 28938 28922 28951 28953
intro 28954
gen 28955
mp 28925 28935 28956
gen 28957
mp 12 28920 28958
intro 28959
+ 0 193
= 28961 193
imp 3 28962
all 28963
= 6583 0
ind 3
mp 28965 28966 6585
+ 0 6
= 28968 1
s 2
s 28896
= 28971 193
refl 28970
law 28973
subst 28972 2 1 2738 28974
addS 0 1
law 28976
subst 28969 28970 193 28975 28977
intro 28978
gen 28979
mp 28964 28967 28980
mp 4 28960 28981"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 3 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n8) + n14) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n9 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n9) + n14) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n10 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n10) + n14) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((n8 = 0) → (n13 = (n1 * n12))) → (((((n9 = 0) → (n13 = (n2 * n11))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = n0))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = n1))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = n2))))) → ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((((n1 = 0) → (n5 = 0)) → (((n1 = (Nat.succ 0)) → (n5 = n4)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n8) + n14) = 0))))) → ((((n7 = 0) → (n9 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n9) + n14) = n4))))) → ((((n7 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n10) + n14) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10))))) → (((n8 = 0) → (n13 = (n1 * n12))) ∧ (((n9 = 0) → (n13 = (n2 * n11))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = n0))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = n1))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = n2))))) ∧ (((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = n3))))))))))))))))))))))))) → (((n1 = 0) → (n5 = 0)) ∧ ((n1 = (Nat.succ 0)) → (n5 = n4)))))))))) :=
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
