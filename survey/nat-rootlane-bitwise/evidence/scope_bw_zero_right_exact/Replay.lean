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
= 121 75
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
= 136 0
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
imp 148 289
= 32 1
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
= 2062 1669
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
= 2077 0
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
imp 1667 191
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
= 112 51
imp 2729 1950
imp 2212 2730
all 2731
all 2732
all 2733
all 2734
all 2735
all 2736
hyp
= 2062 2154
imp 2739 89
imp 2060 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2056 2745
imp 2746 89
imp 2052 2747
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
imp 2088 2792
imp 2749 2793
imp 2049 2794
all 2795
all 2796
all 2797
all 2798
all 2799
all 2800
all 2801
all 2802
imp 2074 191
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
imp 2051 191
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
imp 2050 191
imp 2907 2908
all 2909
all 2910
* 2866 5
= 1 2912
imp 2051 2913
v n17
= 1 2915
imp 393 2916
imp 505 2917
imp 2159 2918
imp 2158 2919
imp 2166 2867
imp 505 2921
imp 2159 2922
imp 2158 2923
imp 2924 2186
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 2157 2930
imp 2931 89
imp 2932 89
imp 2914 2933
imp 2934 89
imp 2150 2935
imp 2138 2936
imp 2120 2937
imp 2102 2938
imp 2088 2939
imp 2073 2940
imp 2049 2941
all 2942
all 2943
all 2944
all 2945
all 2946
all 2947
all 2948
all 2949
imp 2950 2213
all 2951
all 2952
all 2953
v n18
= 1 2955
imp 393 2956
imp 505 2957
imp 2159 2958
imp 2158 2959
imp 2960 2189
imp 2961 89
imp 2962 89
imp 2157 2963
imp 2964 89
imp 2965 89
imp 2153 2966
imp 2967 89
imp 2150 2968
imp 2138 2969
imp 2120 2970
imp 2102 2971
imp 2088 2972
imp 2073 2973
imp 2049 2974
all 2975
all 2976
all 2977
all 2978
all 2979
all 2980
all 2981
all 2982
imp 2983 2213
all 2984
all 2985
all 2986
all 2987
spec 2219 252 2738
spec 2988 127 2989
spec 2954 112 2990
spec 2911 17 2991
spec 2859 5 2992
spec 2805 1 2993
mp 2212 2994 2738
mp 1667 2995 2738
intro 2996
mp 2213 2738 2997
= 127 51
imp 2999 1406
imp 2803 3000
= 252 51
imp 3002 1950
imp 2856 3003
all 3004
= 395 51
imp 3006 1950
imp 2907 3007
all 3008
all 3009
imp 2950 2730
all 3011
all 3012
all 3013
imp 2983 2730
all 3015
all 3016
all 3017
all 3018
spec 2736 252 2738
spec 3019 127 3020
spec 3014 112 3021
spec 3010 17 3022
spec 3005 5 3023
spec 3001 1 3024
mp 2212 3025 2738
mp 2729 3026 2738
intro 3027
mp 2730 2998 3028
intro 3029
intro 3030
gen 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
intro 3037
= 2313 400
imp 3039 89
imp 2311 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 2307 3045
imp 3046 89
imp 2303 3047
imp 3048 89
= 1361 511
imp 3050 89
imp 1360 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 499 3056
imp 3057 89
imp 506 3058
imp 3059 89
imp 3060 2560
imp 2620 3061
imp 2523 3062
imp 3049 3063
imp 2596 3064
all 3065
all 3066
all 3067
all 3068
all 3069
all 3070
all 3071
spec 2727 1 2738
spec 2726 5 3073
* 309 5
+ 3075 1
= 3076 0
imp 3077 89
imp 2060 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 2056 3083
imp 3084 89
imp 2908 3085
imp 3086 89
imp 3087 89
all 3088
imp 2008 89
all 3090
imp 3091 89
spec 1385 0 2738
spec 3092 252 3093
= 127 5
imp 1962 89
all 3096
spec 1423 1 2738
spec 1422 216 3098
= 252 17
= 395 1
= 798 112
refl 2012
law 3103
subst 2161 2012 51 2738 3104
spec 56 17 2738
subst 3102 51 2012 3105 3106
= 252 2753
imp 393 3108
imp 1667 89
= 252 2756
imp 191 3111
imp 505 3112
imp 1851 3113
imp 3110 3114
= 252 2160
imp 721 3116
imp 505 3117
imp 1851 3118
imp 3110 3119
= 252 2012
imp 191 3121
imp 2172 3122
imp 1851 3123
imp 3110 3124
= 252 2154
imp 721 3126
imp 2172 3127
imp 1851 3128
imp 3110 3129
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 3120 3134
imp 3135 89
imp 3136 89
imp 3115 3137
imp 3138 89
imp 3139 89
imp 3109 3140
* 2160 1
= 252 3142
imp 1667 3143
imp 3141 89
imp 3145 89
imp 3144 3146
= 252 395
imp 1478 3148
= 2332 216
imp 3150 89
all 3151
imp 3152 89
+ 1488 395
= 3154 309
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
imp 1483 3161
imp 3162 89
imp 3149 3163
imp 3164 89
= 17 112
imp 1478 3166
= 2109 127
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 2108 3172
imp 3173 89
imp 1483 3174
imp 3175 89
imp 3167 3176
imp 3177 89
= 309 0
imp 3179 2050
= 304 400
imp 3181 89
all 3182
imp 3183 89
= 7 511
imp 3185 89
all 3186
imp 3187 89
* 400 309
+ 3189 1
= 3190 1669
imp 3191 89
imp 3188 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3184 3197
imp 3198 89
imp 3180 3199
imp 3200 89
imp 3179 393
* 400 17
+ 3203 1
= 3204 0
imp 3205 89
imp 3188 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3184 3211
imp 3212 89
imp 3202 3213
imp 3214 89
imp 3179 1667
* 400 127
+ 3217 1
= 3218 2154
imp 3219 89
imp 3188 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3184 3225
imp 3226 89
imp 3216 3227
imp 3228 89
= 169 2160
imp 3230 89
all 3231
imp 3232 89
imp 3233 1876
all 3234
all 3235
+ 2022 1
s 2154
* 3238 5
s 3239
= 3237 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 1669
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3236 3254
imp 3255 89
imp 3256 89
imp 232 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 169 2756
imp 3266 89
all 3267
imp 3268 89
imp 3269 1876
all 3270
all 3271
+ 3238 1
s 2012
* 3274 5
s 3275
= 3273 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 2154
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3272 3290
imp 3291 89
imp 3292 89
imp 232 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
= 400 0
imp 3302 2074
= 304 511
imp 3304 89
all 3305
imp 3306 89
= 7 1669
imp 3308 89
all 3309
imp 3310 89
* 511 252
+ 3312 1
= 3313 2012
imp 3314 89
imp 3311 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3307 3320
imp 3321 89
imp 3303 3322
imp 3323 89
imp 3302 505
* 511 112
+ 3326 1
= 3327 0
imp 3328 89
imp 3311 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3307 3334
imp 3335 89
imp 3325 3336
imp 3337 89
imp 3302 3179
* 511 400
+ 3340 1
= 3341 2154
imp 3342 89
imp 3311 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3307 3348
imp 3349 89
imp 3339 3350
imp 3351 89
= 5 17
imp 1478 3353
= 2127 112
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 2126 3359
imp 3360 89
imp 1483 3361
imp 3362 89
imp 3354 3363
imp 3364 89
= 1 309
imp 1478 3366
= 1489 400
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 1487 3372
imp 3373 89
imp 1483 3374
imp 3375 89
imp 3367 3376
imp 3377 89
imp 2074 2807
* 2160 112
= 1 3380
imp 505 3381
imp 505 89
imp 1667 2813
imp 3383 3384
imp 2159 3385
imp 1667 2817
imp 3383 3387
imp 2159 3388
imp 2729 2162
imp 3383 3390
imp 2159 3391
imp 2729 2168
imp 3383 3393
imp 2159 3394
imp 3395 89
imp 3392 3396
imp 3397 89
imp 3398 89
imp 3389 3399
imp 3400 89
imp 3401 89
imp 3386 3402
imp 3403 89
imp 3404 89
imp 3382 3405
imp 3406 89
imp 3407 89
imp 3379 3408
imp 3409 89
imp 3378 3410
imp 3365 3411
imp 2523 3412
imp 3352 3413
imp 3338 3414
imp 3324 3415
imp 3301 3416
= 169 2457
imp 3418 89
all 3419
imp 3420 89
imp 3421 1876
all 3422
all 3423
+ 3274 1
s 2160
* 3426 5
s 3427
= 3425 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 2012
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3424 3442
imp 3443 89
imp 3444 89
imp 232 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 511 0
imp 3454 2051
= 304 1669
imp 3456 89
all 3457
imp 3458 89
= 7 2154
imp 3460 89
all 3461
imp 3462 89
* 1669 395
+ 3464 1
= 3465 2160
imp 3466 89
imp 3463 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3459 3472
imp 3473 89
imp 3455 3474
imp 3475 89
imp 3454 1667
* 1669 127
+ 3478 1
= 3479 0
imp 3480 89
imp 3463 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3459 3486
imp 3487 89
imp 3477 3488
imp 3489 89
imp 3454 3302
* 1669 511
+ 3492 1
= 3493 2012
imp 3494 89
imp 3463 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3459 3500
imp 3501 89
imp 3491 3502
imp 3503 89
= 127 252
imp 1478 3505
= 1717 216
imp 3507 89
all 3508
imp 3509 89
+ 1488 252
= 3511 395
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 1483 3518
imp 3519 89
imp 3506 3520
imp 3521 89
imp 1478 1458
= 2127 127
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 2126 3528
imp 3529 89
imp 1483 3530
imp 3531 89
imp 3523 3532
imp 3533 89
= 1 400
imp 1478 3535
= 1489 511
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 1487 3541
imp 3542 89
imp 1483 3543
imp 3544 89
imp 3536 3545
imp 3546 89
* 2756 127
= 1 3548
imp 1667 3549
imp 2074 2868
imp 3110 3551
imp 2158 3552
imp 2074 2872
imp 3110 3554
imp 2158 3555
imp 2999 2758
imp 3110 3557
imp 2158 3558
imp 2999 2762
imp 3110 3560
imp 2158 3561
imp 3562 89
imp 3559 3563
imp 3564 89
imp 3565 89
imp 3556 3566
imp 3567 89
imp 3568 89
imp 3553 3569
imp 3570 89
imp 3571 89
imp 3550 3572
imp 3573 89
imp 3574 89
imp 2862 3575
imp 3576 89
imp 3547 3577
imp 3534 3578
imp 3522 3579
imp 3504 3580
imp 3490 3581
imp 3476 3582
imp 3453 3583
all 3584
= 169 2866
imp 3586 89
all 3587
imp 3588 89
imp 3589 1876
all 3590
all 3591
+ 3426 1
s 2756
* 3594 5
s 3595
= 3593 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 2160
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 3609 89
imp 3592 3610
imp 3611 89
imp 3612 89
imp 232 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 1669 0
imp 3622 2050
= 304 2154
imp 3624 89
all 3625
imp 3626 89
= 7 2012
imp 3628 89
all 3629
imp 3630 89
* 2154 309
+ 3632 1
= 3633 2756
imp 3634 89
imp 3631 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3627 3640
imp 3641 89
imp 3623 3642
imp 3643 89
imp 3622 2074
* 2154 252
+ 3646 1
= 3647 0
imp 3648 89
imp 3631 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3627 3654
imp 3655 89
imp 3645 3656
imp 3657 89
imp 3622 3454
* 2154 1669
+ 3660 1
= 3661 2160
imp 3662 89
imp 3631 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3627 3668
imp 3669 89
imp 3659 3670
imp 3671 89
= 17 395
imp 1478 3673
= 2109 309
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 2108 3679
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
imp 2050 2913
* 2457 17
= 1 3700
imp 2074 3701
imp 2050 89
imp 3703 2919
imp 3703 2923
imp 2172 2813
imp 2159 3706
imp 3703 3707
imp 2172 2817
imp 2159 3709
imp 3703 3710
imp 3711 89
imp 3708 3712
imp 3713 89
imp 3714 89
imp 3705 3715
imp 3716 89
imp 3717 89
imp 3704 3718
imp 3719 89
imp 3720 89
imp 3702 3721
imp 3722 89
imp 3723 89
imp 3699 3724
imp 3725 89
imp 3698 3726
imp 2138 3727
imp 3685 3728
imp 3672 3729
imp 3658 3730
imp 3644 3731
imp 3621 3732
all 3733
all 3734
= 169 2915
imp 3736 89
all 3737
imp 3738 89
imp 3739 1876
all 3740
all 3741
+ 3594 1
s 2457
* 3744 5
s 3745
= 3743 3746
imp 3747 89
all 3748
imp 3749 89
* 1 3746
+ 3751 2756
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3750 3757
imp 3758 89
imp 3759 89
imp 3742 3760
imp 3761 89
imp 3762 89
imp 232 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 2154 0
imp 3772 3179
= 304 2012
imp 3774 89
all 3775
imp 3776 89
= 7 2160
imp 3778 89
all 3779
imp 3780 89
* 2012 400
+ 3782 1
= 3783 2457
imp 3784 89
imp 3781 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3777 3790
imp 3791 89
imp 3773 3792
imp 3793 89
imp 3772 2051
* 2012 395
+ 3796 1
= 3797 0
imp 3798 89
imp 3781 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3777 3804
imp 3805 89
imp 3795 3806
imp 3807 89
imp 3772 1667
* 2012 127
+ 3810 1
= 3811 2756
imp 3812 89
imp 3781 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3777 3818
imp 3819 89
imp 3809 3820
imp 3821 89
= 17 309
imp 1478 3823
= 2109 400
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 2108 3829
imp 3830 89
imp 1483 3831
imp 3832 89
imp 3824 3833
imp 3834 89
= 5 252
imp 1478 3836
= 2127 395
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 2126 3842
imp 3843 89
imp 1483 3844
imp 3845 89
imp 3837 3846
imp 3847 89
* 2915 5
= 1 3849
imp 3179 3850
* 2866 17
= 1 3852
imp 2051 3853
imp 3179 89
imp 2158 2958
imp 3855 3856
imp 2166 2916
imp 505 3858
imp 2158 3859
imp 3855 3860
imp 2172 2868
imp 2158 3862
imp 3855 3863
imp 2172 2872
imp 2158 3865
imp 3855 3866
imp 3867 89
imp 3864 3868
imp 3869 89
imp 3870 89
imp 3861 3871
imp 3872 89
imp 3873 89
imp 3857 3874
imp 3875 89
imp 3876 89
imp 3854 3877
imp 3878 89
imp 3879 89
imp 3851 3880
imp 3881 89
imp 2150 3882
imp 3848 3883
imp 3835 3884
imp 3822 3885
imp 3808 3886
imp 3794 3887
imp 3771 3888
all 3889
all 3890
all 3891
= 169 2955
imp 3893 89
all 3894
imp 3895 89
imp 3896 1876
all 3897
all 3898
+ 3744 1
s 2866
* 3901 5
s 3902
= 3900 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 2457
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
imp 3916 89
imp 3899 3917
imp 3918 89
imp 3919 89
imp 232 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
= 2012 0
imp 3929 3302
= 304 2160
imp 3931 89
all 3932
imp 3933 89
= 7 2756
imp 3935 89
all 3936
imp 3937 89
* 2160 511
+ 3939 1
= 3940 2866
imp 3941 89
imp 3938 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3934 3947
imp 3948 89
imp 3930 3949
imp 3950 89
imp 3929 2074
* 2160 252
+ 3953 1
= 3954 0
imp 3955 89
imp 3938 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3934 3961
imp 3962 89
imp 3952 3963
imp 3964 89
imp 3929 1667
* 2160 127
+ 3967 1
= 3968 2457
imp 3969 89
imp 3938 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3934 3975
imp 3976 89
imp 3966 3977
imp 3978 89
= 17 400
imp 1478 3980
= 2109 511
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 2108 3986
imp 3987 89
imp 1483 3988
imp 3989 89
imp 3981 3990
imp 3991 89
* 2955 5
= 1 3993
imp 3302 3994
* 2915 17
= 1 3996
imp 2074 3997
imp 3302 89
v n19
= 1 4000
imp 393 4001
imp 505 4002
imp 2159 4003
imp 3999 4004
imp 2166 2956
imp 505 4006
imp 2159 4007
imp 3999 4008
imp 2172 2917
imp 2159 4010
imp 3999 4011
imp 2172 2921
imp 2159 4013
imp 3999 4014
imp 4015 89
imp 4012 4016
imp 4017 89
imp 4018 89
imp 4009 4019
imp 4020 89
imp 4021 89
imp 4005 4022
imp 4023 89
imp 4024 89
imp 3998 4025
imp 4026 89
imp 4027 89
imp 3995 4028
imp 4029 89
imp 2150 4030
imp 2138 4031
imp 3992 4032
imp 3979 4033
imp 3965 4034
imp 3951 4035
imp 3928 4036
all 4037
all 4038
all 4039
all 4040
= 169 4000
imp 4042 89
all 4043
imp 4044 89
imp 4045 1876
all 4046
all 4047
+ 3901 1
s 2915
* 4050 5
s 4051
= 4049 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 2866
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
imp 4065 89
imp 4048 4066
imp 4067 89
imp 4068 89
imp 232 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 2160 0
imp 4078 2051
= 304 2756
imp 4080 89
all 4081
imp 4082 89
= 7 2457
imp 4084 89
all 4085
imp 4086 89
* 2756 395
+ 4088 1
= 4089 2915
imp 4090 89
imp 4087 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4083 4096
imp 4097 89
imp 4079 4098
imp 4099 89
imp 4078 2074
* 2756 252
+ 4102 1
= 4103 0
imp 4104 89
imp 4087 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4083 4110
imp 4111 89
imp 4101 4112
imp 4113 89
imp 4078 1667
+ 3548 1
= 4116 2866
imp 4117 89
imp 4087 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4083 4123
imp 4124 89
imp 4115 4125
imp 4126 89
* 4000 5
= 1 4128
imp 2051 4129
* 2955 17
= 1 4131
imp 2074 4132
v n20
= 1 4134
imp 393 4135
imp 505 4136
imp 2159 4137
imp 2158 4138
imp 2166 4001
imp 505 4140
imp 2159 4141
imp 2158 4142
imp 2172 2957
imp 2159 4144
imp 2158 4145
imp 2172 3858
imp 2159 4147
imp 2158 4148
imp 4149 89
imp 4146 4150
imp 4151 89
imp 4152 89
imp 4143 4153
imp 4154 89
imp 4155 89
imp 4139 4156
imp 4157 89
imp 4158 89
imp 4133 4159
imp 4160 89
imp 4161 89
imp 4130 4162
imp 4163 89
imp 2150 4164
imp 2138 4165
imp 2120 4166
imp 4127 4167
imp 4114 4168
imp 4100 4169
imp 4077 4170
all 4171
all 4172
all 4173
all 4174
all 4175
= 169 4134
imp 4177 89
all 4178
imp 4179 89
imp 4180 1876
all 4181
all 4182
s 2955
* 4184 5
s 4185
= 2021 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 511
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 89
imp 4183 4200
imp 4201 89
imp 4202 89
imp 232 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
= 2062 2955
imp 4212 89
imp 2060 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 2056 4218
imp 4219 89
imp 2052 4220
imp 4221 89
= 2091 2915
imp 4223 89
imp 2060 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 2056 4229
imp 4230 89
imp 2089 4231
imp 4232 89
* 4134 5
= 1 4234
imp 2051 4235
* 4000 17
= 1 4237
imp 2074 4238
v n21
= 1 4240
imp 393 4241
imp 505 4242
imp 2159 4243
imp 2158 4244
imp 2166 4135
imp 505 4246
imp 2159 4247
imp 2158 4248
imp 2172 4002
imp 2159 4250
imp 2158 4251
imp 2172 4006
imp 2159 4253
imp 2158 4254
imp 4255 89
imp 4252 4256
imp 4257 89
imp 4258 89
imp 4249 4259
imp 4260 89
imp 4261 89
imp 4245 4262
imp 4263 89
imp 4264 89
imp 4239 4265
imp 4266 89
imp 4267 89
imp 4236 4268
imp 4269 89
imp 2150 4270
imp 2138 4271
imp 2120 4272
imp 4233 4273
imp 2088 4274
imp 4222 4275
imp 4211 4276
all 4277
all 4278
all 4279
all 4280
all 4281
all 4282
= 2062 4000
imp 4284 89
imp 2060 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 2056 4290
imp 4291 89
imp 2052 4292
imp 4293 89
= 2091 2955
imp 4295 89
imp 2060 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 2056 4301
imp 4302 89
imp 2089 4303
imp 4304 89
* 4240 5
= 1 4306
imp 2051 4307
* 4134 17
= 1 4309
imp 2074 4310
v n22
= 1 4312
imp 393 4313
imp 505 4314
imp 2159 4315
imp 2158 4316
imp 2166 4241
imp 505 4318
imp 2159 4319
imp 2158 4320
imp 2172 4136
imp 2159 4322
imp 2158 4323
imp 2172 4140
imp 2159 4325
imp 2158 4326
imp 4327 89
imp 4324 4328
imp 4329 89
imp 4330 89
imp 4321 4331
imp 4332 89
imp 4333 89
imp 4317 4334
imp 4335 89
imp 4336 89
imp 4311 4337
imp 4338 89
imp 4339 89
imp 4308 4340
imp 4341 89
imp 2150 4342
imp 2138 4343
imp 2120 4344
imp 4305 4345
imp 2088 4346
imp 4294 4347
imp 2049 4348
all 4349
all 4350
all 4351
all 4352
all 4353
all 4354
all 4355
spec 4356 400 2738
spec 4283 309 4357
spec 4176 112 4358
spec 4041 5 4359
spec 3892 395 4360
spec 3735 17 4361
spec 3585 1 4362
spec 3417 252 4363
mp 3265 4364 2738
imp 191 2074
+ 253 1
= 4367 2012
imp 4368 89
imp 292 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 308 4374
imp 4375 89
imp 4366 4376
imp 4377 89
s 309
+ 4379 1
= 4380 3240
imp 4381 89
all 4382
imp 4383 89
+ 3245 309
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 89
imp 3236 4393
imp 4394 89
imp 4395 89
imp 232 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
= 2278 3276
imp 4405 89
all 4406
imp 4407 89
+ 3281 400
= 17 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 4416 89
imp 3272 4417
imp 4418 89
imp 4419 89
imp 232 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
= 330 3276
imp 4429 89
all 4430
imp 4431 89
+ 3281 112
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 3272 4441
imp 4442 89
imp 4443 89
imp 232 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
= 252 1
imp 4452 4453
imp 4428 4454
= 563 3428
imp 4456 89
all 4457
imp 4458 89
+ 3433 127
= 17 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
imp 3424 4468
imp 4469 89
imp 4470 89
imp 232 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 330 3428
imp 4480 89
all 4481
imp 4482 89
+ 3433 112
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
imp 4491 89
imp 3424 4492
imp 4493 89
imp 4494 89
imp 232 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 104
imp 4479 4504
all 4505
imp 510 1876
all 4507
all 4508
imp 4509 1523
imp 4510 89
imp 4511 89
imp 232 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4509 547
imp 4521 89
imp 4522 89
imp 232 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 104
imp 4520 4532
all 4533
all 4534
spec 1539 216 2738
spec 4535 400 4536
spec 4506 127 4537
spec 4455 309 4538
mp 4404 4539 2738
mp 3265 4540 2738
subst 4378 127 309 4541 2738
mp 3229 4365 4542
mp 3215 4543 2738
mp 3201 4544 2738
mp 3178 4545 2738
mp 1962 4546 2738
mp 3165 4547 2738
mp 3145 2738 2738
intro 4549
intro 4550
mp 3147 4548 4551
intro 4552
dne 4553
mp 3109 2738 2738
intro 4555
intro 4556
mp 3141 4554 4557
intro 4558
dne 4559
imp 3302 191
* 511 5
+ 4562 1
= 4563 0
imp 4564 89
imp 3311 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 3307 4570
imp 4571 89
imp 4561 4572
imp 4573 89
imp 4574 191
spec 2010 309 2738
spec 4575 5 4576
mp 3215 4577 2738
mp 393 4560 4578
subst 3101 2753 17 3107 4579
mp 3100 2738 4580
intro 4581
gen 4582
mp 3097 3099 4583
intro 4584
dne 4585
mp 3095 2738 4586
intro 4587
gen 4588
mp 3089 3094 4589
intro 4590
dne 4591
intro 4592
intro 4593
intro 4594
intro 4595
intro 4596
intro 4597
gen 4598
gen 4599
gen 4600
gen 4601
gen 4602
gen 4603
gen 4604
mp 3072 3074 4605
intro 4606
intro 4607
gen 4608
gen 4609
gen 4610
gen 4611
gen 4612
gen 4613
mp 2737 3038 4614
intro 4615
imp 292 2727
all 4617
all 4618
= 7 6
imp 4620 89
all 4621
imp 4622 89
= 7 168
imp 4624 89
all 4625
imp 4626 89
imp 4627 2727
spec 4618 193 2738
spec 4628 1 4629
spec 92 193 2738
mp 4623 4630 4631
gen 4632
intro 4633
all 4628
imp 4618 4635
all 4636
= 7 0
imp 4638 89
all 4639
imp 4640 89
imp 4641 2727
all 4642
ind 4618
spec 181 1 2738
imp 97 186
imp 236 4646
= 330 5
imp 4648 89
all 4649
imp 4650 89
imp 108 4651
imp 1742 4652
all 4653
spec 125 193 2738
spec 4654 0 4655
spec 4647 1 4656
mp 4641 4657 2738
spec 97 1 2738
mp 97 4658 4659
mp 180 4645 4660
intro 4661
dne 4662
intro 4663
gen 4664
mp 4643 4644 4665
imp 1478 191
+ 2661 1
= 4668 112
imp 4669 89
imp 1487 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 1483 4675
imp 4676 89
imp 4667 4677
imp 4678 89
imp 4679 89
all 4680
= 1343 127
imp 4682 89
imp 1000 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 387 4688
imp 4689 89
imp 394 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
spec 1385 5 2738
spec 4695 216 4696
= 112 17
= 1 127
imp 1478 4699
= 1489 252
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 1487 4705
imp 4706 89
imp 1483 4707
imp 4708 89
imp 4700 4709
imp 4710 89
imp 4711 89
all 4712
= 1 252
imp 393 4714
= 1408 395
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 292 4720
imp 4721 89
imp 387 4722
imp 4723 89
imp 4715 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
spec 1423 112 2738
spec 4729 216 4730
= 127 112
= 252 127
* 216 112
+ 4734 5
* 216 127
+ 4736 17
= 4737 1
* 216 17
+ 4739 1
imp 1478 505
+ 4734 1
= 4742 252
imp 4743 89
imp 1487 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 1483 4749
imp 4750 89
imp 4741 4751
imp 4752 89
imp 1478 1667
+ 4736 1
= 4755 395
imp 4756 89
imp 1487 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 1483 4762
imp 4763 89
imp 4754 4764
imp 4765 89
imp 1478 4714
= 1489 395
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 1487 4772
imp 4773 89
imp 1483 4774
imp 4775 89
imp 4767 4776
imp 4777 89
imp 4778 4743
imp 4766 4779
imp 1478 393
= 4740 309
imp 4782 89
imp 1487 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 1483 4788
imp 4789 89
imp 4781 4790
imp 4791 89
= 1 395
imp 1478 4793
= 1489 309
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 1487 4799
imp 4800 89
imp 1483 4801
imp 4802 89
imp 4794 4803
imp 4804 89
= 4668 395
imp 4805 4806
imp 4792 4807
all 4808
imp 505 3366
= 1389 400
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 1000 4815
imp 4816 89
imp 499 4817
imp 4818 89
imp 4810 4819
imp 4820 89
= 1343 309
imp 4821 4822
imp 2631 4823
all 4824
all 4825
spec 1783 127 2738
spec 4826 216 4827
spec 4809 17 4828
spec 4780 1 4829
mp 4753 4830 2738
mp 4711 4831 2738
= 2127 4735
= 2313 2154
imp 4834 89
imp 2311 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 2307 4840
imp 4841 89
imp 2303 4842
imp 4843 89
= 1361 1669
imp 4845 89
imp 1360 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 499 4851
imp 4852 89
imp 506 4853
imp 4854 89
imp 4855 2560
imp 2620 4856
imp 2523 4857
imp 4844 4858
imp 2596 4859
all 4860
all 4861
all 4862
all 4863
all 4864
all 4865
all 4866
= 2313 2012
imp 4868 89
imp 2311 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 2307 4874
imp 4875 89
imp 2303 4876
imp 4877 89
imp 4878 2634
imp 2596 4879
all 4880
all 4881
all 4882
all 4883
all 4884
all 4885
all 4886
= 127 1
imp 4887 4888
= 563 395
imp 4890 89
all 4891
imp 4892 89
imp 2311 2727
spec 4894 112 2738
all 4757
imp 4896 89
= 563 4736
imp 4898 89
all 4899
imp 4900 89
* 216 252
= 1717 4902
imp 4903 89
all 4904
imp 4905 89
+ 4902 1
= 4907 5
imp 4908 89
all 4909
imp 4910 89
= 1717 5
imp 4912 89
all 4913
imp 4914 89
imp 4911 4915
imp 4906 4916
= 2332 17
imp 4918 89
all 4919
imp 4920 89
= 2332 5
imp 4922 89
all 4923
imp 4924 89
imp 108 4925
imp 4921 4926
all 4927
spec 125 329 2738
spec 4928 4734 4929
spec 4917 252 4930
* 51 127
s 4932
+ 4933 1
= 4934 4736
imp 4935 89
all 4936
imp 4937 89
= 563 4933
imp 4939 89
all 4940
imp 4941 89
* 51 252
s 4943
= 1717 4944
imp 4945 89
all 4946
imp 4947 89
+ 4944 1
= 4949 5
imp 4950 89
all 4951
imp 4952 89
imp 4953 4915
imp 4948 4954
* 51 112
s 4956
spec 4928 4957 4929
spec 4955 4734 4958
= 329 4957
= 420 1
imp 4961 4915
spec 110 329 2738
spec 4962 4957 4963
+ 51 112
= 1 4933
= 4933 1
+ 112 51
+ 1 127
= 128 4969
spec 15 112 2738
spec 4970 51 4971
+ 127 51
= 1 4973
= 4973 1
+ 112 0
s 4976
+ 127 0
s 4978
= 4979 193
add0 112
law 4981
refl 4977
law 4983
subst 4980 4976 112 4982 4984
addS 112 0
law 4986
subst 4975 4977 329 4985 4987
refl 4968
law 4989
subst 4974 4968 329 4988 4990
= 4933 193
spec 56 112 2738
refl 4957
law 4994
subst 4992 4956 112 4993 4995
subst 4967 329 4968 4991 4996
subst 4967 4968 4965 4972 4997
subst 4966 4957 4965 4998 4995
subst 4961 4968 4965 4972 4991
subst 4961 4965 4957 4999 5000
mp 4960 4964 5001
mp 4942 4959 5002
= 4755 4736
imp 5004 89
all 5005
imp 5006 89
= 4949 4902
imp 5008 89
all 5009
imp 5010 89
imp 4911 4953
imp 5011 5012
* 51 395
s 5014
+ 5015 1
= 5016 17
imp 5017 89
all 5018
imp 5019 89
= 5016 5
imp 5021 89
all 5022
imp 5023 89
imp 108 5024
imp 5020 5025
all 5026
spec 125 4957 2738
spec 5027 4734 5028
spec 5013 4734 5029
= 128 127
imp 5031 89
all 5032
imp 5033 89
= 1661 5
imp 5035 89
all 5036
imp 5037 89
= 4949 2661
imp 5039 89
all 5040
imp 5041 89
imp 5038 5042
imp 1647 5043
imp 1860 5044
* 51 17
s 5046
+ 5047 1
= 5048 2661
imp 5049 89
all 5050
imp 5051 89
imp 108 5052
imp 387 5053
imp 1860 5054
all 5055
= 5048 148
imp 5057 89
all 5058
imp 5059 89
imp 108 5060
imp 387 5061
imp 383 5062
all 5063
all 5064
spec 852 51 2738
spec 5065 216 5066
spec 5056 112 5067
spec 5045 112 5068
spec 92 216 2738
mp 1860 5069 5070
= 0 112
imp 5072 89
= 2 127
imp 5074 89
all 5075
imp 5076 89
imp 2723 89
imp 5078 308
imp 97 5079
spec 210 0 2738
spec 5080 112 5081
spec 97 112 2738
mp 5077 5082 5083
refl 0
law 5085
subst 191 0 112 2738 5086
mp 1667 2738 5087
intro 5088
mp 5073 5084 5089
mp 945 5071 5090
spec 92 112 2738
mp 5034 5091 5092
mp 4938 5030 5093
= 4734 4734
= 4736 1
imp 5096 4911
spec 110 4734 2738
spec 5097 4734 5098
refl 4734
law 5100
mp 5095 5099 5101
mp 5007 5094 5102
mp 4938 5003 5103
mp 4901 4931 5104
= 4668 309
imp 5106 89
imp 1487 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 1483 5112
imp 5113 89
imp 4667 5114
imp 5115 89
all 5107
imp 5117 89
imp 5116 5118
= 1343 400
imp 5120 89
imp 1000 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 387 5126
imp 5127 89
imp 394 5128
imp 5129 89
all 5121
imp 5131 89
imp 5130 5132
all 5133
spec 1789 252 2738
spec 5134 216 5135
spec 5119 112 5136
mp 4766 5137 2738
mp 4897 5105 5138
mp 4893 2738 5139
intro 5140
refl 112
law 5142
subst 4699 112 0 2738 5143
= 0 252
imp 5145 89
= 2 395
imp 5147 89
all 5148
imp 5149 89
spec 5080 252 5081
spec 97 252 2738
mp 5150 5151 5152
subst 191 0 252 2738 5086
mp 2051 2738 5154
intro 5155
mp 5146 5153 5156
subst 2311 0 112 5144 5157
mp 4893 2738 5158
intro 5159
mp 3110 5141 5160
intro 5161
dne 5162
mp 4893 4895 5163
spec 4889 17 5164
+ 51 2154
= 169 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 1876
all 5171
all 5172
+ 51 511
s 5174
* 5175 5
s 5176
= 2278 5177
imp 5178 89
all 5179
imp 5180 89
* 1 5177
+ 5182 400
= 17 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5181 5188
imp 5189 89
imp 5190 89
imp 5173 5191
imp 5192 89
imp 5193 89
imp 232 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
= 1717 5177
imp 5203 89
all 5204
imp 5205 89
+ 5182 252
= 17 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 89
imp 5173 5215
imp 5216 89
imp 5217 89
imp 232 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 2561
imp 2523 5227
imp 2505 5228
imp 5202 5229
all 5230
all 5231
all 5232
all 5233
all 5234
all 5235
all 5236
imp 2657 1876
all 5238
all 5239
s 216
+ 5241 1
= 5242 2662
imp 5243 89
all 5244
imp 5245 89
+ 2667 216
= 17 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5254 89
imp 5240 5255
imp 5256 89
imp 5257 89
imp 232 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 1478 2074
= 4907 309
imp 5268 89
imp 1487 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 1483 5274
imp 5275 89
imp 5267 5276
imp 5277 89
imp 4806 89
imp 1487 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 1483 5284
imp 5285 89
imp 4667 5286
imp 5287 89
= 2313 2756
imp 5289 89
imp 2311 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 2307 5295
imp 5296 89
imp 2303 5297
imp 5298 89
= 1361 2160
imp 5300 89
imp 1360 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 499 5306
imp 5307 89
imp 506 5308
imp 5309 89
imp 5310 2560
imp 5226 5311
imp 2523 5312
imp 5299 5313
imp 5202 5314
all 5315
all 5316
all 5317
all 5318
all 5319
all 5320
all 5321
imp 5322 4887
imp 5288 5323
imp 5278 5324
imp 5266 5325
= 4740 400
imp 5327 89
imp 1487 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 1483 5333
imp 5334 89
imp 4781 5335
imp 5336 89
= 2313 2457
imp 5338 89
imp 2311 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 2307 5344
imp 5345 89
imp 2303 5346
imp 5347 89
= 1361 2756
imp 5349 89
imp 1360 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 499 5355
imp 5356 89
imp 506 5357
imp 5358 89
imp 5359 2560
imp 5226 5360
imp 2523 5361
imp 5348 5362
imp 5202 5363
all 5364
all 5365
all 5366
all 5367
all 5368
all 5369
all 5370
imp 5371 2643
imp 5116 5372
imp 5337 5373
imp 5266 5374
all 5375
= 1717 2662
imp 5377 89
all 5378
imp 5379 89
+ 2667 252
= 17 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5380 5386
imp 5387 89
imp 5388 89
imp 5240 5389
imp 5390 89
imp 5391 89
imp 232 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
= 1813 400
imp 5401 89
imp 1360 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 499 5407
imp 5408 89
imp 1982 5409
imp 5410 89
= 2313 2866
imp 5412 89
imp 2311 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 2307 5418
imp 5419 89
imp 2303 5420
imp 5421 89
= 1361 2457
imp 5423 89
imp 1360 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 499 5429
imp 5430 89
imp 506 5431
imp 5432 89
imp 5433 2560
imp 5226 5434
imp 2523 5435
imp 5422 5436
imp 5202 5437
all 5438
all 5439
all 5440
all 5441
all 5442
all 5443
all 5444
imp 5445 2643
imp 5411 5446
imp 3060 5447
imp 5400 5448
all 5449
all 5450
= 1813 511
imp 5452 89
imp 1360 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 499 5458
imp 5459 89
imp 1982 5460
imp 5461 89
= 2313 2915
imp 5463 89
imp 2311 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 2307 5469
imp 5470 89
imp 2303 5471
imp 5472 89
= 1361 2866
imp 5474 89
imp 1360 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 499 5480
imp 5481 89
imp 506 5482
imp 5483 89
imp 5484 2560
imp 2547 5485
imp 2523 5486
imp 5473 5487
imp 2494 5488
all 5489
all 5490
all 5491
all 5492
all 5493
all 5494
all 5495
imp 5496 2643
imp 5462 5497
imp 4855 5498
imp 1938 5499
all 5500
all 5501
all 5502
= 1361 2154
imp 5504 89
imp 1360 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 499 5510
imp 5511 89
imp 506 5512
imp 5513 89
= 2313 2955
imp 5515 89
imp 2311 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 2307 5521
imp 5522 89
imp 2303 5523
imp 5524 89
imp 5525 2563
imp 2494 5526
all 5527
all 5528
all 5529
all 5530
all 5531
all 5532
all 5533
imp 5534 2643
imp 2456 5535
imp 5514 5536
imp 1938 5537
all 5538
all 5539
all 5540
all 5541
spec 2652 252 2738
spec 5542 127 5543
spec 5503 51 5544
spec 5451 216 5545
spec 5376 112 5546
spec 5326 17 5547
spec 2687 216 2738
mp 5266 5548 5549
mp 4766 5550 2738
mp 4753 5551 2738
imp 2620 5311
imp 2523 5553
imp 5299 5554
imp 2596 5555
all 5556
all 5557
all 5558
all 5559
all 5560
all 5561
spec 5562 304 2738
gen 5563
mp 5237 5552 5564
mp 4867 5165 5565
subst 4699 112 17 5566 5143
= 4742 4735
= 51 0
imp 5569 2074
= 304 51
imp 5571 89
all 5572
imp 5573 89
= 7 51
imp 5575 89
all 5576
imp 5577 89
+ 4943 1
= 5579 252
imp 5580 89
imp 5578 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5574 5586
imp 5587 89
imp 5570 5588
imp 5589 89
imp 236 1876
all 5591
all 5592
imp 5593 276
imp 5594 89
imp 5595 89
imp 232 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5569 2051
+ 5014 1
= 5606 395
imp 5607 89
imp 5578 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5574 5613
imp 5614 89
imp 5605 5615
imp 5616 89
imp 5569 2050
* 51 309
+ 5619 1
= 5620 309
imp 5621 89
imp 5578 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5574 5627
imp 5628 89
imp 5618 5629
imp 5630 89
imp 4778 1446
imp 5617 5632
imp 5604 5633
imp 3685 5634
imp 5631 5635
imp 5604 5636
imp 5569 3179
* 51 400
+ 5639 1
= 5640 400
imp 5641 89
imp 5578 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5574 5647
imp 5648 89
imp 5638 5649
imp 5650 89
= 112 309
imp 1478 5652
= 2512 400
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 2511 5658
imp 5659 89
imp 1483 5660
imp 5661 89
imp 5653 5662
imp 5663 89
imp 5569 393
+ 5046 1
= 5666 309
imp 5667 89
imp 5578 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5574 5673
imp 5674 89
imp 5665 5675
imp 5676 89
imp 5677 2560
imp 5604 5678
imp 5664 5679
imp 5651 5680
imp 5604 5681
all 5682
imp 5569 3302
* 51 511
+ 5685 1
= 5686 511
imp 5687 89
imp 5578 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5574 5693
imp 5694 89
imp 5684 5695
imp 5696 89
= 127 400
imp 1478 5698
= 3511 511
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 3510 5704
imp 5705 89
imp 1483 5706
imp 5707 89
imp 5699 5708
imp 5709 89
= 1717 219
imp 5711 89
all 5712
imp 5713 89
+ 224 252
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5722 89
imp 5593 5723
imp 5724 89
imp 5725 89
imp 232 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 1962 4888
imp 2631 5735
imp 5734 5736
imp 5710 5737
imp 5697 5738
imp 5604 5739
all 5740
all 5741
imp 5569 3454
* 51 1669
+ 5744 1
= 5745 1669
imp 5746 89
imp 5578 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5574 5752
imp 5753 89
imp 5743 5754
imp 5755 89
= 112 511
imp 1478 5757
= 2512 1669
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 2511 5763
imp 5764 89
imp 1483 5765
imp 5766 89
imp 5758 5767
imp 5768 89
imp 5734 3061
imp 5769 5770
imp 5756 5771
imp 5604 5772
all 5773
all 5774
all 5775
= 5579 2154
imp 5777 89
imp 5578 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5574 5783
imp 5784 89
imp 5570 5785
imp 5786 89
imp 5734 4856
imp 2523 5788
imp 5787 5789
imp 5604 5790
all 5791
all 5792
all 5793
all 5794
= 2278 219
imp 5796 89
all 5797
imp 5798 89
+ 224 400
= 17 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5799 5805
imp 5806 89
imp 5807 89
imp 5593 5808
imp 5809 89
imp 5810 89
imp 232 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5514 2560
imp 5734 5820
imp 2523 5821
imp 4878 5822
imp 5819 5823
all 5824
all 5825
all 5826
all 5827
all 5828
imp 2620 2561
imp 2523 5830
imp 2505 5831
imp 2596 5832
all 5833
all 5834
all 5835
all 5836
all 5837
all 5838
spec 5839 0 2738
spec 5829 51 5840
spec 5795 252 5841
spec 5776 5 5842
spec 5742 51 5843
spec 5683 127 5844
spec 5637 1 5845
spec 287 216 2738
mp 5604 5846 5847
+ 4943 0
= 5849 252
imp 5850 89
imp 5574 5851
imp 5852 89
imp 5610 5631
+ 218 1
= 5855 309
imp 5856 89
imp 5578 5857
imp 5858 89
= 5666 400
imp 5860 89
imp 5578 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5574 5866
imp 5867 89
imp 5665 5868
imp 5869 89
imp 5859 5870
all 5871
imp 5123 3060
all 5873
all 5874
spec 1376 252 2738
spec 5875 51 5876
spec 5872 252 5877
spec 5854 0 5878
spec 483 0 2738
mp 5574 2738 5880
+ 5014 0
= 5882 1
+ 252 0
add0 252
law 5885
+ 1 0
= 5882 5887
spec 56 252 2738
refl 5849
law 5890
subst 5888 4943 252 5889 5891
subst 5883 5884 252 5886 5892
mp 5850 5881 5893
intro 5894
mp 5853 5879 5895
mp 5617 5848 5896
mp 3848 5897 2738
mp 5604 5898 5847
+ 4932 0
= 5900 127
imp 5901 89
imp 5574 5902
imp 5903 89
imp 5583 5617
= 5855 395
imp 5906 89
imp 5578 5907
imp 5908 89
imp 5909 5677
all 5910
imp 4822 89
imp 1000 5912
imp 5913 89
imp 5914 2631
all 5915
all 5916
spec 1376 127 2738
spec 5917 51 5918
spec 5911 127 5919
spec 5905 0 5920
= 5849 1
add0 127
law 5923
= 5849 5887
spec 56 127 2738
refl 5900
law 5927
subst 5925 4932 127 5926 5928
subst 5922 4978 127 5924 5929
mp 5901 5881 5930
intro 5931
mp 5904 5921 5932
mp 5590 5899 5933
mp 4711 5934 2738
refl 5
law 5936
subst 1406 5 1 5935 5937
refl 4740
law 5939
subst 5568 1 5 5938 5940
subst 4833 17 112 5567 5941
subst 4738 4740 127 4832 5942
= 1 4737
imp 4805 4756
imp 5278 5945
imp 3378 5106
imp 5337 5947
all 5948
imp 505 3535
= 1389 511
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 1000 5955
imp 5956 89
imp 499 5957
imp 5958 89
imp 5950 5959
imp 5960 89
imp 5961 5120
imp 3060 5962
all 5963
all 5964
spec 1783 252 2738
spec 5965 216 5966
spec 5949 112 5967
spec 5946 5 5968
mp 4766 5969 2738
mp 3848 5970 2738
refl 4735
law 5972
subst 5944 4735 252 5971 5973
subst 3101 4735 127 5943 5974
mp 4733 2738 5975
intro 5976
gen 5977
mp 4713 4731 5978
intro 5979
dne 5980
mp 4732 2738 5981
intro 5982
gen 5983
mp 4713 4731 5984
intro 5985
dne 5986
mp 4698 2738 5987
intro 5988
gen 5989
mp 4681 4697 5990
intro 5991
dne 5992
mp 37 2738 5993
intro 5994
gen 5995
mp 4681 4697 5996
intro 5997
dne 5998
mp 104 2738 5999
intro 6000
spec 2724 1 2738
subst 3072 5 0 2738 2738
mp 2722 6002 6003
subst 1446 0 1 6004 2738
mp 104 2738 6005
intro 6006
mp 1851 6001 6007
intro 6008
dne 6009
intro 6010
gen 6011
intro 6012
imp 1360 2727
spec 6014 1 2738
imp 121 186
imp 1201 6016
spec 4654 5 4655
spec 6017 17 6018
mp 292 6019 2738
= 330 6
imp 6021 89
all 6022
imp 6023 89
imp 6024 121
spec 896 5 2738
spec 6025 17 6026
mp 615 6027 2738
mp 956 6020 6028
mp 1000 6015 6029
intro 6030
gen 6031
mp 4618 6013 6032
intro 6033
gen 6034
intro 6035
gen 6036
mp 4637 4666 6037
mp 4619 4634 6038
mp 2728 4616 6039
intro 6040
spec 1980 1 2738
= 169 511
imp 6043 89
all 6044
imp 6045 89
imp 6046 1876
all 6047
all 6048
* 4379 5
s 6050
= 330 6051
imp 6052 89
all 6053
imp 6054 89
* 1 6051
+ 6056 112
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6055 6062
imp 6063 89
imp 6064 89
imp 6049 6065
imp 6066 89
imp 6067 89
imp 232 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 1890 89
all 6079
imp 6080 89
spec 1341 216 2738
spec 6081 112 6082
spec 3092 1 3093
= 1489 0
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 1487 6089
imp 6090 89
imp 1483 6091
imp 6092 89
imp 4667 6093
imp 6094 89
imp 6095 191
spec 2701 216 2738
spec 6096 1 6097
imp 1478 104
= 2127 5
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 2126 6104
imp 6105 89
imp 1483 6106
imp 6107 89
imp 6099 6108
imp 6109 89
= 1361 0
imp 6111 89
imp 1360 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 499 6117
imp 6118 89
imp 506 6119
imp 6120 89
= 1440 0
imp 6122 89
imp 1438 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 945 6128
imp 6129 89
imp 2213 6130
imp 6131 89
imp 6132 191
spec 2010 17 2738
spec 6133 5 6134
mp 6121 6135 2738
subst 6110 5 0 6136 2738
mp 6095 6098 6137
= 2332 2024
imp 6139 89
all 6140
imp 6141 89
+ 2029 395
= 17 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 89
imp 2019 6151
imp 6152 89
imp 6153 89
imp 232 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
= 2360 0
imp 6163 89
imp 1438 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 945 6169
imp 6170 89
imp 1668 6171
imp 6172 89
= 2062 511
imp 6174 89
imp 2060 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 2056 6180
imp 6181 89
imp 2052 6182
imp 6183 89
imp 4778 104
imp 6184 6185
imp 2049 6186
imp 3365 6187
imp 6173 6188
imp 6162 6189
imp 2074 1667
= 7 395
imp 6192 89
all 6193
imp 6194 89
+ 2250 1
= 6196 0
imp 6197 89
imp 6195 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 1647 6203
imp 6204 89
imp 6191 6205
imp 6206 89
= 3204 1669
imp 6208 89
imp 3188 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 3184 6214
imp 6215 89
imp 3202 6216
imp 6217 89
imp 1962 1446
imp 6218 6219
imp 3265 6220
imp 3178 6221
imp 6207 6222
imp 4404 6223
all 6224
= 1717 3276
imp 6226 89
all 6227
imp 6228 89
+ 3281 252
= 17 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6229 6235
imp 6236 89
imp 6237 89
imp 3272 6238
imp 6239 89
imp 6240 89
imp 232 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 5820
imp 2523 6250
imp 2713 6251
imp 4428 6252
all 6253
all 6254
= 2021 3428
imp 6256 89
all 6257
imp 6258 89
+ 3433 511
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6259 6265
imp 6266 89
imp 6267 89
imp 3424 6268
imp 6269 89
imp 6270 89
imp 232 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
= 2062 0
imp 6280 89
imp 2060 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 2056 6286
imp 6287 89
imp 2052 6288
imp 6289 89
= 112 252
imp 1478 6291
= 2512 395
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 2511 6297
imp 6298 89
imp 1483 6299
imp 6300 89
imp 6292 6301
imp 6302 89
= 1717 3428
imp 6304 89
all 6305
imp 6306 89
+ 3433 252
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
imp 6315 89
imp 3424 6316
imp 6317 89
imp 6318 89
imp 232 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 2561
imp 6303 6328
imp 6290 6329
imp 6279 6330
all 6331
all 6332
all 6333
= 3237 3596
imp 6335 89
all 6336
imp 6337 89
+ 3601 1669
= 17 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6338 6344
imp 6345 89
imp 6346 89
imp 3592 6347
imp 6348 89
imp 6349 89
imp 232 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 3179 2074
* 400 252
+ 6360 1
= 6361 0
imp 6362 89
imp 3188 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 3184 6368
imp 6369 89
imp 6359 6370
imp 6371 89
= 1717 3596
imp 6373 89
all 6374
imp 6375 89
+ 3601 252
= 17 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6376 6382
imp 6383 89
imp 6384 89
imp 3592 6385
imp 6386 89
imp 6387 89
imp 232 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 5311
imp 2523 6397
imp 6372 6398
imp 6358 6399
all 6400
all 6401
all 6402
all 6403
= 2278 3746
imp 6405 89
all 6406
imp 6407 89
+ 3751 400
= 17 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 89
imp 3742 6417
imp 6418 89
imp 6419 89
imp 232 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
= 1717 3746
imp 6429 89
all 6430
imp 6431 89
+ 3751 252
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 3742 6441
imp 6442 89
imp 6443 89
imp 232 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 5360
imp 2523 6453
imp 2713 6454
imp 6428 6455
all 6456
all 6457
all 6458
all 6459
all 6460
imp 2620 5434
imp 2523 6462
imp 2713 6463
imp 2596 6464
all 6465
all 6466
all 6467
all 6468
all 6469
all 6470
spec 6471 395 2738
spec 6461 17 6472
spec 6404 5 6473
spec 6334 1 6474
spec 6255 252 6475
spec 6225 127 6476
spec 6190 112 6477
mp 2620 6478 2738
mp 6121 6479 2738
mp 1962 6480 2738
mp 2596 6481 2738
mp 3049 6482 2738
mp 2523 6483 2738
refl 1
law 6485
subst 1950 1 112 6484 6486
subst 4888 1 0 6138 6487
mp 1667 2738 6488
intro 6489
gen 6490
mp 3097 3099 6491
intro 6492
dne 6493
mp 505 2738 6494
intro 6495
gen 6496
mp 3091 6084 6497
intro 6498
dne 6499
mp 393 2738 6500
intro 6501
gen 6502
mp 6078 6083 6503
intro 6504
dne 6505
intro 6506
intro 6507
intro 6508
gen 6509
gen 6510
gen 6511
gen 6512
mp 1979 6042 6513
subst 1950 1 0 6514 6486
intro 6515
gen 6516
mp 2725 6041 6517
intro 6518
imp 393 297
+ 70 0
= 6521 0
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 387 6526
imp 6527 89
imp 387 6528
imp 6529 89
imp 6520 6530
imp 6531 89
= 1460 0
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 1201 6537
imp 6538 89
imp 499 6539
imp 6540 89
imp 506 6541
imp 6542 89
= 1389 0
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 1000 6548
imp 6549 89
imp 499 6550
imp 6551 89
imp 1982 6552
imp 6553 89
imp 6554 104
imp 6543 6555
= 169 127
imp 6557 89
all 6558
imp 6559 89
* 127 1
+ 6561 17
= 6562 0
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
imp 945 6569
imp 6570 89
imp 2221 6571
imp 6572 89
+ 6561 5
= 6574 0
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 1360 6579
imp 6580 89
imp 945 6581
imp 6582 89
imp 2213 6583
imp 6584 89
imp 6585 104
imp 6573 6586
all 6587
all 6556
all 6589
spec 1476 0 2738
spec 6590 5 6591
spec 6588 1 6592
spec 6556 0 6593
mp 2699 6594 2738
intro 5086
mp 6520 2738 6596
mp 387 2738 2738
* 5 0
+ 6599 0
= 6600 0
spec 6523 0 2738
* 17 0
+ 6603 0
= 6604 1
+ 0 0
add0 0
law 6607
= 6604 5887
mul0 5
law 6610
refl 6600
law 6612
subst 6609 6599 0 6611 6613
subst 6605 6606 0 6608 6614
mp 6601 6602 6615
intro 6616
mp 6525 6598 6617
intro 6618
intro 6619
mp 6529 6597 6620
intro 6621
mp 6532 6595 6622
intro 6623
gen 6624
gen 6625
mp 2702 6519 6626
intro 6627
imp 2657 706
all 6629
all 6630
imp 6631 2676
imp 6632 89
imp 6633 89
imp 232 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
spec 56 1 2738
* 112 127
s 6644
+ 6645 1
= 6646 2662
imp 6647 89
all 6648
imp 6649 89
+ 2667 6644
= 17 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
imp 6658 89
imp 6631 6659
imp 6660 89
imp 6661 89
imp 232 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 720 6670
spec 1248 1 2738
spec 1247 0 6672
spec 6671 51 6673
spec 287 1 2738
mp 287 6674 6675
subst 6642 55 1 6643 6676
gen 6677
mp 2688 6628 6678
intro 6679
+ 2866 2012
= 169 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 1876
all 6686
all 6687
+ 2756 1669
s 6689
* 6690 5
s 6691
= 330 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 112
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
imp 6705 89
imp 6688 6706
imp 6707 89
imp 6708 89
imp 232 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
+ 1669 395
spec 6081 6720 6082
= 1343 2457
imp 6722 89
imp 1000 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 387 6728
imp 6729 89
imp 394 6730
imp 6731 89
imp 6732 89
all 6733
= 1343 2866
imp 6735 89
imp 1000 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 387 6741
imp 6742 89
imp 394 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
spec 1385 2160 2738
spec 6748 1 6749
= 395 112
+ 4000 2457
= 169 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 1876
all 6757
all 6758
+ 2915 2160
s 6760
* 6761 5
s 6762
= 330 6763
imp 6764 89
all 6765
imp 6766 89
* 1 6763
+ 6768 112
= 17 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6767 6774
imp 6775 89
imp 6776 89
imp 6759 6777
imp 6778 89
imp 6779 89
imp 232 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
spec 6081 2466 6082
= 309 127
= 1343 2915
imp 6793 89
imp 1000 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 387 6799
imp 6800 89
imp 394 6801
imp 6802 89
imp 6803 89
all 6804
= 1343 2955
imp 6806 89
imp 1000 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 387 6812
imp 6813 89
imp 394 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
spec 1385 2457 2738
spec 6819 1 6820
= 400 252
= 511 395
= 1669 1
= 395 5
imp 1478 6825
= 4380 216
imp 6827 89
all 6828
imp 6829 89
+ 1488 309
= 6831 17
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 1483 6838
imp 6839 89
imp 6826 6840
imp 6841 89
= 309 17
imp 1478 6843
= 2278 216
imp 6845 89
all 6846
imp 6847 89
+ 1488 400
= 6849 112
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6848 6854
imp 6855 89
imp 1483 6856
imp 6857 89
imp 6844 6858
imp 6859 89
imp 1478 1406
= 1489 112
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 1487 6866
imp 6867 89
imp 1483 6868
imp 6869 89
imp 6861 6870
imp 6871 89
= 309 1
imp 6872 6873
imp 6860 6874
imp 2150 104
imp 3534 6876
all 6877
imp 505 2121
= 1460 252
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 1201 6884
imp 6885 89
imp 499 6886
imp 6887 89
imp 6879 6888
imp 6889 89
imp 505 4699
= 1389 252
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 1000 6896
imp 6897 89
imp 499 6898
imp 6899 89
imp 6891 6900
imp 6901 89
imp 6902 104
imp 6890 6903
all 6904
all 6905
spec 1476 5 2738
spec 6906 216 6907
spec 6878 395 6908
spec 6875 1 6909
imp 1478 6873
= 6849 5
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6848 6916
imp 6917 89
imp 1483 6918
imp 6919 89
imp 6911 6920
imp 6921 89
= 1361 2955
imp 6923 89
imp 1360 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 499 6929
imp 6930 89
imp 506 6931
imp 6932 89
+ 4240 2915
= 169 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 1876
all 6939
all 6940
s 6752
* 6942 5
s 6943
= 1717 6944
imp 6945 89
all 6946
imp 6947 89
* 1 6944
+ 6949 252
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
imp 6957 89
imp 6941 6958
imp 6959 89
imp 6960 89
imp 232 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 3341 2756
imp 6970 89
imp 3311 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 3307 6976
imp 6977 89
imp 3339 6978
imp 6979 89
= 3273 3746
imp 6981 89
all 6982
imp 6983 89
+ 3751 2154
= 17 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
imp 6992 89
imp 3742 6993
imp 6994 89
imp 6995 89
imp 232 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
= 2457 0
imp 7005 4078
= 304 2866
imp 7007 89
all 7008
imp 7009 89
= 7 2915
imp 7011 89
all 7012
imp 7013 89
* 2866 2756
+ 7015 1
= 7016 2955
imp 7017 89
imp 7014 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7010 7023
imp 7024 89
imp 7006 7025
imp 7026 89
= 169 4240
imp 7028 89
all 7029
imp 7030 89
imp 7031 1876
all 7032
all 7033
+ 4184 1
s 4000
* 7036 5
s 7037
= 7035 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 2955
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
imp 7051 89
imp 7034 7052
imp 7053 89
imp 7054 89
imp 232 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
= 169 4312
imp 7064 89
all 7065
imp 7066 89
imp 7067 1876
all 7068
all 7069
+ 7036 1
s 4134
* 7072 5
s 7073
= 7071 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 4000
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 89
imp 7070 7088
imp 7089 89
imp 7090 89
imp 232 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 2866 0
= 2756 0
imp 7100 7101
= 304 2915
imp 7103 89
all 7104
imp 7105 89
= 7 2955
imp 7107 89
all 7108
imp 7109 89
* 2915 2457
+ 7111 1
= 7112 4000
imp 7113 89
imp 7110 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7106 7119
imp 7120 89
imp 7102 7121
imp 7122 89
= 3425 3903
imp 7124 89
all 7125
imp 7126 89
+ 3908 2012
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 3899 7136
imp 7137 89
imp 7138 89
imp 232 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
= 3493 2457
imp 7148 89
imp 3463 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 3459 7154
imp 7155 89
imp 3491 7156
imp 7157 89
+ 4312 2955
= 169 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 1876
all 7164
all 7165
+ 4134 2866
s 7167
* 7168 5
s 7169
= 2332 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 395
= 17 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
imp 7183 89
imp 7166 7184
imp 7185 89
imp 7186 89
imp 232 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
= 1440 4000
imp 7196 89
imp 1438 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 945 7202
imp 7203 89
imp 2213 7204
imp 7205 89
= 400 1
imp 7206 7207
imp 7195 7208
imp 7158 7209
imp 7147 7210
imp 7123 7211
imp 7099 7212
v n23
= 169 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 1876
all 7219
all 7220
+ 7072 1
s 4240
* 7223 5
s 7224
= 7222 7225
imp 7226 89
all 7227
imp 7228 89
* 1 7225
+ 7230 4134
= 17 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7229 7236
imp 7237 89
imp 7238 89
imp 7221 7239
imp 7240 89
imp 7241 89
imp 232 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
= 2915 0
imp 7251 7005
= 304 2955
imp 7253 89
all 7254
imp 7255 89
= 7 4000
imp 7257 89
all 7258
imp 7259 89
* 2955 2866
+ 7261 1
= 7262 4134
imp 7263 89
imp 7260 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7256 7269
imp 7270 89
imp 7252 7271
imp 7272 89
= 3593 4052
imp 7274 89
all 7275
imp 7276 89
+ 4057 2160
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 4048 7286
imp 7287 89
imp 7288 89
imp 232 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
= 3661 2866
imp 7298 89
imp 3631 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 3627 7304
imp 7305 89
imp 3659 7306
imp 7307 89
+ 7214 4000
= 169 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 1876
all 7314
all 7315
s 6934
* 7317 5
s 7318
= 563 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 127
= 17 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
imp 7332 89
imp 7316 7333
imp 7334 89
imp 7335 89
imp 232 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
= 1343 4134
imp 7345 89
imp 1000 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 387 7351
imp 7352 89
imp 394 7353
imp 7354 89
= 511 1
imp 7355 7356
imp 7344 7357
imp 7308 7358
imp 7297 7359
imp 7273 7360
imp 7250 7361
all 7362
v n24
= 169 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 1876
all 7369
all 7370
+ 7223 1
s 4312
* 7373 5
s 7374
= 7372 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 4240
= 17 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
imp 7388 89
imp 7371 7389
imp 7390 89
imp 7391 89
imp 232 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
= 2955 0
imp 7401 7100
= 304 4000
imp 7403 89
all 7404
imp 7405 89
= 7 4134
imp 7407 89
all 7408
imp 7409 89
* 4000 2915
+ 7411 1
= 7412 4240
imp 7413 89
imp 7410 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7406 7419
imp 7420 89
imp 7402 7421
imp 7422 89
= 3743 4186
imp 7424 89
all 7425
imp 7426 89
+ 4191 2756
= 17 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7427 7433
imp 7434 89
imp 7435 89
imp 4183 7436
imp 7437 89
imp 7438 89
imp 232 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 3772 505
* 2012 112
+ 7449 1
= 7450 2915
imp 7451 89
imp 3781 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 3777 7457
imp 7458 89
imp 7448 7459
imp 7460 89
+ 7364 4134
= 169 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 1876
all 7467
all 7468
s 7159
* 7470 5
s 7471
= 563 7472
imp 7473 89
all 7474
imp 7475 89
* 1 7472
+ 7477 127
= 17 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7476 7483
imp 7484 89
imp 7485 89
imp 7469 7486
imp 7487 89
imp 7488 89
imp 232 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
= 1343 4240
imp 7498 89
imp 1000 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 387 7504
imp 7505 89
imp 394 7506
imp 7507 89
imp 7508 1446
imp 7497 7509
imp 7461 7510
imp 7447 7511
imp 7423 7512
imp 7400 7513
all 7514
all 7515
v n25
= 169 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 1876
all 7522
all 7523
+ 7373 1
s 7214
* 7526 5
s 7527
= 7525 7528
imp 7529 89
all 7530
imp 7531 89
* 1 7528
+ 7533 4312
= 17 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7532 7539
imp 7540 89
imp 7541 89
imp 7524 7542
imp 7543 89
imp 7544 89
imp 232 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
= 4000 0
imp 7554 7251
= 304 4134
imp 7556 89
all 7557
imp 7558 89
= 7 4240
imp 7560 89
all 7561
imp 7562 89
* 4134 2955
+ 7564 1
= 7565 4312
imp 7566 89
imp 7563 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7559 7572
imp 7573 89
imp 7555 7574
imp 7575 89
= 2332 7038
imp 7577 89
all 7578
imp 7579 89
+ 7043 395
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 89
imp 7034 7589
imp 7590 89
imp 7591 89
imp 232 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
= 2360 2955
imp 7601 89
imp 1438 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 945 7607
imp 7608 89
imp 1668 7609
imp 7610 89
+ 7517 4240
= 169 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 1876
all 7617
all 7618
s 7309
* 7620 5
s 7621
= 563 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 127
= 17 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
imp 7635 89
imp 7619 7636
imp 7637 89
imp 7638 89
imp 232 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
= 1343 4312
imp 7648 89
imp 1000 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 387 7654
imp 7655 89
imp 394 7656
imp 7657 89
imp 7658 1446
imp 7647 7659
imp 7611 7660
imp 7600 7661
imp 7576 7662
imp 7553 7663
all 7664
all 7665
all 7666
v n26
= 169 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 1876
all 7673
all 7674
+ 7526 1
s 7364
* 7677 5
s 7678
= 7676 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 7214
= 17 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
imp 7692 89
imp 7675 7693
imp 7694 89
imp 7695 89
imp 232 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
= 4134 0
imp 7705 2074
= 304 4240
imp 7707 89
all 7708
imp 7709 89
= 7 4312
imp 7711 89
all 7712
imp 7713 89
* 4240 252
+ 7715 1
= 7716 7214
imp 7717 89
imp 7714 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7710 7723
imp 7724 89
imp 7706 7725
imp 7726 89
= 2332 7074
imp 7728 89
all 7729
imp 7730 89
+ 7079 395
= 17 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7731 7737
imp 7738 89
imp 7739 89
imp 7070 7740
imp 7741 89
imp 7742 89
imp 232 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
+ 7668 4312
= 169 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 1876
all 7757
all 7758
s 7462
* 7760 5
s 7761
= 563 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 127
= 17 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
imp 7775 89
imp 7759 7776
imp 7777 89
imp 7778 89
imp 232 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
= 1343 7214
imp 7788 89
imp 1000 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 387 7794
imp 7795 89
imp 394 7796
imp 7797 89
imp 7798 1446
imp 7787 7799
imp 2371 7800
imp 7751 7801
imp 7727 7802
imp 7704 7803
all 7804
all 7805
all 7806
all 7807
v n27
= 169 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 1876
all 7814
all 7815
s 7517
* 7817 5
s 7818
= 2278 7819
imp 7820 89
all 7821
imp 7822 89
* 1 7819
+ 7824 400
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
imp 7832 89
imp 7816 7833
imp 7834 89
imp 7835 89
imp 232 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
= 2313 7364
imp 7845 89
imp 2311 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 2307 7851
imp 7852 89
imp 2303 7853
imp 7854 89
= 2332 7225
imp 7856 89
all 7857
imp 7858 89
+ 7230 395
= 17 7860
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 7859 7865
imp 7866 89
imp 7867 89
imp 7221 7868
imp 7869 89
imp 7870 89
imp 232 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
+ 7809 7214
= 169 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 1876
all 7885
all 7886
s 7612
* 7888 5
s 7889
= 563 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 127
= 17 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
imp 7903 89
imp 7887 7904
imp 7905 89
imp 7906 89
imp 232 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
= 1343 7364
imp 7916 89
imp 1000 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 387 7922
imp 7923 89
imp 394 7924
imp 7925 89
imp 7926 1446
imp 7915 7927
imp 2371 7928
imp 7879 7929
imp 7855 7930
imp 7844 7931
all 7932
all 7933
all 7934
all 7935
all 7936
v n28
= 169 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 1876
all 7943
all 7944
s 7668
* 7946 5
s 7947
= 2278 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 400
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
imp 7961 89
imp 7945 7962
imp 7963 89
imp 7964 89
imp 232 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
= 2313 7517
imp 7974 89
imp 2311 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 2307 7980
imp 7981 89
imp 2303 7982
imp 7983 89
+ 7938 2154
= 169 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 1876
all 7990
all 7991
+ 7668 511
s 7993
* 7994 5
s 7995
= 563 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 127
= 17 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
imp 8009 89
imp 7992 8010
imp 8011 89
imp 8012 89
imp 232 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
= 1343 7517
imp 8022 89
imp 1000 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 387 8028
imp 8029 89
imp 394 8030
imp 8031 89
imp 8032 1446
imp 8021 8033
imp 2371 8034
imp 2359 8035
imp 7984 8036
imp 7973 8037
all 8038
all 8039
all 8040
all 8041
all 8042
all 8043
= 2313 7668
imp 8045 89
imp 2311 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 2307 8051
imp 8052 89
imp 2303 8053
imp 8054 89
= 1343 7668
imp 8056 89
imp 1000 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 387 8062
imp 8063 89
imp 394 8064
imp 8065 89
imp 8066 1446
imp 2408 8067
imp 2371 8068
imp 2359 8069
imp 8055 8070
imp 2302 8071
all 8072
all 8073
all 8074
all 8075
all 8076
all 8077
all 8078
spec 2433 2915 2738
spec 8079 2866 8080
spec 8044 2012 8081
spec 7937 2457 8082
spec 7808 2160 8083
spec 7667 400 8084
spec 7516 309 8085
spec 7363 17 8086
spec 7213 5 8087
mp 7063 8088 2738
mp 7027 8089 2738
mp 7004 8090 2738
mp 6980 8091 2738
mp 6969 8092 2738
mp 6933 8093 2738
subst 6922 309 5 8094 2738
mp 6842 6910 8095
mp 1962 8096 2738
refl 395
law 8098
subst 3366 395 1 8097 8099
= 2313 4000
imp 8101 89
imp 2311 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 2307 8107
imp 8108 89
imp 2303 8109
imp 8110 89
= 2278 6944
imp 8112 89
all 8113
imp 8114 89
+ 6949 400
= 17 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8115 8121
imp 8122 89
imp 8123 89
imp 6941 8124
imp 8125 89
imp 8126 89
imp 232 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
= 2021 7170
imp 8136 89
all 8137
imp 8138 89
+ 7175 511
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
imp 8147 89
imp 7166 8148
imp 8149 89
imp 8150 89
imp 232 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
= 2062 4134
imp 8160 89
imp 2060 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 2056 8166
imp 8167 89
imp 2052 8168
imp 8169 89
= 2360 4000
imp 8171 89
imp 1438 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 945 8177
imp 8178 89
imp 1668 8179
imp 8180 89
imp 6872 4888
imp 8181 8182
imp 7195 8183
imp 3522 8184
imp 8170 8185
imp 8159 8186
= 3237 7319
imp 8188 89
all 8189
imp 8190 89
+ 7324 1669
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 89
imp 7316 8200
imp 8201 89
imp 8202 89
imp 232 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
= 3190 4240
imp 8212 89
imp 3188 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 3184 8218
imp 8219 89
imp 3180 8220
imp 8221 89
= 4380 7319
imp 8223 89
all 8224
imp 8225 89
+ 7324 309
= 17 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8226 8232
imp 8233 89
imp 8234 89
imp 7316 8235
imp 8236 89
imp 8237 89
imp 232 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 2074 393
* 252 17
+ 8248 1
= 8249 4134
imp 8250 89
imp 6195 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 1647 8256
imp 8257 89
imp 8247 8258
imp 8259 89
imp 1962 4453
imp 8260 8261
imp 8246 8262
imp 3165 8263
imp 8222 8264
imp 8211 8265
all 8266
= 3273 7472
imp 8268 89
all 8269
imp 8270 89
+ 7477 2154
= 17 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
imp 8279 89
imp 7469 8280
imp 8281 89
imp 8282 89
imp 232 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 3341 4312
imp 8292 89
imp 3311 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 3307 8298
imp 8299 89
imp 3339 8300
imp 8301 89
= 395 309
imp 1478 8303
= 6831 400
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 6830 8309
imp 8310 89
imp 1483 8311
imp 8312 89
imp 8304 8313
imp 8314 89
= 1717 7472
imp 8316 89
all 8317
imp 8318 89
+ 7477 252
= 17 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8319 8325
imp 8326 89
imp 8327 89
imp 7469 8328
imp 8329 89
imp 8330 89
imp 232 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
= 1361 4240
imp 8340 89
imp 1360 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 499 8346
imp 8347 89
imp 506 8348
imp 8349 89
imp 1962 3101
imp 8350 8351
imp 8339 8352
imp 8315 8353
imp 8302 8354
imp 8291 8355
all 8356
all 8357
= 3425 7622
imp 8359 89
all 8360
imp 8361 89
+ 7627 2012
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 89
imp 7619 8371
imp 8372 89
imp 8373 89
imp 232 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
= 3493 7214
imp 8383 89
imp 3463 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 3459 8389
imp 8390 89
imp 3491 8391
imp 8392 89
= 112 400
imp 1478 8394
= 2512 511
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 2511 8400
imp 8401 89
imp 1483 8402
imp 8403 89
imp 8395 8404
imp 8405 89
= 1717 7622
imp 8407 89
all 8408
imp 8409 89
+ 7627 252
= 17 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8410 8416
imp 8417 89
imp 8418 89
imp 7619 8419
imp 8420 89
imp 8421 89
imp 232 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
= 1361 4312
imp 8431 89
imp 1360 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 499 8437
imp 8438 89
imp 506 8439
imp 8440 89
imp 8441 2560
imp 8430 8442
imp 8406 8443
imp 8393 8444
imp 8382 8445
all 8446
all 8447
all 8448
= 3593 7762
imp 8450 89
all 8451
imp 8452 89
+ 7767 2160
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8453 8459
imp 8460 89
imp 8461 89
imp 7759 8462
imp 8463 89
imp 8464 89
imp 232 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
= 3647 7364
imp 8474 89
imp 3631 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 3627 8480
imp 8481 89
imp 3645 8482
imp 8483 89
= 1717 7762
imp 8485 89
all 8486
imp 8487 89
+ 7767 252
= 17 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8488 8494
imp 8495 89
imp 8496 89
imp 7759 8497
imp 8498 89
imp 8499 89
imp 232 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
= 1361 7214
imp 8509 89
imp 1360 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 499 8515
imp 8516 89
imp 506 8517
imp 8518 89
imp 8519 2560
imp 8508 8520
imp 2523 8521
imp 8484 8522
imp 8473 8523
all 8524
all 8525
all 8526
all 8527
= 2278 7890
imp 8529 89
all 8530
imp 8531 89
+ 7895 400
= 17 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8532 8538
imp 8539 89
imp 8540 89
imp 7887 8541
imp 8542 89
imp 8543 89
imp 232 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
= 1717 7890
imp 8553 89
all 8554
imp 8555 89
+ 7895 252
= 17 8557
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 8556 8562
imp 8563 89
imp 8564 89
imp 7887 8565
imp 8566 89
imp 8567 89
imp 232 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
= 1361 7364
imp 8577 89
imp 1360 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 499 8583
imp 8584 89
imp 506 8585
imp 8586 89
imp 8587 2560
imp 8576 8588
imp 2523 8589
imp 7984 8590
imp 8552 8591
all 8592
all 8593
all 8594
all 8595
all 8596
= 2278 7996
imp 8598 89
all 8599
imp 8600 89
+ 8001 400
= 17 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8601 8607
imp 8608 89
imp 8609 89
imp 7992 8610
imp 8611 89
imp 8612 89
imp 232 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
= 1717 7996
imp 8622 89
all 8623
imp 8624 89
+ 8001 252
= 17 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
imp 8633 89
imp 7992 8634
imp 8635 89
imp 8636 89
imp 232 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
= 1361 7517
imp 8646 89
imp 1360 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 499 8652
imp 8653 89
imp 506 8654
imp 8655 89
imp 8656 2560
imp 8645 8657
imp 2523 8658
imp 8055 8659
imp 8621 8660
all 8661
all 8662
all 8663
all 8664
all 8665
all 8666
spec 8667 2012 2738
spec 8597 252 8668
spec 8528 127 8669
spec 8449 112 8670
spec 8358 17 8671
spec 8267 5 8672
spec 8187 1 8673
mp 8135 8674 2738
mp 8111 8675 2738
mp 2523 8676 2738
mp 6969 8677 2738
mp 6933 8678 2738
mp 1962 8679 2738
subst 4888 1 395 8100 8680
= 511 127
imp 1478 8682
= 3237 216
imp 8684 89
all 8685
imp 8686 89
+ 1488 1669
= 8688 252
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8687 8693
imp 8694 89
imp 1483 8695
imp 8696 89
imp 8683 8697
imp 8698 89
= 1669 252
imp 1478 8700
= 3273 216
imp 8702 89
all 8703
imp 8704 89
+ 1488 2154
= 8706 395
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8705 8711
imp 8712 89
imp 1483 8713
imp 8714 89
imp 8701 8715
imp 8716 89
imp 4778 6824
imp 8717 8718
= 5 395
imp 1478 8720
= 2127 309
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 2126 8726
imp 8727 89
imp 1483 8728
imp 8729 89
imp 8721 8730
imp 8731 89
imp 4805 104
imp 8732 8733
all 8734
= 5 309
imp 505 8736
= 1460 400
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 1201 8742
imp 8743 89
imp 499 8744
imp 8745 89
imp 8737 8746
imp 8747 89
imp 4821 104
imp 8748 8749
all 8750
all 8751
spec 1476 127 2738
spec 8752 216 8753
spec 8735 511 8754
spec 8719 112 8755
imp 1478 6824
= 8706 5
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8705 8762
imp 8763 89
imp 1483 8764
imp 8765 89
imp 8757 8766
imp 8767 89
imp 3772 3622
* 2012 2154
+ 8770 1
= 8771 2457
imp 8772 89
imp 3781 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 3777 8778
imp 8779 89
imp 8769 8780
imp 8781 89
imp 7005 7101
* 2866 2457
+ 8784 1
= 8785 4000
imp 8786 89
imp 7014 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 7010 8792
imp 8793 89
imp 8783 8794
imp 8795 89
imp 7100 7005
* 2915 2866
+ 8798 1
= 8799 4134
imp 8800 89
imp 7110 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 7106 8806
imp 8807 89
imp 8797 8808
imp 8809 89
imp 3929 3772
* 2160 2012
+ 8812 1
= 8813 2866
imp 8814 89
imp 3938 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 3934 8820
imp 8821 89
imp 8811 8822
imp 8823 89
= 3076 4134
imp 8825 89
imp 2060 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 2056 8831
imp 8832 89
imp 2908 8833
imp 8834 89
= 2154 1
imp 8835 8836
imp 8159 8837
imp 8824 8838
imp 3928 8839
imp 8810 8840
imp 7099 8841
imp 7251 7100
* 2955 2915
+ 8844 1
= 8845 4240
imp 8846 89
imp 7260 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 7256 8852
imp 8853 89
imp 8843 8854
imp 8855 89
imp 4078 3929
* 2756 2160
+ 8858 1
= 8859 2915
imp 8860 89
imp 4087 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 4083 8866
imp 8867 89
imp 8857 8868
imp 8869 89
= 2012 1
imp 7508 8871
imp 7344 8872
imp 8870 8873
imp 4077 8874
imp 8856 8875
imp 7250 8876
all 8877
imp 7401 7251
* 4000 2955
+ 8880 1
= 8881 4312
imp 8882 89
imp 7410 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 7406 8888
imp 8889 89
imp 8879 8890
imp 8891 89
+ 4050 1
= 8893 4186
imp 8894 89
all 8895
imp 8896 89
+ 4191 2915
= 17 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8897 8903
imp 8904 89
imp 8905 89
imp 4183 8906
imp 8907 89
imp 8908 89
imp 232 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 7101 505
= 304 2457
imp 8919 89
all 8920
imp 8921 89
= 7 2866
imp 8923 89
all 8924
imp 8925 89
* 2457 112
+ 8927 1
= 8928 2955
imp 8929 89
imp 8926 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8922 8935
imp 8936 89
imp 8918 8937
imp 8938 89
imp 7497 7659
imp 8939 8940
imp 8917 8941
imp 8892 8942
imp 7400 8943
all 8944
all 8945
imp 7554 7401
* 4134 4000
+ 8948 1
= 8949 7214
imp 8950 89
imp 7563 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 7559 8956
imp 8957 89
imp 8947 8958
imp 8959 89
imp 7647 7799
imp 8181 8961
imp 7600 8962
imp 8960 8963
imp 7553 8964
all 8965
all 8966
all 8967
= 7716 7364
imp 8969 89
imp 7714 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 7710 8975
imp 8976 89
imp 7706 8977
imp 8978 89
imp 7787 7927
imp 2371 8980
imp 7751 8981
imp 8979 8982
imp 7704 8983
all 8984
all 8985
all 8986
all 8987
imp 7915 8033
imp 2371 8989
imp 7879 8990
imp 7984 8991
imp 7844 8992
all 8993
all 8994
all 8995
all 8996
all 8997
imp 8021 8067
imp 2371 8999
imp 2359 9000
imp 8055 9001
imp 7973 9002
all 9003
all 9004
all 9005
all 9006
all 9007
all 9008
= 2313 7809
imp 9010 89
imp 2311 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 2307 9016
imp 9017 89
imp 2303 9018
imp 9019 89
= 1343 7809
imp 9021 89
imp 1000 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 387 9027
imp 9028 89
imp 394 9029
imp 9030 89
imp 9031 1446
imp 2408 9032
imp 2371 9033
imp 2359 9034
imp 9020 9035
imp 2302 9036
all 9037
all 9038
all 9039
all 9040
all 9041
all 9042
all 9043
spec 2433 2955 2738
spec 9044 2866 9045
spec 9009 2012 9046
spec 8998 2457 9047
spec 8988 2756 9048
spec 8968 2154 9049
spec 8946 1669 9050
spec 8878 252 9051
spec 8842 127 9052
mp 7063 9053 2738
mp 8796 9054 2738
mp 3771 9055 2738
mp 8782 9056 2738
mp 8135 9057 2738
mp 8111 9058 2738
subst 8768 1669 127 9059 2738
mp 8699 8756 9060
mp 2523 9061 2738
subst 6824 112 395 8681 9062
mp 6823 2738 9063
intro 9064
gen 9065
mp 3097 3099 9066
intro 9067
dne 9068
mp 6822 2738 9069
intro 9070
gen 9071
mp 6805 6821 9072
intro 9073
dne 9074
mp 6792 2738 9075
intro 9076
gen 9077
mp 6790 6791 9078
intro 9079
dne 9080
mp 6751 2738 9081
intro 9082
gen 9083
mp 3097 3099 9084
intro 9085
dne 9086
mp 3100 2738 9087
intro 9088
gen 9089
mp 6734 6750 9090
intro 9091
dne 9092
mp 3095 2738 9093
intro 9094
gen 9095
mp 6719 6721 9096
intro 9097
dne 9098
intro 9099
intro 9100
intro 9101
intro 9102
intro 9103
intro 9104
gen 9105
gen 9106
gen 9107
gen 9108
gen 9109
gen 9110
gen 9111
intro 9112
intro 9113
intro 9114
intro 9115
gen 9116
gen 9117
gen 9118
gen 9119
gen 9120
gen 9121
mp 2653 6680 9122
intro 9123
imp 393 505
* 17 112
+ 9126 1
= 9127 511
imp 9128 89
imp 1000 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 387 9134
imp 9135 89
imp 9125 9136
imp 9137 89
imp 505 1667
+ 6644 1
= 9140 1669
imp 9141 89
imp 1360 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 499 9147
imp 9148 89
imp 9139 9149
imp 9150 89
= 1813 1669
imp 9152 89
imp 1360 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 499 9158
imp 9159 89
imp 1982 9160
imp 9161 89
imp 9162 2559
imp 9151 9163
= 147 2154
imp 9165 89
imp 1438 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 945 9171
imp 9172 89
imp 2221 9173
imp 9174 89
= 1440 2154
imp 9176 89
imp 1438 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 945 9182
imp 9183 89
imp 2213 9184
imp 9185 89
imp 9186 104
imp 9175 9187
all 9188
= 1813 2012
imp 9190 89
imp 1360 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 499 9196
imp 9197 89
imp 1982 9198
imp 9199 89
imp 9200 104
imp 2558 9201
all 9202
all 9203
spec 1996 400 2738
spec 9204 5 9205
spec 9189 17 9206
spec 9164 1 9207
imp 191 1667
+ 452 1
= 9210 1669
imp 9211 89
imp 292 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 308 9217
imp 9218 89
imp 9209 9219
imp 9220 89
* 400 395
s 9222
+ 9223 1
= 9224 2383
imp 9225 89
all 9226
imp 9227 89
+ 2388 9222
= 17 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9228 9234
imp 9235 89
imp 9236 89
imp 2379 9237
imp 9238 89
imp 9239 89
imp 232 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
+ 2160 2012
= 169 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 1876
all 9254
all 9255
+ 2154 1669
s 9257
* 9258 5
s 9259
= 1717 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 252
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
imp 9273 89
imp 9256 9274
imp 9275 89
imp 9276 89
imp 232 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
= 330 9260
imp 9286 89
all 9287
imp 9288 89
+ 9265 112
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
imp 9297 89
imp 9256 9298
imp 9299 89
imp 9300 89
imp 232 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 1446
imp 9285 9310
+ 2756 2160
= 169 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 1876
all 9317
all 9318
s 2372
* 9320 5
s 9321
= 563 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 127
= 17 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
imp 9335 89
imp 9319 9336
imp 9337 89
imp 9338 89
imp 232 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
= 330 9322
imp 9348 89
all 9349
imp 9350 89
+ 9327 112
= 17 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9351 9357
imp 9358 89
imp 9359 89
imp 9319 9360
imp 9361 89
imp 9362 89
imp 232 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 104
imp 9347 9372
all 9373
+ 309 395
spec 4535 9375 4536
spec 9374 5 9376
spec 9311 1563 9377
mp 2408 9378 2738
= 330 2024
imp 9380 89
all 9381
imp 9382 89
+ 2029 112
= 17 9384
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 9383 9389
imp 9390 89
imp 9391 89
imp 2019 9392
imp 9393 89
imp 9394 89
imp 232 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
s 3326
+ 9404 1
= 9405 9260
imp 9406 89
all 9407
imp 9408 89
+ 9265 3326
= 17 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9409 9415
imp 9416 89
imp 9417 89
imp 9256 9418
imp 9419 89
imp 9420 89
imp 232 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9403 9429
+ 2756 395
= 169 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 1876
all 9436
all 9437
* 1669 112
s 9439
+ 9440 1
+ 2012 127
s 9442
* 9443 5
s 9444
= 9441 9445
imp 9446 89
all 9447
imp 9448 89
* 1 9445
+ 9450 9439
= 17 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9449 9456
imp 9457 89
imp 9458 89
imp 9438 9459
imp 9460 89
imp 9461 89
imp 232 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 1890 9470
all 9471
= 330 3240
imp 9473 89
all 9474
imp 9475 89
+ 3245 112
= 17 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9476 9482
imp 9483 89
imp 9484 89
imp 3236 9485
imp 9486 89
imp 9487 89
imp 232 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
+ 2457 395
= 169 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 1876
all 9502
all 9503
+ 2160 127
s 9505
* 9506 5
s 9507
= 1565 9508
imp 9509 89
all 9510
imp 9511 89
* 1 9508
+ 9513 1563
= 17 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9512 9519
imp 9520 89
imp 9521 89
imp 9504 9522
imp 9523 89
imp 9524 89
imp 232 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 1890 9533
all 9534
all 9535
imp 9496 9536
imp 1559 1876
all 9538
all 9539
imp 9540 1583
imp 9541 89
imp 9542 89
imp 232 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 1890 9551
all 9552
all 9553
imp 1890 9554
all 9555
spec 1600 216 2738
spec 9556 309 9557
spec 9537 252 9558
mp 2302 9559 2738
spec 9472 395 9560
spec 9430 112 9561
mp 2359 9562 2738
mp 9248 9379 9563
subst 1406 5 1563 9564 5937
* 252 5
+ 9566 1
= 9567 395
imp 9568 89
imp 6195 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 1647 9574
imp 9575 89
imp 2804 9576
imp 9577 89
* 395 127
= 9579 0
imp 9580 191
= 304 2076
imp 9582 89
all 9583
imp 9584 89
= 7 9222
imp 9586 89
all 9587
imp 9588 89
* 2076 5
+ 9590 1
= 9591 1669
imp 9592 89
imp 9589 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9585 9598
imp 9599 89
imp 9581 9600
imp 9601 89
imp 9578 9602
imp 2073 9603
imp 1647 9604
imp 2056 9605
= 3204 2154
imp 9607 89
imp 3188 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 3184 9613
imp 9614 89
imp 3202 9615
imp 9616 89
* 395 5
+ 9618 1
= 9619 17
imp 9620 89
imp 2311 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 2307 9626
imp 9627 89
imp 2857 9628
imp 9629 89
= 2076 0
imp 9631 191
= 304 9222
imp 9633 89
all 9634
imp 9635 89
* 511 309
= 7 9637
imp 9638 89
all 9639
imp 9640 89
* 9222 5
+ 9642 1
= 9643 2154
imp 9644 89
imp 9641 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9636 9650
imp 9651 89
imp 9632 9652
imp 9653 89
imp 9630 9654
imp 9617 9655
imp 2307 9656
imp 3184 9657
all 9658
imp 3302 393
* 511 17
+ 9661 1
= 9662 2012
imp 9663 89
imp 3311 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 3307 9669
imp 9670 89
imp 9660 9671
imp 9672 89
= 3203 0
imp 9674 191
= 304 3326
imp 9676 89
all 9677
imp 9678 89
= 7 3478
imp 9680 89
all 9681
imp 9682 89
* 3326 5
+ 9684 1
= 9685 2012
imp 9686 89
imp 9683 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9679 9692
imp 9693 89
imp 9675 9694
imp 9695 89
imp 2243 9696
imp 9673 9697
imp 499 9698
imp 3307 9699
all 9700
all 9701
= 147 2160
imp 9703 89
imp 1438 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 945 9709
imp 9710 89
imp 2221 9711
imp 9712 89
= 2256 2160
imp 9714 89
imp 2254 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 2249 9720
imp 9721 89
imp 2245 9722
imp 9723 89
imp 2243 9724
imp 9713 9725
imp 499 9726
imp 945 9727
all 9728
all 9729
all 9730
spec 2275 400 2738
spec 9731 252 9732
spec 9702 112 9733
spec 9659 127 9734
spec 9606 17 9735
imp 9496 308
imp 1890 308
all 9738
spec 835 216 2738
spec 483 51 2738
mp 1483 9740 9741
spec 9739 309 9742
spec 9737 252 9743
mp 2302 9744 2738
mp 2307 9736 9745
imp 9403 308
spec 9739 395 9742
spec 9747 112 9748
mp 2359 9749 2738
mp 945 9746 9750
mp 2324 9751 2738
mp 2371 9752 2738
subst 9221 1563 5 9565 9753
mp 9138 9208 9754
mp 2419 9755 2738
intro 9756
intro 9757
intro 9758
intro 9759
intro 9760
intro 9761
gen 9762
gen 9763
gen 9764
gen 9765
gen 9766
gen 9767
gen 9768
gen 9769
gen 9770
mp 2434 9124 9771
intro 9772
mp 2229 2738 2738
intro 9774
intro 9775
mp 2231 2738 9776
intro 9777
dne 9778
mp 945 9779 2738
= 1429 0
imp 9781 393
= 304 2250
imp 9783 89
all 9784
imp 9785 89
= 7 2312
imp 9787 89
all 9788
imp 9789 89
* 2250 17
+ 9791 1
= 9792 395
imp 9793 89
imp 9790 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9786 9799
imp 9800 89
imp 9782 9801
imp 9802 89
= 147 112
imp 9804 89
imp 1438 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 945 9810
imp 9811 89
imp 2221 9812
mp 9811 2738 2738
intro 9814
intro 9815
mp 9813 2738 9816
intro 9817
dne 9818
mp 945 9819 2738
= 2250 0
imp 9821 505
= 304 2312
imp 9823 89
all 9824
imp 9825 89
= 7 2061
imp 9827 89
all 9828
imp 9829 89
* 2312 112
+ 9831 1
= 9832 309
imp 9833 89
imp 9830 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9826 9839
imp 9840 89
imp 9822 9841
imp 9842 89
+ 9618 17
s 9844
+ 9845 1
= 9846 2312
imp 9847 89
all 9848
imp 9849 89
* 252 1
+ 9851 5
+ 9791 9852
= 9853 395
imp 9854 89
imp 9850 9855
imp 9856 89
= 2312 0
imp 9858 1667
= 304 2061
imp 9860 89
all 9861
imp 9862 89
= 7 3189
imp 9864 89
all 9865
imp 9866 89
* 2061 127
+ 9868 1
= 9869 400
imp 9870 89
imp 9867 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9863 9876
imp 9877 89
imp 9859 9878
imp 9879 89
imp 9836 9880
* 2061 5
+ 9882 1
= 9883 400
imp 9884 89
imp 9867 9885
imp 9886 89
= 2061 0
imp 9888 393
= 304 3189
imp 9890 89
all 9891
imp 9892 89
= 7 3340
imp 9894 89
all 9895
imp 9896 89
* 3189 17
+ 9898 1
= 9899 511
imp 9900 89
imp 9897 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9893 9906
imp 9907 89
imp 9889 9908
imp 9909 89
imp 9887 9910
all 9911
imp 2412 4855
all 9913
all 9914
spec 1376 395 2738
spec 9915 2250 9916
spec 9912 17 9917
spec 9881 9852 9918
* 395 6
+ 9920 1
= 9921 2312
imp 9922 89
all 9923
imp 9924 89
= 9846 9920
imp 9926 89
all 9927
imp 9928 89
* 309 17
+ 9930 112
s 9931
+ 9932 1
* 309 168
= 9933 9934
imp 9935 89
all 9936
imp 9937 89
+ 9934 1
= 9939 5
imp 9940 89
all 9941
imp 9942 89
= 9933 5
imp 9944 89
all 9945
imp 9946 89
imp 9943 9947
imp 9938 9948
* 400 112
+ 9950 127
s 9951
+ 9952 1
= 9953 17
imp 9954 89
all 9955
imp 9956 89
= 9953 5
imp 9958 89
all 9959
imp 9960 89
imp 108 9961
imp 9957 9962
all 9963
* 252 193
s 9852
spec 125 9966 2738
spec 9964 9965 9967
spec 9949 2250 9968
+ 9618 168
+ 9970 1
= 9971 9920
imp 9972 89
all 9973
imp 9974 89
= 9846 9970
imp 9976 89
all 9977
imp 9978 89
+ 9930 329
= 9933 9980
imp 9981 89
all 9982
imp 9983 89
+ 9980 1
= 9985 5
imp 9986 89
all 9987
imp 9988 89
imp 9989 9947
imp 9984 9990
+ 9851 6
spec 9964 9992 9967
spec 9991 9965 9993
= 9966 9992
= 9845 1
imp 9996 9947
spec 110 9966 2738
spec 9997 9992 9998
* 1 252
+ 10000 5
+ 51 10001
= 1 9970
= 9970 1
+ 51 5
+ 10000 10005
+ 691 304
+ 691 1
+ 51 10008
= 10007 10009
* 17 309
+ 10011 8
+ 10011 1
+ 5 10013
= 10012 10014
all 10015
spec 34 10000 2738
spec 10016 51 10017
spec 10010 5 10018
+ 10000 6
+ 691 168
= 10021 10008
= 168 1
+ 5 51
= 25 42
spec 15 5 2738
spec 10025 51 10026
+ 17 51
= 1 10028
= 10028 1
+ 5 0
s 10031
+ 17 0
s 10033
= 10034 193
add0 5
law 10036
refl 10032
law 10038
subst 10035 10031 5 10037 10039
addS 5 0
law 10041
subst 10030 10032 6 10040 10042
refl 10024
law 10044
subst 10029 10024 6 10043 10045
subst 10023 10024 10005 10027 10046
refl 10020
law 10048
subst 10022 6 10005 10047 10049
+ 1 168
= 9970 10051
* 395 1
* 1 395
= 10053 10054
spec 66 252 2738
spec 10055 1 10056
refl 9992
law 10058
subst 10052 9851 10000 10057 10059
subst 10004 10020 10006 10050 10060
subst 10004 10006 10002 10019 10061
subst 10003 9992 10002 10062 10059
+ 10001 51
+ 691 17
+ 10065 51
= 10066 1
+ 10000 10024
+ 691 10028
= 10069 10008
refl 10068
law 10071
subst 10070 10024 10005 10027 10072
+ 10065 1
+ 691 25
= 10074 10075
+ 10011 5
+ 10077 1
= 10078 10012
all 10079
spec 23 10000 2738
spec 10080 5 10081
spec 10076 51 10082
subst 10067 10068 10006 10073 10083
subst 10067 10006 10002 10019 10084
s 10001
= 1 10066
+ 10001 0
s 10088
+ 10065 0
s 10090
= 10091 193
add0 10001
law 10093
refl 10089
law 10095
subst 10092 10088 10001 10094 10096
addS 10001 0
law 10098
subst 10067 10089 10086 10097 10099
refl 10064
law 10101
subst 10087 10064 10086 10100 10102
= 9845 193
= 9844 42
refl 9852
law 10106
subst 10105 9851 10000 10057 10107
refl 9966
law 10109
subst 10104 9852 10001 10108 10110
subst 9996 10086 10064 10103 10111
subst 9996 10064 10002 10085 10112
subst 9996 10002 9992 10063 10113
mp 9995 9999 10114
mp 9979 9994 10115
+ 9618 395
+ 10117 1
= 10118 9920
imp 10119 89
all 10120
imp 10121 89
= 9971 10117
imp 10123 89
all 10124
imp 10125 89
+ 9930 309
= 9985 10127
imp 10128 89
all 10129
imp 10130 89
+ 10127 1
= 10132 5
imp 10133 89
all 10134
imp 10135 89
imp 10136 9989
imp 10131 10137
+ 9950 420
+ 10139 1
= 10140 17
imp 10141 89
all 10142
imp 10143 89
= 10140 5
imp 10145 89
all 10146
imp 10147 89
imp 108 10148
imp 10144 10149
all 10150
+ 9851 252
spec 125 9992 2738
spec 10151 10152 10153
spec 10138 9965 10154
= 9619 9618
imp 10156 89
all 10157
imp 10158 89
+ 9930 1
= 10160 9930
imp 10161 89
all 10162
imp 10163 89
+ 9930 5
= 9985 10165
imp 10166 89
all 10167
imp 10168 89
imp 4651 10169
imp 10164 10170
+ 9950 1
= 10172 9950
imp 10173 89
all 10174
imp 10175 89
+ 9950 17
+ 10177 1
+ 9950 5
= 10178 10179
imp 10180 89
all 10181
imp 10182 89
imp 108 10183
imp 10176 10184
all 10185
* 511 127
+ 10187 1
= 10188 112
imp 10189 89
all 10190
imp 10191 89
+ 10187 17
+ 10193 1
= 10194 135
imp 10195 89
all 10196
imp 10197 89
imp 108 10198
imp 10192 10199
all 10200
all 10201
spec 144 9851 2738
spec 10202 9851 10203
spec 10186 6 10204
spec 10171 252 10205
spec 92 9851 2738
mp 10159 10206 10207
mp 399 10208 2738
mp 10126 10155 10209
= 10152 9965
= 10117 1
imp 10212 10136
spec 110 10152 2738
spec 10213 9965 10214
+ 10000 252
= 1 9920
= 9920 1
* 252 304
* 395 10005
= 10220 1
+ 252 10000
+ 395 1
+ 1 395
= 10223 10224
spec 15 252 2738
spec 10225 10000 10226
* 252 51
+ 10228 9851
* 395 51
+ 10230 9618
= 10231 1
+ 252 9851
+ 395 9618
= 10234 10223
refl 10233
law 10236
subst 10235 9851 10000 10057 10237
+ 1 9618
= 10231 10239
spec 53 252 2738
refl 10229
law 10242
subst 10240 10228 252 10241 10243
subst 10232 10233 10222 10238 10244
* 395 304
+ 10230 10053
= 10246 10247
* 309 8
* 309 1
+ 3075 10250
= 10249 10251
all 10252
spec 74 252 2738
spec 10253 51 10254
spec 10248 1 10255
subst 10221 10229 10222 10245 10256
subst 10221 10222 10216 10227 10257
= 9920 10053
= 6 1
+ 1 51
spec 15 1 2738
spec 14 51 10262
= 1 10024
= 10024 1
s 5887
= 10032 193
add0 1
law 10268
refl 10266
law 10270
subst 10267 5887 1 10269 10271
addS 1 0
law 10273
subst 10265 10266 193 10272 10274
refl 10261
law 10276
subst 10264 10261 193 10275 10277
subst 10260 10261 304 10263 10278
refl 9965
law 10280
subst 10259 193 304 10279 10281
subst 10218 10219 10216 10258 10282
subst 10217 9965 10216 10283 10281
= 10117 10224
refl 10152
law 10286
subst 10285 9851 10000 10057 10287
subst 10212 10216 9965 10284 10288
mp 10211 10215 10289
mp 10122 10210 10290
mp 9975 10116 10291
mp 9929 9969 10292
= 10223 395
imp 10294 89
all 10295
imp 10296 89
+ 309 1
= 10298 309
imp 10299 89
all 10300
imp 10301 89
= 9939 3075
imp 10303 89
all 10304
imp 10305 89
imp 186 10306
imp 10302 10307
+ 400 1
= 10309 400
imp 10310 89
all 10311
imp 10312 89
* 400 5
= 3204 10314
imp 10315 89
all 10316
imp 10317 89
imp 108 10318
imp 10313 10319
all 10320
+ 511 1
= 10322 112
imp 10323 89
all 10324
imp 10325 89
= 9662 148
imp 10327 89
all 10328
imp 10329 89
imp 108 10330
imp 10326 10331
all 10332
all 10333
spec 157 252 2738
spec 10334 252 10335
spec 10321 193 10336
spec 10308 127 10337
spec 92 252 2738
mp 10297 10338 10339
mp 1438 10340 2738
mp 9925 10293 10341
mp 9850 2738 10342
+ 9831 9844
= 10344 1
* 252 147
+ 10346 5
+ 1563 5
* 395 10348
+ 10349 17
= 10350 1
+ 10053 17
= 10350 10352
refl 10347
law 10354
subst 10353 147 112 2738 10355
subst 10351 10348 395 2738 10356
* 127 252
* 17 10358
+ 5 10359
+ 10000 10360
= 1 10350
+ 10000 10359
+ 10363 5
* 252 395
* 112 10365
+ 691 10366
+ 10367 17
= 10368 1
+ 10359 5
+ 10000 10370
+ 10366 17
+ 691 10372
= 10373 10008
+ 10366 1
+ 1 10366
= 10375 10376
spec 15 10359 2738
spec 10377 5 10378
refl 10371
law 10380
subst 10374 10370 10360 10379 10381
+ 10367 1
+ 691 10375
= 10383 10384
spec 10080 10359 10081
spec 10385 5 10386
subst 10369 10371 10361 10382 10387
= 10350 42
= 10349 1
* 17 127
+ 1 10391
* 252 10392
+ 5 1219
* 395 10394
= 10395 1
* 252 10391
+ 9851 10397
* 395 1219
+ 9618 10399
= 10400 1
+ 10000 10397
+ 691 10399
= 10403 10008
= 10399 1
* 17 2250
* 112 2312
= 10407 882
spec 10055 127 10056
refl 10406
law 10410
subst 10408 2250 10358 10409 10411
* 17 252
* 10413 127
* 112 395
* 10415 1
* 112 10053
= 10416 10417
* 1439 1
* 127 59
= 10419 10420
all 10421
spec 86 17 2738
spec 10422 252 10423
spec 10418 127 10424
* 8248 127
* 395 112
* 10427 252
= 10428 10000
spec 10055 17 10056
refl 10426
law 10431
subst 10429 8248 10413 10430 10432
= 1 10428
* 10427 1
* 395 882
= 10435 10436
* 3075 1
* 309 59
= 10438 10439
all 10440
spec 86 252 2738
spec 10441 17 10442
spec 10437 127 10443
subst 10434 10426 10397 10444 10432
subst 10405 10426 10414 10433 10445
subst 10405 10414 10406 10425 10446
subst 10405 10406 10359 10412 10447
refl 10402
law 10449
subst 10404 10397 10359 10448 10450
+ 1 10399
= 10400 10452
refl 10398
law 10454
subst 10453 9851 10000 10057 10455
subst 10401 10402 10363 10451 10456
* 395 8
+ 9618 10053
= 10458 10459
spec 10253 1 10254
spec 10460 10391 10461
subst 10396 10398 10363 10457 10462
= 10349 10053
= 10348 1
+ 10391 1
+ 1219 1
+ 1 1219
= 10467 10468
spec 15 10391 2738
spec 10469 1 10470
= 10348 13
= 9851 10000
spec 66 127 2738
spec 10473 17 10474
refl 147
law 10476
subst 10472 146 10391 10475 10477
subst 10465 10466 10392 10471 10478
refl 10346
law 10480
subst 10464 147 10392 10479 10481
subst 10390 10393 10363 10463 10482
subst 10389 10346 10363 10483 10355
subst 10351 10364 10361 10388 10484
subst 10362 10347 10361 10485 10355
+ 10359 10001
+ 10366 10065
= 10488 1
+ 10366 10008
= 10490 10384
* 395 309
* 127 10492
+ 10493 8
+ 10493 1
+ 5 10495
= 10494 10496
all 10497
spec 34 10359 2738
spec 10498 10000 10499
spec 10491 5 10500
subst 10489 10371 10361 10382 10501
+ 10359 9852
+ 10366 9844
= 10504 10375
refl 10503
law 10506
subst 10505 9852 10001 10108 10507
+ 1 9844
= 10344 10509
= 9831 1
* 10358 17
* 10365 112
= 10513 1
* 127 10413
* 252 10415
= 10516 1
* 10391 252
* 1219 1
* 112 9851
= 10519 10520
spec 10422 127 10423
spec 10521 252 10522
* 146 252
* 1563 395
= 10525 10054
refl 10524
law 10527
subst 10526 146 10391 10475 10528
= 1 10525
* 1563 1
* 252 882
= 10531 10532
* 9618 1
* 395 59
= 10534 10535
all 10536
spec 86 127 2738
spec 10537 17 10538
spec 10533 252 10539
subst 10530 10524 10515 10540 10528
subst 10517 10524 10518 10529 10541
subst 10517 10518 10359 10523 10542
* 127 8248
* 252 10427
= 10545 9851
refl 10544
law 10547
subst 10546 8248 10413 10430 10548
* 10365 1
* 252 10053
= 10550 10551
spec 10537 252 10538
spec 10552 17 10553
subst 10514 10544 10515 10549 10554
subst 10514 10515 10359 10543 10555
= 9831 798
refl 9791
law 10558
subst 10557 2250 10358 10409 10559
subst 10511 10512 10359 10556 10560
refl 9853
law 10562
subst 10510 9791 10359 10561 10563
subst 10345 10503 10487 10508 10564
subst 10345 10487 10361 10502 10565
subst 10345 10361 10347 10486 10566
subst 10345 10347 395 10357 10567
mp 9854 10343 10568
intro 10569
mp 9857 9919 10570
intro 10571
mp 9804 2738 2738
intro 10573
intro 10574
mp 9806 2738 10575
intro 10576
dne 10577
mp 9804 10572 10578
intro 10579
mp 1438 2738 2738
intro 10581
intro 10582
mp 9806 2738 10583
intro 10584
dne 10585
mp 1438 10580 10586
intro 10587
mp 9807 10588 2738
mp 9843 2738 10589
intro 10590
gen 10591
mp 9809 9820 10592
intro 10593
dne 10594
intro 10595
mp 2222 2738 2738
intro 10597
intro 10598
mp 2224 2738 10599
intro 10600
dne 10601
mp 2222 10596 10602
intro 10603
mp 2224 2738 10583
intro 10605
dne 10606
mp 1438 10604 10607
intro 10608
mp 2225 10609 2738
mp 9803 2738 10610
intro 10611
gen 10612
mp 2227 9780 10613
intro 10614
dne 10615
intro 10616
intro 10617
intro 10618
intro 10619
gen 10620
gen 10621
gen 10622
gen 10623
gen 10624
mp 2276 9773 10625
intro 10626
= 1440 309
imp 10628 89
imp 1438 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 945 10634
imp 10635 89
imp 2213 10636
imp 10637 89
imp 10638 89
all 10639
imp 5130 89
all 10641
imp 10642 89
spec 1385 252 2738
spec 10643 17 10644
= 9567 0
imp 10646 89
imp 6195 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 1647 10652
imp 10653 89
imp 2804 10654
imp 10655 89
imp 10656 89
all 10657
spec 3092 112 3093
imp 6872 89
all 10660
imp 393 1387
= 1408 127
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 292 10667
imp 10668 89
imp 387 10669
imp 10670 89
imp 10662 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
spec 1423 5 2738
spec 10676 216 10677
* 2154 5
* 1 17
= 10680 0
refl 2154
law 10682
subst 2167 2154 0 2738 10683
spec 49 5 2738
subst 10681 0 2154 10684 10685
= 127 10679
imp 505 10687
= 127 2160
imp 191 10689
imp 393 10690
imp 3383 10691
imp 3110 10692
= 127 2012
imp 721 10694
imp 393 10695
imp 3383 10696
imp 3110 10697
= 127 2154
imp 191 10699
imp 2166 10700
imp 3383 10701
imp 3110 10702
= 127 1669
imp 721 10704
imp 2166 10705
imp 3383 10706
imp 3110 10707
imp 10708 89
imp 10703 10709
imp 10710 89
imp 10711 89
imp 10698 10712
imp 10713 89
imp 10714 89
imp 10693 10715
imp 10716 89
imp 10717 89
imp 10688 10718
* 2012 1
= 127 10720
imp 1667 10721
imp 10719 89
imp 10723 89
imp 10722 10724
imp 2050 505
* 309 112
+ 10727 1
= 10728 0
imp 10729 89
imp 2060 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 2056 10735
imp 10736 89
imp 10726 10737
imp 10738 89
= 2091 1669
imp 10740 89
imp 2060 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 2056 10746
imp 10747 89
imp 2089 10748
imp 10749 89
= 6361 2154
imp 10751 89
imp 3188 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 3184 10757
imp 10758 89
imp 6359 10759
imp 10760 89
= 3218 0
imp 10762 89
imp 3188 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 3184 10768
imp 10769 89
imp 3216 10770
imp 10771 89
= 17 127
imp 1478 10773
= 2109 252
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 2108 10779
imp 10780 89
imp 1483 10781
imp 10782 89
imp 10774 10783
imp 10784 89
imp 2074 2751
imp 1667 2754
imp 3110 2759
imp 2159 10788
imp 3110 2763
imp 2159 10790
imp 3110 2767
imp 2159 10792
imp 3110 2771
imp 2159 10794
imp 10795 89
imp 10793 10796
imp 10797 89
imp 10798 89
imp 10791 10799
imp 10800 89
imp 10801 89
imp 10789 10802
imp 10803 89
imp 10804 89
imp 10787 10805
imp 10806 89
imp 10807 89
imp 10786 10808
imp 10809 89
imp 4805 10810
imp 3534 10811
imp 10785 10812
imp 3201 10813
imp 10772 10814
imp 10761 10815
imp 3265 10816
imp 3302 2051
* 511 395
+ 10819 1
= 10820 2012
imp 10821 89
imp 3311 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 3307 10827
imp 10828 89
imp 10818 10829
imp 10830 89
= 3313 0
imp 10832 89
imp 3311 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 3307 10838
imp 10839 89
imp 3303 10840
imp 10841 89
imp 2074 3381
imp 2159 3384
imp 2158 10844
imp 2159 3387
imp 2158 10846
imp 2159 3390
imp 2158 10848
imp 2159 3393
imp 2158 10850
imp 10851 89
imp 10849 10852
imp 10853 89
imp 10854 89
imp 10847 10855
imp 10856 89
imp 10857 89
imp 10845 10858
imp 10859 89
imp 10860 89
imp 10843 10861
imp 10862 89
imp 10863 89
imp 2808 10864
imp 10865 89
imp 3378 10866
imp 2138 10867
imp 6303 10868
imp 3352 10869
imp 10842 10870
imp 10831 10871
imp 3301 10872
all 10873
imp 3454 2050
* 1669 309
+ 10876 1
= 10877 2160
imp 10878 89
imp 3463 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 3459 10884
imp 10885 89
imp 10875 10886
imp 10887 89
= 3465 0
imp 10889 89
imp 3463 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 3459 10895
imp 10896 89
imp 3455 10897
imp 10898 89
imp 2050 2861
imp 2051 2864
imp 2158 2869
imp 3703 10902
imp 2158 2873
imp 3703 10904
imp 2158 2876
imp 3703 10906
imp 2172 2762
imp 2158 10908
imp 3703 10909
imp 10910 89
imp 10907 10911
imp 10912 89
imp 10913 89
imp 10905 10914
imp 10915 89
imp 10916 89
imp 10903 10917
imp 10918 89
imp 10919 89
imp 10901 10920
imp 10921 89
imp 10922 89
imp 10900 10923
imp 10924 89
imp 3547 10925
imp 3848 10926
imp 3685 10927
imp 3504 10928
imp 10899 10929
imp 10888 10930
imp 3453 10931
all 10932
all 10933
imp 3622 3179
* 2154 400
+ 10936 1
= 10937 2756
imp 10938 89
imp 3631 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 3627 10944
imp 10945 89
imp 10935 10946
imp 10947 89
= 3633 0
imp 10949 89
imp 3631 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 3627 10955
imp 10956 89
imp 3623 10957
imp 10958 89
imp 3622 1667
* 2154 127
+ 10961 1
= 10962 2160
imp 10963 89
imp 3631 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 3627 10969
imp 10970 89
imp 10960 10971
imp 10972 89
imp 3179 2913
imp 2050 3701
imp 3703 2918
imp 3855 10976
imp 3703 2922
imp 3855 10978
imp 3703 3706
imp 3855 10980
imp 3703 3709
imp 3855 10982
imp 10983 89
imp 10981 10984
imp 10985 89
imp 10986 89
imp 10979 10987
imp 10988 89
imp 10989 89
imp 10977 10990
imp 10991 89
imp 10992 89
imp 10975 10993
imp 10994 89
imp 10995 89
imp 10974 10996
imp 10997 89
imp 2150 10998
imp 8732 10999
imp 3835 11000
imp 10973 11001
imp 10959 11002
imp 10948 11003
imp 3621 11004
all 11005
all 11006
all 11007
imp 3772 3302
* 2012 511
+ 11010 1
= 11011 2457
imp 11012 89
imp 3781 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 3777 11018
imp 11019 89
imp 11009 11020
imp 11021 89
imp 3772 2074
* 2012 252
+ 11024 1
= 11025 0
imp 11026 89
imp 3781 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 3777 11032
imp 11033 89
imp 11023 11034
imp 11035 89
imp 3302 3850
imp 2074 3853
imp 3999 2959
imp 2159 3859
imp 3999 11040
imp 2159 3862
imp 3999 11042
imp 2159 3865
imp 3999 11044
imp 11045 89
imp 11043 11046
imp 11047 89
imp 11048 89
imp 11041 11049
imp 11050 89
imp 11051 89
imp 11039 11052
imp 11053 89
imp 11054 89
imp 11038 11055
imp 11056 89
imp 11057 89
imp 11037 11058
imp 11059 89
imp 2150 11060
imp 2138 11061
imp 3992 11062
imp 3822 11063
imp 11036 11064
imp 11022 11065
imp 3771 11066
all 11067
all 11068
all 11069
all 11070
imp 3929 2051
* 2160 395
+ 11073 1
= 11074 2866
imp 11075 89
imp 3938 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 3934 11081
imp 11082 89
imp 11072 11083
imp 11084 89
imp 2051 3994
imp 2158 4004
imp 2158 4008
imp 2158 4011
imp 2158 4014
imp 11090 89
imp 11089 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 11096 89
imp 11087 11097
imp 11098 89
imp 11099 89
imp 3998 11100
imp 11101 89
imp 11102 89
imp 11086 11103
imp 11104 89
imp 2150 11105
imp 2138 11106
imp 2120 11107
imp 3979 11108
imp 3965 11109
imp 11085 11110
imp 3928 11111
all 11112
all 11113
all 11114
all 11115
all 11116
= 2021 4052
imp 11118 89
all 11119
imp 11120 89
+ 4057 511
= 17 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11121 11127
imp 11128 89
imp 11129 89
imp 4048 11130
imp 11131 89
imp 11132 89
imp 232 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
= 2062 2915
imp 11142 89
imp 2060 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 2056 11148
imp 11149 89
imp 2052 11150
imp 11151 89
= 2091 2866
imp 11153 89
imp 2060 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 2056 11159
imp 11160 89
imp 2089 11161
imp 11162 89
imp 11163 4167
imp 2088 11164
imp 11152 11165
imp 11141 11166
all 11167
all 11168
all 11169
all 11170
all 11171
all 11172
imp 2049 4276
all 11174
all 11175
all 11176
all 11177
all 11178
all 11179
all 11180
spec 11181 309 2738
spec 11173 395 11182
spec 11117 112 11183
spec 11071 17 11184
spec 11008 252 11185
spec 10934 5 11186
spec 10874 1 11187
spec 10817 127 11188
mp 2049 11189 2738
mp 10750 11190 2738
mp 10739 11191 2738
mp 6184 11192 2738
mp 3534 11193 2738
mp 6872 11194 2738
mp 3522 11195 2738
mp 10723 2738 2738
intro 11197
intro 11198
mp 10725 11196 11199
intro 11200
dne 11201
mp 10688 2738 2738
intro 11203
intro 11204
mp 10719 11202 11205
intro 11206
dne 11207
imp 3179 191
+ 10314 1
= 11210 0
imp 11211 89
imp 3188 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 3184 11217
imp 11218 89
imp 11209 11219
imp 11220 89
imp 11221 191
spec 2010 395 2738
spec 11222 17 11223
mp 10739 11224 2738
mp 505 11208 11225
subst 4453 10679 0 10686 11226
mp 2074 2738 11227
intro 11228
gen 11229
mp 10661 10678 11230
intro 11231
dne 11232
mp 1667 2738 11233
intro 11234
gen 11235
mp 10661 10678 11236
intro 11237
dne 11238
mp 505 2738 11239
intro 11240
gen 11241
mp 10658 10659 11242
intro 11243
dne 11244
mp 393 2738 11245
intro 11246
gen 11247
mp 10640 10645 11248
intro 11249
dne 11250
intro 11251
intro 11252
intro 11253
gen 11254
gen 11255
gen 11256
gen 11257
mp 1979 6042 11258
intro 11259
intro 11260
gen 11261
gen 11262
gen 11263
gen 11264
gen 11265
gen 11266
mp 2220 10627 11267
intro 11268
+ 6603 1
= 11270 0
imp 11271 89
imp 1000 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 387 11277
imp 11278 89
imp 6520 11279
imp 11280 89
= 1813 0
imp 11282 89
imp 1360 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 499 11288
imp 11289 89
imp 1982 11290
imp 11291 89
imp 11292 104
imp 6121 11293
= 147 0
imp 11295 89
imp 1438 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 945 11301
imp 11302 89
imp 2221 11303
imp 11304 89
imp 6132 104
imp 11305 11306
all 11307
all 11294
all 11309
spec 1996 0 2738
spec 11310 5 11311
spec 11308 1 11312
spec 11294 0 11313
mp 2008 11314 2738
imp 6601 89
imp 387 11316
imp 11317 89
spec 11275 0 2738
mp 6601 6598 6615
intro 11320
mp 11318 11319 11321
intro 11322
intro 11323
mp 11278 6597 11324
intro 11325
mp 11281 11315 11326
intro 11327
gen 11328
gen 11329
mp 2011 11269 11330
intro 11331
mp 1369 2738 2738
intro 11333
intro 11334
mp 1371 2738 11335
intro 11336
dne 11337
= 0 17
imp 11339 89
= 2 112
imp 11341 89
all 11342
imp 11343 89
spec 5080 17 5081
spec 97 17 2738
mp 11344 11345 11346
subst 191 0 17 2738 5086
mp 505 2738 11348
intro 11349
mp 11340 11347 11350
mp 499 11338 11351
mp 945 9779 5090
imp 4698 187
+ 1429 5
= 11355 252
imp 11356 89
imp 1069 11357
imp 11358 89
= 330 395
imp 11360 89
all 11361
imp 11362 89
+ 2250 17
= 11364 395
imp 11365 89
imp 11363 11366
imp 11367 89
+ 1563 1
= 11369 395
imp 11370 89
imp 6195 11371
imp 11372 89
imp 4732 1447
imp 11374 89
imp 11373 11375
imp 11368 11376
= 563 309
imp 11378 89
all 11379
imp 11380 89
+ 2312 112
= 11382 309
imp 11383 89
imp 11381 11384
imp 11385 89
= 9619 309
imp 11387 89
imp 2311 11388
imp 11389 89
= 252 5
imp 2559 89
imp 11391 11392
imp 11393 89
imp 11390 11394
imp 11386 11395
all 11396
= 330 400
imp 11398 89
all 11399
imp 11400 89
+ 2061 17
= 11402 400
imp 11403 89
imp 11401 11404
imp 11405 89
= 3076 400
imp 11407 89
imp 2060 11408
imp 11409 89
imp 6825 1447
imp 11411 89
imp 11410 11412
imp 11406 11413
all 11414
all 11415
= 330 511
imp 11417 89
all 11418
imp 11419 89
= 10177 511
imp 11421 89
imp 11420 11422
imp 11423 89
= 11210 511
imp 11425 89
imp 3188 11426
imp 11427 89
imp 11428 1449
imp 11424 11429
all 11430
all 11431
all 11432
= 1430 1669
imp 11434 89
imp 1428 11435
imp 11436 89
= 1440 1669
imp 11438 89
imp 1438 11439
imp 11440 89
imp 11441 1449
imp 11437 11442
all 11443
all 11444
all 11445
all 11446
spec 1456 252 2738
spec 11447 127 11448
spec 11433 112 11449
spec 11416 5 11450
spec 11397 17 11451
spec 11377 1 11452
mp 11359 11453 2738
mp 2225 11454 2738
mp 4698 2738 2738
intro 11456
intro 11457
mp 11354 11455 11458
intro 11459
dne 11460
intro 11461
mp 2222 11462 10602
intro 11463
mp 1438 11464 10607
intro 11465
mp 2225 11466 2738
mp 4698 2738 11467
intro 11468
gen 11469
mp 2227 11353 11470
intro 11471
dne 11472
intro 11473
mp 1362 2738 2738
intro 11475
intro 11476
mp 1364 2738 11477
intro 11478
dne 11479
mp 1362 11474 11480
intro 11481
mp 1360 2738 2738
intro 11483
intro 11484
mp 1364 2738 11485
intro 11486
dne 11487
mp 1360 11482 11488
intro 11489
mp 1365 11490 2738
mp 37 2738 11491
intro 11492
gen 11493
mp 1367 11352 11494
intro 11495
dne 11496
mp 104 2738 11497
intro 11498
mp 1982 2738 2738
intro 11500
intro 11501
mp 1990 2738 11502
intro 11503
dne 11504
mp 505 11505 2738
subst 1950 1 0 11506 6486
mp 506 2738 2738
intro 11508
intro 11509
mp 1371 2738 11510
intro 11511
dne 11512
mp 505 11513 2738
subst 1446 0 1 11507 11514
mp 104 2738 11515
intro 11516
mp 3383 11499 11517
intro 11518
dne 11519
intro 11520
intro 11521
gen 11522
gen 11523
gen 11524
gen 11525
mp 1997 11332 11526
intro 11527
imp 1911 89
all 11529
imp 11530 89
spec 1336 216 2738
spec 11531 1 11532
spec 6081 1 6082
= 1343 252
imp 11535 89
imp 1000 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 387 11541
imp 11542 89
imp 394 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
spec 1385 17 2738
spec 11548 1 11549
= 0 51
imp 308 5078
spec 189 0 2738
spec 11552 51 11553
mp 5574 11554 5880
= 2332 6051
imp 11556 89
all 11557
imp 11558 89
+ 6056 395
= 17 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 89
imp 6049 11568
imp 11569 89
imp 11570 89
imp 232 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
= 2360 395
imp 11580 89
imp 1438 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 945 11586
imp 11587 89
imp 1668 11588
imp 11589 89
imp 6872 721
imp 11590 11591
imp 11579 11592
= 169 1669
imp 11594 89
all 11595
imp 11596 89
imp 11597 1876
all 11598
all 11599
* 2277 5
s 11601
= 4380 11602
imp 11603 89
all 11604
imp 11605 89
* 1 11602
+ 11607 309
= 17 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11606 11613
imp 11614 89
imp 11615 89
imp 11600 11616
imp 11617 89
imp 11618 89
imp 232 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
= 8249 309
imp 11628 89
imp 6195 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 1647 11634
imp 11635 89
imp 8247 11636
imp 11637 89
imp 11638 1963
imp 11627 11639
all 11640
imp 2631 1963
imp 2620 11642
all 11643
all 11644
imp 1855 1667
= 8 395
imp 11647 89
all 11648
imp 11649 89
= 2332 1861
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11650 11655
imp 11656 89
imp 11657 89
imp 6076 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 1647 11663
imp 1860 11664
imp 11665 89
imp 6191 11666
imp 11667 89
imp 11668 89
imp 11646 11669
imp 11670 89
= 8 309
imp 11672 89
all 11673
imp 11674 89
= 4380 1861
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 11675 11680
imp 11681 89
imp 11682 89
imp 1890 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 2307 11688
imp 1860 11689
imp 11690 89
imp 2857 11691
imp 11692 89
imp 11693 89
imp 1856 11694
imp 11695 89
imp 3060 1963
imp 1938 11697
all 11698
all 11699
all 11700
imp 11696 11701
imp 2158 11702
spec 1971 127 2738
spec 11703 112 11704
mp 2159 11705 2738
mp 11671 11706 2738
spec 11645 17 11707
spec 11641 5 11708
spec 11593 1 11709
mp 1938 11710 2738
mp 1949 11711 2738
mp 1962 11712 2738
imp 6872 191
imp 11590 11714
imp 11579 11715
imp 11638 1973
imp 11627 11717
all 11718
imp 2631 1973
imp 2620 11720
all 11721
all 11722
imp 3060 1973
imp 1938 11724
all 11725
all 11726
all 11727
spec 11728 112 2738
spec 11723 17 11729
spec 11719 5 11730
spec 11716 1 11731
mp 1938 11732 2738
mp 1949 11733 2738
mp 1962 11734 2738
subst 1950 1 0 11735 6486
subst 2723 1 51 11713 11736
mp 11551 11555 11737
mp 89 2738 11738
intro 11739
gen 11740
mp 3097 3099 11741
intro 11742
dne 11743
mp 89 2738 11744
intro 11745
gen 11746
mp 4694 11550 11747
intro 11748
dne 11749
mp 89 2738 11750
intro 11751
gen 11752
mp 6080 11534 11753
intro 11754
dne 11755
mp 89 2738 11756
intro 11757
gen 11758
mp 11530 11533 11759
intro 11760
dne 11761
intro 11762
dne 11763
intro 11764
gen 11765
mp 1981 11528 11766
intro 11767
spec 1501 1 2738
imp 451 1446
imp 121 11770
spec 214 5 2738
spec 11771 51 11772
imp 303 89
imp 1253 89
imp 11775 1296
spec 490 51 2738
spec 11776 5 11777
= 1717 252
imp 11779 89
all 11780
imp 11781 89
spec 181 127 2738
* 112 216
+ 11784 1
= 11785 252
imp 11786 89
all 11787
imp 11788 89
= 1717 11784
imp 11790 89
all 11791
imp 11792 89
* 127 216
= 2332 11794
imp 11795 89
all 11796
imp 11797 89
+ 11794 1
= 11799 5
imp 11800 89
all 11801
imp 11802 89
imp 11803 4925
imp 11798 11804
= 4380 17
imp 11806 89
all 11807
imp 11808 89
= 4380 5
imp 11810 89
all 11811
imp 11812 89
imp 108 11813
imp 11809 11814
all 11815
* 17 216
spec 125 420 2738
spec 11816 11817 11818
spec 11805 127 11819
= 4734 1
+ 17 17
= 1 11784
= 11784 1
+ 51 51
* 17 11825
* 112 11825
= 11827 1
* 17 51
+ 11829 11829
* 112 51
+ 11831 11831
= 11832 1
+ 17 11829
+ 112 11831
= 11835 113
spec 53 17 2738
refl 11834
law 11838
subst 11836 11829 17 11837 11839
+ 1 11831
= 11832 11841
refl 11830
law 11843
subst 11842 11829 17 11837 11844
subst 11833 11834 11822 11840 11845
* 112 304
+ 11831 882
= 11847 11848
* 127 8
+ 1439 6561
= 11850 11851
all 11852
spec 74 17 2738
spec 11853 51 11854
spec 11849 51 11855
subst 11828 11830 11822 11846 11856
= 11784 882
= 1 11825
= 11825 1
+ 51 0
s 11861
= 11862 193
add0 51
law 11864
refl 11862
law 11866
subst 11863 11861 51 11865 11867
addS 51 0
law 11869
subst 11860 11862 216 11868 11870
refl 11825
law 11872
subst 11859 11825 216 11871 11873
refl 11817
law 11875
subst 11858 216 11825 11874 11876
subst 11824 11826 11822 11857 11877
subst 11823 11817 11822 11878 11876
* 11825 17
* 11825 112
= 11881 1
+ 5046 5046
+ 4956 4956
= 11884 1
+ 17 5046
+ 112 4956
= 11887 113
refl 11886
law 11889
subst 11888 5046 17 3106 11890
+ 1 4956
= 11884 11892
refl 11883
law 11894
subst 11893 5046 17 3106 11895
subst 11885 11886 11822 11891 11896
* 11825 1
+ 55 55
= 11898 11899
* 10005 1
+ 55 59
= 11901 11902
all 11903
spec 80 51 2738
spec 11904 51 11905
spec 11900 17 11906
subst 11882 11883 11822 11897 11907
= 4734 798
refl 4739
law 11910
subst 11909 216 11825 11874 11911
subst 11821 11880 11822 11908 11912
subst 11821 11822 11817 11879 11913
= 1 4734
subst 11915 4739 11822 11913 11911
subst 11824 11822 4739 11916 11878
= 169 2277
imp 11918 89
all 11919
imp 11920 89
imp 11921 1876
all 11922
all 11923
* 252 216
s 11925
+ 11926 1
s 748
* 11928 5
s 11929
= 11927 11930
imp 11931 89
all 11932
imp 11933 89
* 1 11930
+ 11935 11925
= 17 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11934 11941
imp 11942 89
imp 11943 89
imp 11924 11944
imp 11945 89
imp 11946 89
imp 232 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
= 563 420
imp 11956 89
all 11957
imp 11958 89
imp 1855 2074
= 330 11602
imp 11961 89
all 11962
imp 11963 89
+ 11607 112
= 17 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11964 11970
imp 11971 89
imp 11972 89
imp 11600 11973
imp 11974 89
imp 11975 89
imp 232 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 11683
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 2307 11989
imp 1860 11990
imp 11991 89
imp 2303 11992
imp 11993 89
imp 11994 89
imp 11960 11995
imp 11996 89
= 1717 531
imp 11998 89
all 11999
imp 12000 89
= 169 2020
imp 12002 89
all 12003
imp 12004 89
imp 12005 1876
all 12006
all 12007
s 4379
* 12009 5
s 12010
= 330 12011
imp 12012 89
all 12013
imp 12014 89
* 1 12011
+ 12016 112
= 17 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 12015 12022
imp 12023 89
imp 12024 89
imp 12008 12025
imp 12026 89
imp 12027 89
imp 232 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 4925
imp 12001 12037
imp 11997 12038
imp 1860 12039
imp 1855 2051
= 330 2334
imp 12042 89
all 12043
imp 12044 89
+ 2339 112
= 17 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 12045 12051
imp 12052 89
imp 12053 89
imp 2331 12054
imp 12055 89
imp 12056 89
imp 232 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
= 8 400
imp 12066 89
all 12067
imp 12068 89
= 2278 1861
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12069 12074
imp 12075 89
imp 12076 89
imp 12065 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 2056 12082
imp 1860 12083
imp 12084 89
imp 2052 12085
imp 12086 89
imp 12087 89
imp 12041 12088
imp 12089 89
imp 1890 11813
imp 4921 12091
imp 12090 12092
imp 1860 12093
all 12094
imp 1855 505
imp 3179 505
imp 1914 1701
imp 12098 89
imp 12099 89
imp 232 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
= 8 511
imp 12109 89
all 12110
imp 12111 89
= 2021 1861
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12112 12117
imp 12118 89
imp 12119 89
imp 12108 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 3184 12125
imp 1860 12126
imp 12127 89
imp 12097 12128
imp 12129 89
imp 12130 89
imp 12096 12131
imp 12132 89
= 2278 5
imp 12134 89
all 12135
imp 12136 89
imp 1890 12137
imp 1742 12138
imp 12133 12139
imp 1860 12140
all 12141
all 12142
= 1717 1861
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 1716 12148
imp 12149 89
imp 12150 89
imp 12108 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 945 12156
imp 1860 12157
imp 12158 89
imp 1668 12159
imp 12160 89
imp 12161 89
imp 12096 12162
imp 12163 89
imp 1890 1746
imp 1742 12165
imp 12164 12166
imp 1860 12167
all 12168
all 12169
all 12170
spec 1770 216 2738
spec 12171 127 12172
spec 12143 112 12173
spec 12095 329 12174
spec 12040 11817 12175
mp 1860 12176 5070
mp 11671 12177 2738
spec 92 329 2738
mp 11959 12178 12179
s 11784
+ 12181 1
= 12182 12011
imp 12183 89
all 12184
imp 12185 89
+ 12016 11784
= 17 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12186 12192
imp 12193 89
imp 12194 89
imp 12008 12195
imp 12196 89
imp 12197 89
imp 232 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 6076 12206
imp 752 1876
all 12208
all 12209
= 12182 758
imp 12211 89
all 12212
imp 12213 89
+ 763 11784
= 17 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12214 12220
imp 12221 89
imp 12222 89
imp 12210 12223
imp 12224 89
imp 12225 89
imp 232 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 1890 12234
all 12235
spec 1248 216 2738
spec 12236 112 12237
spec 12207 17 12238
mp 1938 12239 2738
mp 11955 12180 12240
subst 4925 11817 4739 11917 12241
subst 4925 4739 11817 11914 12242
mp 11793 11820 12243
imp 303 11789
imp 11789 303
imp 12246 89
imp 12245 12247
= 1440 395
imp 12249 89
all 12250
imp 12251 89
imp 451 12252
imp 12252 451
imp 12254 89
imp 12253 12255
imp 12256 89
imp 11590 12257
imp 945 12258
= 9567 309
imp 12260 89
all 12261
imp 12262 89
imp 204 12263
imp 12263 204
imp 12265 89
imp 12264 12266
imp 12267 89
imp 11638 12268
imp 1647 12269
all 12270
all 5402
imp 12272 89
imp 204 12273
imp 12273 204
imp 12275 89
imp 12274 12276
imp 12277 89
imp 2631 12278
imp 499 12279
all 12280
all 12281
spec 1827 127 2738
spec 12282 17 12283
spec 12271 5 12284
spec 12259 216 12285
imp 6076 308
spec 9739 112 9742
spec 12287 17 12288
mp 1938 12289 2738
mp 499 12286 12290
mp 1949 12291 2738
mp 12245 2738 2738
intro 12293
intro 12294
mp 12248 12292 12295
intro 12296
dne 12297
mp 303 12298 2738
mp 11789 12244 12299
mp 11782 11783 12300
intro 12301
mp 11774 11778 12302
mp 296 11773 12303
+ 11831 1
= 12305 252
imp 12306 89
all 12307
imp 12308 89
imp 387 12309
imp 12309 387
imp 12311 89
imp 12310 12312
spec 12259 51 12285
mp 499 12314 12290
mp 1949 12315 2738
mp 12311 2738 2738
intro 12317
intro 12318
mp 12313 12316 12319
intro 12320
dne 12321
= 113 252
imp 12323 89
all 12324
imp 12325 89
= 12305 112
imp 12327 89
all 12328
imp 12329 89
* 127 51
+ 12331 1
= 12332 127
imp 12333 89
all 12334
imp 12335 89
= 12332 5
imp 12337 89
all 12338
imp 12339 89
imp 1117 12340
imp 12336 12341
+ 10228 1
= 12343 17
imp 12344 89
all 12345
imp 12346 89
= 12343 5
imp 12348 89
all 12349
imp 12350 89
imp 108 12351
imp 12347 12352
all 12353
spec 125 11829 2738
spec 12354 17 12355
spec 12342 127 12356
= 11829 17
= 11831 1
imp 12359 12340
spec 110 11829 2738
spec 12360 17 12361
mp 12358 12362 11837
mp 12330 12357 12363
= 1661 252
imp 12365 89
all 12366
imp 12367 89
= 128 395
imp 12369 89
all 12370
imp 12371 89
= 10223 5
imp 12373 89
all 12374
imp 12375 89
imp 12376 1117
imp 12372 12377
= 1661 17
imp 12379 89
all 12380
imp 12381 89
imp 108 5038
imp 12382 12383
all 12384
spec 125 17 2738
spec 12385 127 12386
spec 12378 127 12387
imp 6076 11650
imp 12368 12389
imp 11997 12390
imp 2307 12391
= 25 395
imp 12393 89
all 12394
imp 12395 89
imp 1890 11675
imp 12396 12397
imp 12090 12398
imp 2056 12399
all 12400
imp 1890 12069
imp 956 12402
imp 12133 12403
imp 3184 12404
all 12405
all 12406
imp 1890 562
imp 956 12408
imp 12164 12409
imp 945 12410
all 12411
all 12412
all 12413
spec 1849 216 2738
spec 12414 127 12415
spec 12407 112 12416
spec 12401 112 12417
spec 12392 17 12418
= 0 127
imp 12420 89
= 2 252
imp 12422 89
all 12423
imp 12424 89
spec 5080 127 5081
spec 97 127 2738
mp 12425 12426 12427
subst 191 0 127 2738 5086
mp 2074 2738 12429
intro 12430
mp 12421 12428 12431
mp 1647 12419 12432
mp 11671 12433 2738
mp 5034 12434 5092
mp 1938 12435 2738
mp 12326 12388 12436
= 127 127
imp 4453 12376
spec 110 127 2738
spec 12439 127 12440
refl 127
law 12442
mp 12438 12441 12443
mp 12368 12437 12444
mp 12326 12364 12445
mp 12309 12322 12446
mp 387 12304 12447
subst 6110 5 51 12448 2738
mp 1500 11769 12449
intro 12450
intro 12451
intro 12452
gen 12453
gen 12454
gen 12455
intro 12456
intro 12457
gen 12458
gen 12459
mp 1972 11768 12460
intro 12461
imp 1665 89
= 217 395
imp 12464 89
all 12465
imp 12466 89
= 10223 51
imp 12468 89
all 12469
imp 12470 89
imp 12471 1667
* 5 2154
s 12473
+ 12474 1
= 12475 258
imp 12476 89
all 12477
imp 12478 89
+ 263 12473
= 127 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12479 12485
imp 12486 89
imp 251 12487
imp 6046 12488
all 12489
all 12490
imp 12491 6065
imp 12492 89
imp 12493 89
imp 232 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
= 2332 310
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 11650 12507
imp 12508 89
imp 12509 89
imp 12502 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 1647 12515
imp 12467 12516
imp 12517 89
imp 6191 12518
imp 12519 89
imp 12520 89
imp 12472 12521
imp 12522 89
= 113 127
imp 12524 89
all 12525
imp 12526 89
imp 510 1685
all 12528
all 12529
imp 12530 547
imp 12531 89
imp 12532 89
imp 232 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 1716
imp 12527 12542
imp 12523 12543
imp 1647 12544
imp 12467 12545
= 217 309
imp 12547 89
all 12548
imp 12549 89
= 10298 51
imp 12551 89
all 12552
imp 12553 89
imp 12554 2074
* 5 2012
s 12556
+ 12557 1
= 12558 258
imp 12559 89
all 12560
imp 12561 89
+ 263 12556
= 127 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12562 12568
imp 12569 89
imp 251 12570
imp 11597 12571
all 12572
all 12573
imp 12574 11973
imp 12575 89
imp 12576 89
imp 232 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
= 4380 401
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 11675 12590
imp 12591 89
imp 12592 89
imp 12585 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 2307 12598
imp 12550 12599
imp 12600 89
imp 2303 12601
imp 12602 89
imp 12603 89
imp 12555 12604
imp 12605 89
= 25 252
imp 12607 89
all 12608
imp 12609 89
imp 399 12488
all 12611
all 12612
imp 12613 436
imp 12614 89
imp 12615 89
imp 232 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 11650
imp 12610 12625
imp 12606 12626
imp 2307 12627
imp 12550 12628
all 12629
= 217 400
imp 12631 89
all 12632
imp 12633 89
= 10309 51
imp 12635 89
all 12636
imp 12637 89
imp 12638 505
* 5 2160
s 12640
+ 12641 1
= 12642 258
imp 12643 89
all 12644
imp 12645 89
+ 263 12640
= 127 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12646 12652
imp 12653 89
imp 251 12654
imp 1605 12655
all 12656
all 12657
imp 12658 1701
imp 12659 89
imp 12660 89
imp 232 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
= 2278 512
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 12069 12674
imp 12675 89
imp 12676 89
imp 12669 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 2056 12682
imp 12634 12683
imp 12684 89
imp 10726 12685
imp 12686 89
imp 12687 89
imp 12639 12688
imp 12689 89
imp 399 12571
all 12691
all 12692
imp 12693 436
imp 12694 89
imp 12695 89
imp 232 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 11675
imp 956 12705
imp 12690 12706
imp 2056 12707
imp 12634 12708
all 12709
all 12710
= 217 511
imp 12712 89
all 12713
imp 12714 89
= 10322 51
imp 12716 89
all 12717
imp 12718 89
imp 12719 505
* 5 2756
s 12721
+ 12722 1
= 12723 258
imp 12724 89
all 12725
imp 12726 89
+ 263 12721
= 127 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12727 12733
imp 12734 89
imp 251 12735
imp 1605 12736
all 12737
all 12738
imp 12739 1701
imp 12740 89
imp 12741 89
imp 232 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
= 1717 1670
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 1716 12755
imp 12756 89
imp 12757 89
imp 12750 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 945 12763
imp 12715 12764
imp 12765 89
imp 1668 12766
imp 12767 89
imp 12768 89
imp 12720 12769
imp 12770 89
imp 399 12655
all 12772
all 12773
imp 12774 436
imp 12775 89
imp 12776 89
imp 232 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 562
imp 956 12786
imp 12771 12787
imp 945 12788
imp 12715 12789
all 12790
all 12791
all 12792
spec 1837 127 2738
spec 12793 112 12794
spec 12711 17 12795
spec 12630 5 12796
spec 12546 1 12797
imp 12376 89
imp 12799 6195
spec 486 127 2738
spec 12800 51 12801
mp 12463 12802 2738
mp 1660 12798 12803
mp 945 12804 2738
mp 1738 12805 2738
mp 956 12806 2738
mp 1554 12807 2738
mp 562 2738 12808
intro 12809
imp 236 527
all 12811
all 12812
imp 12813 343
imp 12814 89
imp 12815 89
imp 232 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 236 1685
all 12825
all 12826
imp 12827 343
imp 12828 89
imp 12829 89
imp 232 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 721
spec 723 127 2738
spec 12839 1 12840
imp 1069 1685
all 12842
all 12843
* 329 5
s 12845
= 563 12846
imp 12847 89
all 12848
imp 12849 89
* 1 12846
+ 12851 127
= 17 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 12850 12857
imp 12858 89
imp 12859 89
imp 12844 12860
imp 12861 89
imp 12862 89
imp 232 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
= 25 0
imp 12872 89
all 12873
imp 12874 89
spec 1839 5 2738
imp 12471 191
imp 12624 12510
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 1647 12882
imp 12467 12883
imp 12884 89
imp 2804 12885
imp 12886 89
imp 12887 89
imp 12877 12888
imp 12889 89
imp 12890 191
imp 12471 12891
imp 12554 191
= 330 401
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 451 12898
imp 12899 89
imp 12900 89
imp 12704 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 387 12906
imp 12550 12907
imp 12908 89
imp 394 12909
imp 12910 89
imp 12911 89
imp 12893 12912
imp 12913 89
imp 12914 191
imp 12554 12915
all 12916
spec 1844 127 2738
spec 12917 112 12918
spec 12892 17 12919
mp 1665 12920 2738
mp 1738 12921 2738
subst 121 17 0 12922 2738
mp 12875 12876 12923
subst 12871 5 0 12924 2738
mp 12824 12841 12925
subst 1950 1 51 12926 6486
subst 1716 51 1 12927 2738
mp 562 2738 12928
intro 12929
mp 12463 12810 12930
intro 12931
dne 12932
intro 12933
intro 12934
intro 12935
intro 12936
gen 12937
gen 12938
gen 12939
gen 12940
gen 12941
mp 1850 12462 12942
intro 12943
mp 392 2738 2738
intro 12945
intro 12946
mp 472 2738 12947
intro 12948
dne 12949
mp 391 12950 2738
intro 12951
intro 12952
gen 12953
gen 12954
gen 12955
mp 1845 12944 12956
intro 12957
spec 214 1 2738
spec 213 0 12959
mp 1306 12960 2738
mp 97 12961 4659
intro 12962
gen 12963
mp 1840 12958 12964
intro 12965
imp 12890 12882
imp 1647 12967
imp 12467 12968
imp 12914 12906
imp 387 12970
imp 12550 12971
all 12972
spec 478 127 2738
spec 12973 112 12974
spec 12969 17 12975
mp 1660 12976 2738
mp 945 12977 2738
mp 1738 12978 2738
= 128 17
imp 12980 89
all 12981
imp 12982 89
imp 108 1117
imp 12983 12984
all 12985
spec 125 5 2738
spec 12986 1 12987
spec 123 127 12988
imp 12530 1523
imp 12990 89
imp 12991 89
imp 232 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
= 128 252
imp 13001 89
all 13002
imp 13003 89
imp 1605 12488
all 13005
all 13006
imp 13007 1927
imp 13008 89
imp 13009 89
imp 232 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 12502 121
imp 13018 13019
imp 13004 13020
imp 2056 13021
= 1661 395
imp 13023 89
all 13024
imp 13025 89
imp 6046 12571
all 13027
all 13028
= 563 6051
imp 13030 89
all 13031
imp 13032 89
+ 6056 127
= 17 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13033 13039
imp 13040 89
imp 13041 89
imp 13029 13042
imp 13043 89
imp 13044 89
imp 232 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 12585 108
imp 13053 13054
imp 13026 13055
imp 3184 13056
all 13057
= 10223 112
imp 13059 89
all 13060
imp 13061 89
imp 11597 12655
all 13063
all 13064
= 563 11602
imp 13066 89
all 13067
imp 13068 89
+ 11607 127
= 17 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
imp 13077 89
imp 13065 13078
imp 13079 89
imp 13080 89
imp 232 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 510 12655
all 13090
all 13091
imp 13092 547
imp 13093 89
imp 13094 89
imp 232 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 108
imp 13089 13104
imp 13062 13105
imp 3307 13106
all 13107
all 13108
imp 12739 1624
imp 13110 89
imp 13111 89
imp 232 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 510 12736
all 13121
all 13122
imp 13123 547
imp 13124 89
imp 13125 89
imp 232 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 108
imp 13120 13135
imp 132 13136
imp 3459 13137
all 13138
all 13139
all 13140
spec 1655 252 2738
spec 13141 17 13142
spec 13109 112 13143
spec 13058 5 13144
spec 13022 1 13145
imp 1253 308
imp 1483 13147
imp 108 308
imp 387 13149
all 13150
spec 125 51 2738
spec 13151 216 13152
spec 13148 252 13153
spec 102 51 2738
mp 1483 13154 13155
mp 12467 13156 2738
mp 2307 13146 13157
mp 12527 13158 2738
mp 13000 13159 2738
mp 1712 13160 2738
mp 108 12989 13161
mp 1716 13162 2738
intro 13163
mp 1721 2738 2738
intro 13165
intro 13166
mp 1723 2738 13167
intro 13168
dne 13169
mp 1721 13164 13170
intro 13171
mp 1716 2738 2738
intro 13173
intro 13174
mp 1723 2738 13175
intro 13176
dne 13177
mp 1716 13172 13178
intro 13179
mp 1724 2738 2738
intro 13181
intro 13182
mp 1726 2738 13183
intro 13184
dne 13185
mp 1724 13180 13186
intro 13187
mp 1712 2738 2738
intro 13189
intro 13190
mp 1726 2738 13191
intro 13192
dne 13193
mp 1712 13188 13194
intro 13195
mp 1727 13196 2738
mp 12610 2738 13197
intro 13198
gen 13199
mp 1729 12979 13200
intro 13201
dne 13202
intro 13203
intro 13204
intro 13205
intro 13206
intro 13207
gen 13208
gen 13209
gen 13210
gen 13211
gen 13212
mp 1838 12966 13213
intro 13214
all 1363
imp 13216 89
= 1813 934
imp 13218 89
all 13219
imp 13220 89
= 147 1429
imp 13222 89
all 13223
imp 13224 89
= 2360 5
imp 13226 89
all 13227
imp 13228 89
= 147 5
imp 13230 89
all 13231
imp 13232 89
imp 13229 13233
imp 13225 13234
= 11369 17
imp 13236 89
all 13237
imp 13238 89
= 11369 5
imp 13240 89
all 13241
imp 13242 89
imp 108 13243
imp 13239 13244
all 13245
spec 125 70 2738
spec 13246 69 13247
spec 13235 112 13248
= 113 112
imp 13250 89
all 13251
imp 13252 89
= 147 1439
imp 13254 89
all 13255
imp 13256 89
imp 108 13257
imp 5034 13258
= 8249 9566
imp 13260 89
all 13261
imp 13262 89
imp 108 13263
imp 12368 13264
all 13265
* 395 17
+ 13267 1
= 13268 148
imp 13269 89
all 13270
imp 13271 89
imp 108 13272
imp 13062 13273
all 13274
all 13275
spec 157 17 2738
spec 13276 17 13277
spec 13266 1 13278
spec 13259 5 13279
spec 92 17 2738
mp 13253 13280 13281
mp 204 13282 2738
mp 13221 13249 13283
imp 1444 89
all 13285
imp 13286 89
imp 945 13287
imp 13288 89
imp 2213 13289
imp 13290 89
all 1442
imp 13292 89
imp 13291 13293
= 1343 395
imp 13295 89
imp 1000 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 387 13301
imp 13302 89
imp 394 13303
imp 13304 89
all 13296
imp 13306 89
imp 13305 13307
all 13308
spec 1789 112 2738
spec 13309 17 13310
spec 13294 5 13311
mp 1372 13312 2738
mp 13217 13284 13313
intro 13314
mp 1818 2738 13315
= 563 127
imp 13317 89
all 13318
imp 13319 89
spec 181 112 2738
= 563 148
imp 13322 89
all 13323
imp 13324 89
= 1717 146
imp 13326 89
all 13327
imp 13328 89
imp 13233 4915
imp 13329 13330
spec 4928 70 4929
spec 13331 112 13332
* 112 168
+ 13334 1
= 13335 148
imp 13336 89
all 13337
imp 13338 89
= 563 13334
imp 13340 89
all 13341
imp 13342 89
* 127 329
= 1717 13344
imp 13345 89
all 13346
imp 13347 89
+ 13344 1
= 13349 5
imp 13350 89
all 13351
imp 13352 89
imp 13353 4915
imp 13348 13354
spec 4928 1803 4929
spec 13355 70 13356
* 127 6
= 1717 13358
imp 13359 89
all 13360
imp 13361 89
imp 13291 13362
imp 945 13363
= 2332 1803
imp 13365 89
all 13366
imp 13367 89
imp 13305 13368
imp 387 13369
all 13370
spec 1811 112 2738
spec 13371 17 13372
spec 13364 5 13373
mp 499 13374 2738
mp 1372 13375 2738
mp 13343 13357 13376
= 13349 1439
imp 13378 89
all 13379
imp 13380 89
imp 4651 13381
imp 5034 13382
spec 13266 6 13278
spec 13383 1 13384
mp 13253 13385 13281
imp 204 89
spec 486 1 2738
spec 485 5 13388
mp 13387 13389 2738
mp 186 13386 13390
mp 13339 13377 13391
mp 13325 13333 13392
mp 1817 13393 2738
mp 13320 13321 13394
intro 13395
dne 13396
intro 13397
mp 1819 13316 13398
intro 13399
intro 13400
intro 13401
gen 13402
gen 13403
gen 13404
gen 13405
mp 1828 13215 13406
intro 13407
mp 1378 2738 2738
intro 13409
intro 13410
mp 1380 2738 13411
intro 13412
dne 13413
mp 387 13414 2738
+ 5 934
s 13416
+ 13417 1
= 13418 13334
imp 13419 89
all 13420
imp 13421 89
= 563 13417
imp 13423 89
all 13424
imp 13425 89
+ 17 1429
s 13427
= 1717 13428
imp 13429 89
all 13430
imp 13431 89
+ 13428 1
= 13433 5
imp 13434 89
all 13435
imp 13436 89
imp 13437 4915
imp 13432 13438
+ 1 69
s 13440
spec 4928 13441 4929
spec 13439 1803 13442
= 329 13441
spec 4962 13441 4963
= 420 193
= 1020 1
+ 1 1307
= 1 13416
= 13416 8
= 882 798
spec 66 17 2738
spec 13451 5 13452
refl 13440
law 13454
subst 13450 69 1307 13453 13455
subst 13449 13440 13448 13456 13455
+ 1307 1
+ 1 9126
= 9127 13459
spec 15 1307 2738
spec 13460 1 13461
= 1020 13
refl 1343
law 13464
subst 13463 69 1307 13453 13465
subst 13447 13458 13448 13462 13466
subst 13447 13448 13440 13457 13467
= 1 1020
subst 13469 1343 112 2738 13465
subst 4888 1343 13440 13468 13470
refl 329
law 13472
subst 13446 112 13440 13471 13473
mp 13444 13445 13474
mp 13426 13443 13475
+ 112 934
+ 13477 1
= 13478 13334
imp 13479 89
all 13480
imp 13481 89
= 13418 13477
imp 13483 89
all 13484
imp 13485 89
+ 127 1429
= 13433 13487
imp 13488 89
all 13489
imp 13490 89
+ 13487 1
= 13492 5
imp 13493 89
all 13494
imp 13495 89
imp 13496 13437
imp 13491 13497
+ 112 2250
s 13499
+ 13500 1
= 13501 17
imp 13502 89
all 13503
imp 13504 89
= 13501 5
imp 13506 89
all 13507
imp 13508 89
imp 108 13509
imp 13505 13510
all 13511
+ 17 69
spec 125 13441 2738
spec 13512 13513 13514
spec 13498 1803 13515
= 1361 934
imp 13517 89
all 13518
imp 13519 89
+ 127 5
= 13433 13521
imp 13522 89
all 13523
imp 13524 89
imp 13229 13525
imp 6560 13526
+ 112 17
s 13528
+ 13529 1
= 13530 1037
imp 13531 89
all 13532
imp 13533 89
imp 108 13534
imp 1428 13535
all 13536
spec 1801 1 2738
spec 1800 17 13538
spec 13537 69 13539
spec 13527 69 13540
mp 1000 13541 2738
spec 92 69 2738
mp 13520 13542 13543
mp 13486 13516 13544
= 13513 1803
= 13477 1
imp 13547 13496
spec 110 13513 2738
spec 13548 1803 13549
+ 1307 17
= 1 13334
= 13334 1
* 17 10005
+ 51 17
* 112 13555
= 13556 1
+ 17 1307
+ 1 112
= 113 13559
spec 15 17 2738
spec 13560 1307 13561
+ 11829 69
+ 11831 934
= 13564 1
= 13477 113
refl 13513
law 13567
subst 13566 69 1307 13453 13568
+ 1 934
= 13564 13570
refl 13563
law 13572
subst 13571 11829 17 11837 13573
subst 13565 13513 13558 13569 13574
spec 11849 5 11855
subst 13557 13563 13558 13575 13576
subst 13557 13558 13551 13562 13577
= 13334 882
refl 1803
law 13580
subst 13579 6 10005 10047 13581
subst 13553 13554 13551 13578 13582
subst 13552 1803 13551 13583 13581
subst 13547 13558 13551 13562 13569
subst 13547 13551 1803 13584 13585
mp 13546 13550 13586
mp 13482 13545 13587
mp 13422 13476 13588
intro 13589
mp 1344 2738 2738
intro 13591
intro 13592
mp 1346 2738 13593
intro 13594
dne 13595
mp 1344 13590 13596
intro 13597
mp 1000 2738 2738
intro 13599
intro 13600
mp 1346 2738 13601
intro 13602
dne 13603
mp 1000 13598 13604
intro 13605
mp 1347 13606 2738
mp 13343 2738 13607
intro 13608
gen 13609
mp 1349 13415 13610
intro 13611
dne 13612
intro 13613
intro 13614
gen 13615
gen 13616
gen 13617
mp 1812 13408 13618
intro 13619
+ 420 17
+ 13621 1
= 13622 135
imp 13623 89
all 13624
imp 13625 89
= 1792 13621
imp 13627 89
all 13628
imp 13629 89
+ 252 112
s 13631
+ 13632 1
+ 531 112
= 13633 13634
imp 13635 89
all 13636
imp 13637 89
+ 13634 1
= 13639 5
imp 13640 89
all 13641
imp 13642 89
= 13633 5
imp 13644 89
all 13645
imp 13646 89
imp 13643 13647
imp 13638 13648
+ 1567 1
= 13650 17
imp 13651 89
all 13652
imp 13653 89
= 13650 5
imp 13655 89
all 13656
imp 13657 89
imp 108 13658
imp 13654 13659
all 13660
+ 329 5
s 135
spec 125 13663 2738
spec 13661 13662 13664
spec 13649 25 13665
= 13663 13662
= 1791 1
imp 13668 13647
spec 110 13663 2738
spec 13669 13662 13670
= 1 13621
s 128
= 563 13673
spec 11 112 2738
spec 13674 5 13675
refl 13662
law 13677
subst 13672 13662 13663 13676 13678
mp 13667 13671 13679
mp 13630 13666 13680
= 1717 127
imp 13682 89
all 13683
imp 13684 89
= 13639 13521
imp 13686 89
all 13687
imp 13688 89
imp 121 13689
imp 13685 13690
= 2332 252
imp 13692 89
all 13693
imp 13694 89
+ 748 17
+ 13696 1
= 13697 1037
imp 13698 89
all 13699
imp 13700 89
imp 108 13701
imp 13695 13702
all 13703
= 4380 112
imp 13705 89
all 13706
imp 13707 89
+ 4379 17
+ 13709 1
= 13710 135
imp 13711 89
all 13712
imp 13713 89
imp 108 13714
imp 13708 13715
all 13716
all 13717
spec 144 329 2738
spec 13718 17 13719
spec 13704 5 13720
spec 13691 1 13721
mp 840 13722 2738
mp 108 13723 2738
mp 13626 13681 13724
intro 13725
intro 13726
gen 13727
gen 13728
gen 13729
gen 13730
mp 1802 13620 13731
intro 13732
imp 1400 89
all 13734
imp 393 4699
= 1408 252
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 292 13741
imp 13742 89
imp 387 13743
imp 13744 89
imp 13736 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
spec 1423 17 2738
spec 13750 5 13751
spec 1363 1 2738
imp 1667 4699
= 6574 252
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 1360 13759
imp 13760 89
imp 945 13761
imp 13762 89
imp 13754 13763
imp 13764 89
imp 13765 1362
imp 2371 13766
= 8249 395
imp 13768 89
imp 6195 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 1647 13774
imp 13775 89
imp 8247 13776
imp 13777 89
imp 2074 4714
= 9852 395
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 1438 13784
imp 13785 89
imp 1647 13786
imp 13787 89
imp 13779 13788
imp 13789 89
imp 13790 1441
imp 13778 13791
all 13792
= 1361 309
imp 13794 89
imp 1360 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 499 13800
imp 13801 89
imp 506 13802
imp 13803 89
imp 505 4793
= 1389 309
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 1000 13810
imp 13811 89
imp 499 13812
imp 13813 89
imp 13805 13814
imp 13815 89
imp 13816 13295
imp 13804 13817
all 13818
all 13819
spec 1783 112 2738
spec 13820 17 13821
spec 13793 5 13822
spec 13767 1 13823
mp 1372 13824 2738
mp 1400 13825 2738
mp 1344 13753 13826
intro 13827
mp 13217 2738 13828
intro 13829
gen 13830
mp 13735 13752 13831
intro 13832
dne 13833
intro 13834
gen 13835
gen 13836
gen 13837
mp 1790 13733 13838
intro 13839
imp 13765 1365
imp 2371 13841
imp 945 13842
imp 13790 1444
imp 13778 13844
imp 1647 13845
all 13846
imp 13816 13298
imp 13804 13848
imp 499 13849
all 13850
all 13851
spec 1777 112 2738
spec 13852 17 13853
spec 13847 5 13854
spec 13843 1 13855
mp 499 13856 11351
mp 1372 13857 2738
mp 1400 13858 2738
mp 1346 13859 13593
intro 13860
dne 13861
mp 1344 2738 13862
intro 13863
mp 1388 2738 2738
intro 13865
intro 13866
mp 1399 2738 13867
intro 13868
dne 13869
mp 505 13870 2738
spec 3 1 2738
= 934 1
* 0 5
= 934 10680
refl 69
law 13876
subst 13875 17 0 2738 13877
subst 13873 13874 0 10685 13878
subst 13463 69 0 13879 13465
subst 13447 2 1 13872 13880
subst 13447 1 112 13871 13881
mp 1344 2738 13882
intro 13883
mp 3383 13864 13884
intro 13885
dne 13886
intro 13887
intro 13888
gen 13889
gen 13890
gen 13891
gen 13892
mp 1784 13840 13893
intro 13894
mp 499 11338 2738
= 1020 127
imp 13897 89
imp 6560 13898
imp 13899 89
= 6562 252
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 6560 13905
imp 13906 89
imp 1428 13902
imp 13908 89
= 6196 395
imp 13910 89
imp 6195 13911
imp 13912 89
imp 3353 89
imp 2559 13914
imp 3095 1447
imp 13916 89
imp 9571 13917
imp 11368 13918
spec 11397 1 11451
spec 13919 17 13920
mp 11359 13921 2738
mp 13909 13922 2738
mp 3353 2738 2738
intro 13924
intro 13925
mp 13915 13923 13926
intro 13927
dne 13928
subst 13913 5 17 13929 2738
intro 13930
mp 1428 2738 2738
mp 13901 13932 2738
intro 13933
mp 13909 13931 13934
mp 1434 2738 13935
intro 13936
gen 13937
mp 13903 2738 13938
intro 13939
dne 13940
intro 13941
mp 13904 2738 2738
intro 13943
intro 13944
mp 13906 2738 13945
intro 13946
dne 13947
mp 13904 13942 13948
intro 13949
mp 6560 2738 2738
intro 13951
intro 13952
mp 13906 2738 13953
intro 13954
dne 13955
mp 6560 13950 13956
intro 13957
imp 1667 2121
imp 945 13907
imp 13960 89
imp 13959 13961
mp 13960 2738 2738
intro 13963
intro 13964
mp 13962 2738 13965
intro 13966
dne 13967
mp 945 13968 2738
mp 13907 13958 13969
intro 13970
mp 1362 13971 11480
intro 13972
mp 1360 13973 11488
intro 13974
mp 1365 13975 2738
mp 13900 2738 13976
intro 13977
gen 13978
mp 1367 13896 13979
intro 13980
dne 13981
intro 13982
intro 13983
intro 13984
gen 13985
gen 13986
gen 13987
gen 13988
mp 1778 13895 13989
intro 13990
imp 562 89
spec 485 112 13388
= 330 112
imp 13994 89
all 13995
imp 13996 89
spec 181 17 2738
imp 121 1746
imp 840 13999
= 1717 17
imp 14001 89
all 14002
imp 14003 89
imp 108 4915
imp 14004 14005
all 14006
spec 125 168 2738
spec 14007 5 14008
spec 14000 17 14009
mp 1742 14010 2738
imp 1716 12527
imp 12541 14012
imp 12523 14013
imp 12467 14014
imp 11650 12610
imp 12624 14016
imp 12606 14017
imp 12550 14018
all 14019
imp 11675 956
imp 12704 14021
imp 12690 14022
imp 12634 14023
all 14024
all 14025
imp 12785 1757
imp 12771 14027
imp 12715 14028
all 14029
all 14030
all 14031
spec 1764 127 2738
spec 14032 112 14033
spec 14026 17 14034
spec 14020 5 14035
spec 14015 1 14036
mp 1660 14037 2738
mp 1738 14038 2738
mp 1554 14039 2738
mp 562 14040 2738
mp 956 14011 14041
mp 13997 13998 14042
intro 14043
mp 13992 13993 14044
intro 14045
intro 14046
intro 14047
intro 14048
gen 14049
gen 14050
gen 14051
gen 14052
gen 14053
mp 1771 13991 14054
intro 14055
imp 1742 89
imp 1746 89
imp 14058 562
spec 490 17 2738
spec 14059 5 14060
spec 4928 1 4929
spec 14006 112 14062
imp 12541 4915
imp 840 14064
imp 12523 14065
imp 1647 14066
imp 12467 14067
imp 12624 4925
imp 14004 14069
imp 12606 14070
imp 2307 14071
imp 12550 14072
all 14073
imp 12704 11813
imp 1742 14075
imp 12690 14076
imp 2056 14077
imp 12634 14078
all 14079
all 14080
imp 12785 1746
imp 1742 14082
imp 12771 14083
imp 945 14084
imp 12715 14085
all 14086
all 14087
all 14088
spec 1755 127 2738
spec 14089 112 14090
spec 14081 17 14091
spec 14074 5 14092
spec 14068 1 14093
mp 1660 14094 2738
spec 13151 1 13152
spec 13150 112 14096
imp 12541 308
imp 12624 308
all 14099
spec 835 127 2738
spec 13148 127 13153
mp 1483 14102 13155
mp 1660 14103 2738
mp 1647 14101 14104
spec 14100 5 14105
spec 14098 1 14106
mp 1554 14107 2738
mp 308 14097 14108
mp 562 14109 2738
mp 945 14095 14110
mp 1738 14111 2738
mp 1742 14112 2738
mp 1554 14113 2738
mp 1746 14063 14114
mp 562 14115 2738
mp 13320 13321 14116
intro 14117
mp 14057 14061 14118
intro 14119
intro 14120
intro 14121
intro 14122
gen 14123
gen 14124
gen 14125
gen 14126
gen 14127
mp 1765 14056 14128
intro 14129
= 10008 17
imp 14131 89
all 14132
imp 14133 89
= 2332 10011
imp 14135 89
all 14136
imp 14137 89
= 10013 5
imp 14139 89
all 14140
imp 14141 89
imp 14142 4925
imp 14138 14143
spec 11816 10000 11818
spec 14144 5 14145
mp 1721 14146 2738
imp 11921 1685
all 14148
all 14149
* 112 400
s 14151
+ 14152 1
= 14153 11930
imp 14154 89
all 14155
imp 14156 89
+ 11935 14151
= 17 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14157 14163
imp 14164 89
imp 14165 89
imp 14150 14166
imp 14167 89
imp 14168 89
imp 232 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 12005 12488
all 14178
all 14179
* 127 511
s 14181
+ 14182 1
= 14183 12011
imp 14184 89
all 14185
imp 14186 89
+ 12016 14181
= 17 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
imp 14195 89
imp 14180 14196
imp 14197 89
imp 14198 89
imp 232 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 13007 1701
imp 14208 89
imp 14209 89
imp 232 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 14142
imp 14207 14219
imp 13685 14220
imp 2056 14221
= 169 2022
imp 14223 89
all 14224
imp 14225 89
imp 14226 12571
all 14227
all 14228
s 2277
* 14230 5
s 14231
= 563 14232
imp 14233 89
all 14234
imp 14235 89
* 1 14232
+ 14237 127
= 17 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14236 14243
imp 14244 89
imp 14245 89
imp 14229 14246
imp 14247 89
imp 14248 89
imp 232 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 13029 6065
imp 14258 89
imp 14259 89
imp 232 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 108
imp 14257 14269
imp 13695 14270
imp 3184 14271
all 14272
= 169 3238
imp 14274 89
all 14275
imp 14276 89
imp 14277 12655
all 14278
all 14279
s 2020
* 14281 5
s 14282
= 563 14283
imp 14284 89
all 14285
imp 14286 89
* 1 14283
+ 14288 127
= 17 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14287 14294
imp 14295 89
imp 14296 89
imp 14280 14297
imp 14298 89
imp 14299 89
imp 232 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 13104
imp 13708 14309
imp 3307 14310
all 14311
all 14312
spec 13141 329 13142
spec 14313 17 14314
spec 14273 10000 14315
spec 14222 5 14316
mp 2307 14317 13157
mp 840 14318 2738
* 112 511
s 14320
+ 14321 1
= 14322 12011
imp 14323 89
all 14324
imp 14325 89
+ 12016 14320
= 17 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14326 14332
imp 14333 89
imp 14334 89
imp 14180 14335
imp 14336 89
imp 14337 89
imp 232 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 12502 14346
imp 752 12571
all 14348
all 14349
* 112 1669
s 14351
+ 14352 1
= 14353 758
imp 14354 89
all 14355
imp 14356 89
+ 763 14351
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14357 14363
imp 14364 89
imp 14365 89
imp 14350 14366
imp 14367 89
imp 14368 89
imp 232 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 12704 14377
all 14378
spec 1248 252 2738
spec 14379 112 14380
spec 14347 1 14381
mp 1712 14382 2738
mp 14177 14319 14383
mp 13000 14384 2738
mp 14134 14147 14385
intro 14386
mp 1721 14387 13170
intro 14388
mp 1716 14389 13178
intro 14390
mp 1724 14391 13186
intro 14392
mp 1712 14393 13194
intro 14394
mp 1727 14395 2738
mp 14004 2738 14396
intro 14397
gen 14398
mp 1729 12979 14399
intro 14400
dne 14401
intro 14402
intro 14403
intro 14404
intro 14405
intro 14406
gen 14407
gen 14408
gen 14409
gen 14410
gen 14411
mp 1756 14130 14412
intro 14413
= 882 5
imp 14415 89
all 14416
imp 14417 89
imp 192 121
imp 14418 14419
spec 1509 5 2738
spec 14420 1 14421
= 1661 127
imp 14423 89
all 14424
imp 14425 89
imp 6046 1685
all 14427
all 14428
= 1717 6051
imp 14430 89
all 14431
imp 14432 89
+ 6056 252
= 17 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
imp 14441 89
imp 14429 14442
imp 14443 89
imp 14444 89
imp 232 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 1712 14418
imp 14453 14454
imp 14426 14455
= 10223 252
imp 14457 89
all 14458
imp 14459 89
imp 11597 12488
all 14461
all 14462
imp 14463 13078
imp 14464 89
imp 14465 89
imp 232 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 12502 1506
imp 14474 14475
imp 14460 14476
all 14477
= 10298 112
imp 14479 89
all 14480
imp 14481 89
imp 2328 12571
all 14483
all 14484
= 563 2334
imp 14486 89
all 14487
imp 14488 89
+ 2339 127
= 17 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
imp 14497 89
imp 14485 14498
imp 14499 89
imp 14500 89
imp 232 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 510 12571
all 14510
all 14511
imp 14512 547
imp 14513 89
imp 14514 89
imp 232 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 1506
imp 14509 14524
imp 14482 14525
all 14526
all 14527
imp 12658 1624
imp 14529 89
imp 14530 89
imp 232 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 13103 1506
imp 14539 14540
imp 132 14541
all 14542
all 14543
all 14544
spec 1642 127 2738
spec 14545 112 14546
spec 14528 17 14547
spec 14478 5 14548
spec 14456 1 14549
mp 132 14550 2738
mp 1635 14551 2738
mp 558 14552 2738
mp 1506 14422 14553
spec 11552 1 11553
imp 1712 308
mp 1647 14101 2738
spec 14100 17 14557
spec 14556 1 14558
mp 558 14559 2738
mp 308 14555 14560
subst 1950 1 0 2738 6486
mp 2723 14561 14562
intro 14563
mp 192 14554 14564
intro 14565
intro 14566
intro 14567
intro 14568
gen 14569
gen 14570
gen 14571
gen 14572
gen 14573
mp 1656 14414 14574
intro 14575
imp 12624 89
all 14577
imp 12704 89
all 14579
imp 14580 89
spec 1341 252 2738
spec 14581 1 14582
= 6561 112
imp 14584 89
all 14585
imp 14586 89
= 9851 5
imp 14588 89
all 14589
imp 14590 89
imp 12491 14442
imp 14592 89
imp 14593 89
imp 232 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
s 10427
+ 14603 1
= 14604 6051
imp 14605 89
all 14606
imp 14607 89
+ 6056 10427
= 17 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14608 14614
imp 14615 89
imp 14616 89
imp 12491 14617
imp 14618 89
imp 14619 89
imp 232 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
s 2090
+ 14629 1
= 14630 11602
imp 14631 89
all 14632
imp 14633 89
+ 11607 2090
= 17 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14634 14640
imp 14641 89
imp 14642 89
imp 12574 14643
imp 14644 89
imp 14645 89
imp 232 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
= 1439 1
imp 12585 14655
imp 14654 14656
imp 2328 12655
all 14658
all 14659
imp 14660 14498
imp 14661 89
imp 14662 89
imp 232 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14660 12054
imp 14672 89
imp 14673 89
imp 232 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 104
imp 14671 14683
all 14684
imp 13123 1523
imp 14686 89
imp 14687 89
imp 232 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 13134 104
imp 14696 14697
all 14698
all 14699
spec 1539 395 2738
spec 14700 127 14701
spec 14685 882 14702
spec 14657 17 14703
imp 1069 12571
all 14705
all 14706
= 14630 12846
imp 14708 89
all 14709
imp 14710 89
+ 12851 2090
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 89
imp 14707 14720
imp 14721 89
imp 14722 89
imp 232 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
+ 2154 309
= 169 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 12571
all 14737
all 14738
s 10727
+ 14740 1
+ 511 252
s 14742
* 14743 5
s 14744
= 14741 14745
imp 14746 89
all 14747
imp 14748 89
* 1 14745
+ 14750 10727
= 17 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14749 14756
imp 14757 89
imp 14758 89
imp 14739 14759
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
imp 14523 14770
+ 2012 395
= 169 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 12655
all 14777
all 14778
s 9950
+ 14780 1
+ 1669 127
s 14782
* 14783 5
s 14784
= 14781 14785
imp 14786 89
all 14787
imp 14788 89
* 1 14785
+ 14790 9950
= 17 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14789 14796
imp 14797 89
imp 14798 89
imp 14779 14799
imp 14800 89
imp 14801 89
imp 232 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 12785 14810
all 14811
= 2332 11602
imp 14813 89
all 14814
imp 14815 89
+ 11607 395
= 17 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14816 14822
imp 14823 89
imp 14824 89
imp 14463 14825
imp 14826 89
imp 14827 89
imp 232 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14485 12054
imp 14837 89
imp 14838 89
imp 232 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 399 12736
all 14848
all 14849
imp 14850 436
imp 14851 89
imp 14852 89
imp 232 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
+ 2160 395
= 169 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 12736
all 14867
all 14868
+ 2154 127
s 14870
* 14871 5
s 14872
= 1565 14873
imp 14874 89
all 14875
imp 14876 89
* 1 14873
+ 14878 1563
= 17 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14877 14884
imp 14885 89
imp 14886 89
imp 14869 14887
imp 14888 89
imp 14889 89
imp 232 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14861 14898
all 14899
all 14900
imp 14847 14901
* 5 2457
s 14903
+ 14904 1
= 14905 258
imp 14906 89
all 14907
imp 14908 89
+ 263 14903
= 127 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 14909 14915
imp 14916 89
imp 251 14917
imp 399 14918
all 14919
all 14920
imp 14921 436
imp 14922 89
imp 14923 89
imp 232 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 1559 14918
all 14933
all 14934
imp 14935 1583
imp 14936 89
imp 14937 89
imp 232 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14932 14946
all 14947
all 14948
imp 12785 14949
all 14950
spec 1600 395 2738
spec 14951 252 14952
spec 14902 112 14953
mp 14836 14954 2738
spec 14812 5 14955
spec 14771 1 14956
mp 12624 14957 2738
subst 14731 1037 127 2738 14958
mp 14628 14704 14959
mp 14602 14960 2738
= 882 882
= 6561 1439
imp 14963 89
spec 14964 1 2738
refl 882
law 14966
mp 14962 14965 14967
intro 14968
subst 14591 882 17 14961 14969
mp 14587 2738 14970
intro 14971
gen 14972
mp 14578 14583 14973
intro 14974
dne 14975
mp 886 2738 14976
intro 14977
gen 14978
mp 131 2738 14979
intro 14980
dne 14981
intro 14982
intro 14983
intro 14984
gen 14985
gen 14986
gen 14987
gen 14988
gen 14989
mp 1643 14576 14990
intro 14991
imp 752 527
all 14993
all 14994
imp 14995 772
imp 14996 89
imp 14997 89
imp 232 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
+ 400 748
= 169 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 527
all 15012
all 15013
+ 395 420
s 15015
* 15016 5
s 15017
= 1565 15018
imp 15019 89
all 15020
imp 15021 89
* 1 15018
+ 15023 1563
= 17 15024
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 15022 15029
imp 15030 89
imp 15031 89
imp 15014 15032
imp 15033 89
imp 15034 89
imp 232 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15006 15043
all 15044
imp 1596 15045
all 15046
imp 236 416
all 15048
all 15049
imp 15050 343
imp 15051 89
imp 15052 89
imp 232 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
+ 309 0
= 169 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 416
all 15067
all 15068
s 1429
+ 15070 1
s 5884
* 15072 5
s 15073
= 15071 15074
imp 15075 89
all 15076
imp 15077 89
* 1 15074
+ 15079 1429
= 17 15080
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
imp 15078 15085
imp 15086 89
imp 15087 89
imp 15069 15088
imp 15089 89
imp 15090 89
imp 232 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15061 15099
all 15100
ind 1596
+ 400 0
= 169 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 527
all 15108
all 15109
+ 395 0
s 15111
* 15112 5
s 15113
= 330 15114
imp 15115 89
all 15116
imp 15117 89
* 1 15114
+ 15119 112
= 17 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15118 15125
imp 15126 89
imp 15127 89
imp 15110 15128
imp 15129 89
imp 15130 89
imp 232 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
= 1 69
= 70 17
imp 12824 721
spec 723 112 2738
spec 15142 1 15143
mp 15061 15144 2738
subst 1950 1 51 15145 6486
spec 53 5 2738
subst 15141 51 1 15146 15147
refl 59
law 15149
subst 15140 59 5 15148 15150
imp 1069 527
all 15152
all 15153
= 1717 12846
imp 15155 89
all 15156
imp 15157 89
+ 12851 252
= 17 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15158 15164
imp 15165 89
imp 15166 89
imp 15154 15167
imp 15168 89
imp 15169 89
imp 232 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
= 1 4976
add0 17
law 15180
refl 10033
law 15182
subst 15179 10033 17 15181 15183
subst 15178 17 10033 15184 2738
subst 15139 5 59 15151 15185
intro 15186
gen 15187
mp 15101 15102 15188
= 5 10000
imp 15190 89
imp 12541 15191
imp 15192 89
imp 15193 89
all 15194
= 169 4379
imp 15196 89
all 15197
imp 15198 89
imp 15199 1685
all 15200
all 15201
s 531
* 15203 5
s 15204
= 330 15205
imp 15206 89
all 15207
imp 15208 89
* 1 15205
+ 15210 112
= 17 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15209 15216
imp 15217 89
imp 15218 89
imp 15202 15219
imp 15220 89
imp 15221 89
imp 232 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
= 5 10054
imp 15231 89
imp 14218 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15230 15237
imp 752 12488
all 15239
all 15240
imp 15241 772
imp 15242 89
imp 15243 89
imp 232 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
* 1 309
= 5 15253
imp 15254 89
imp 14523 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15252 15260
all 15261
spec 808 127 2738
spec 15262 5 15263
spec 15238 1 15264
mp 15006 15265 2738
+ 511 4379
= 169 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 1685
all 15272
all 15273
s 9579
+ 15275 1
+ 309 531
s 15277
* 15278 5
s 15279
= 15276 15280
imp 15281 89
all 15282
imp 15283 89
* 1 15280
+ 15285 9579
= 17 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15284 15291
imp 15292 89
imp 15293 89
imp 15274 15294
imp 15295 89
imp 15296 89
imp 232 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
+ 1669 2277
= 169 15306
imp 15307 89
all 15308
imp 15309 89
imp 15310 12488
all 15311
all 15312
s 15007
* 15314 5
s 15315
= 330 15316
imp 15317 89
all 15318
imp 15319 89
* 1 15316
+ 15321 112
= 17 15322
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 15320 15327
imp 15328 89
imp 15329 89
imp 15313 15330
imp 15331 89
imp 15332 89
imp 232 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
* 882 252
* 1439 395
= 15343 1
* 112 10000
* 127 691
= 15346 6561
subst 1406 5 10000 2738 5937
refl 15345
law 15349
subst 15347 10000 5 15348 15350
* 1 1219
= 1 15346
= 15346 1
* 798 252
* 452 1
* 5 6561
= 15356 15357
spec 86 1 2738
spec 85 112 15359
spec 15358 252 15360
= 15343 10054
* 1 127
= 6561 15363
spec 66 112 2738
spec 15364 1 15365
refl 15342
law 15367
subst 15362 882 798 15366 15368
= 1 15343
* 9566 1
* 252 59
= 15371 15372
all 15373
spec 86 112 2738
spec 15374 1 15375
spec 10421 252 15376
subst 15370 15342 15345 15377 15368
subst 15354 15342 15355 15369 15378
subst 15354 15355 15352 15361 15379
subst 15353 15345 15352 15380 15350
subst 15344 15355 15352 15361 15369
subst 15344 15352 15345 15381 15382
subst 15344 15345 148 15351 15383
imp 1069 12488
all 15385
all 15386
* 2090 511
s 15388
+ 15389 1
= 15390 12846
imp 15391 89
all 15392
imp 15393 89
+ 12851 15388
= 17 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 15394 15400
imp 15401 89
imp 15402 89
imp 15387 15403
imp 15404 89
imp 15405 89
imp 232 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
+ 127 168
= 13632 1
+ 17 127
+ 51 15417
+ 252 329
= 1 15419
= 15419 1
+ 127 13555
+ 252 4965
= 15423 1
+ 51 133
+ 51 13631
= 15426 304
+ 1 252
= 1661 15428
spec 15 127 2738
spec 15429 17 15430
refl 15425
law 15432
subst 15427 133 15417 15431 15433
+ 252 304
+ 51 1661
= 15435 15436
+ 395 8
+ 5 10223
= 15438 15439
all 15440
spec 34 127 2738
spec 15441 51 15442
spec 15437 17 15443
subst 15424 15425 15418 15434 15444
= 15419 1661
= 329 1
spec 13560 51 13561
= 1 4968
= 4968 1
= 4977 193
refl 10034
law 15452
subst 15451 10033 17 15181 15453
addS 17 0
law 15455
subst 15450 10034 168 15454 15456
refl 10028
law 15458
subst 15449 10028 168 15457 15459
subst 15447 10028 13555 15448 15460
refl 15415
law 15462
subst 15446 168 13555 15461 15463
subst 15421 15422 15418 15445 15464
subst 15420 15415 15418 15465 15463
+ 15417 51
+ 112 252
+ 15468 51
= 15469 1
+ 51 127
+ 17 15471
+ 112 304
+ 51 113
= 15473 15474
+ 127 8
+ 5 128
= 15476 15477
all 15478
spec 34 17 2738
spec 15479 51 15480
spec 15475 127 15481
+ 17 4973
+ 252 51
+ 112 15484
= 15485 113
spec 15429 51 15430
refl 15483
law 15488
subst 15486 4973 15471 15487 15489
+ 15468 1
+ 112 1661
= 15491 15492
+ 13521 1
= 15494 15476
all 15495
spec 23 17 2738
spec 15496 127 15497
spec 15493 51 15498
subst 15470 15483 15472 15490 15499
subst 15470 15472 15418 15482 15500
s 15417
= 1 15469
+ 15417 0
s 15504
+ 15468 0
s 15506
= 15507 193
add0 15417
law 15509
refl 15505
law 15511
subst 15508 15504 15417 15510 15512
addS 15417 0
law 15514
subst 15470 15505 15502 15513 15515
refl 15467
law 15517
subst 15503 15467 15502 15516 15518
= 13632 193
refl 1791
law 15521
subst 15520 133 15417 15431 15522
subst 15416 15502 15467 15519 15523
subst 15416 15467 15418 15501 15524
subst 15416 15418 15415 15466 15525
+ 511 309
= 169 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 1685
all 15532
all 15533
+ 309 252
s 15535
* 15536 5
s 15537
= 14604 15538
imp 15539 89
all 15540
imp 15541 89
* 1 15538
+ 15543 10427
= 17 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15542 15549
imp 15550 89
imp 15551 89
imp 15534 15552
imp 15553 89
imp 15554 89
imp 232 15555
imp 15556 89
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
+ 1669 400
= 169 15564
imp 15565 89
all 15566
imp 15567 89
imp 15568 12488
all 15569
all 15570
s 1555
* 15572 5
s 15573
= 330 15574
imp 15575 89
all 15576
imp 15577 89
* 1 15574
+ 15579 112
= 17 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 15578 15585
imp 15586 89
imp 15587 89
imp 15571 15588
imp 15589 89
imp 15590 89
imp 232 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
s 15564
= 169 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 12488
all 15605
all 15606
s 15572
* 15608 5
s 15609
= 14322 15610
imp 15611 89
all 15612
imp 15613 89
* 1 15610
+ 15615 14320
= 17 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15614 15621
imp 15622 89
imp 15623 89
imp 15607 15624
imp 15625 89
imp 15626 89
imp 232 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15599 15635
spec 14379 133 14380
spec 15636 882 15637
= 14741 15574
imp 15639 89
all 15640
imp 15641 89
+ 15579 10727
= 17 15643
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
imp 15642 15648
imp 15649 89
imp 15650 89
imp 15571 15651
imp 15652 89
imp 15653 89
imp 232 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 14218 15662
spec 15663 1 2738
mp 12541 15664 2738
mp 15563 15638 15665
subst 15414 1791 15415 15526 15666
subst 15341 15342 148 15384 15667
intro 15668
mp 15190 2738 2738
intro 15670
intro 15671
mp 15192 2738 15672
intro 15673
dne 15674
mp 15190 15669 15675
intro 15676
mp 12541 2738 2738
intro 15678
intro 15679
mp 15192 2738 15680
intro 15681
dne 15682
mp 12541 15677 15683
intro 15684
mp 15193 15685 2738
mp 15305 2738 15686
intro 15687
gen 15688
mp 15195 15266 15689
intro 15690
dne 15691
intro 15692
gen 15693
intro 15694
gen 15695
mp 15047 15189 15696
intro 15697
gen 15698
gen 15699
gen 15700
mp 1601 14992 15701
intro 15702
imp 15199 416
all 15704
all 15705
= 563 15205
imp 15707 89
all 15708
imp 15709 89
+ 15210 127
= 17 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15710 15716
imp 15717 89
imp 15718 89
imp 15706 15719
imp 15720 89
imp 15721 89
imp 232 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15706 15219
imp 15731 89
imp 15732 89
imp 232 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 104
imp 15730 15742
all 15743
all 15744
imp 1538 15745
all 15746
= 563 219
imp 15748 89
all 15749
imp 15750 89
+ 224 127
= 17 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 15751 15757
imp 15758 89
imp 15759 89
imp 328 15760
imp 15761 89
imp 15762 89
imp 232 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 354 104
imp 15771 15772
all 15773
all 15774
ind 1538
imp 15061 721
spec 723 17 2738
spec 15777 1 15778
mp 354 15779 2738
subst 1950 1 51 15780 6486
spec 15777 5 15778
mp 15771 15782 2738
subst 1446 51 1 15781 15783
intro 15784
intro 15785
gen 15786
gen 15787
mp 15775 15776 15788
imp 1608 1701
imp 15790 89
imp 15791 89
imp 232 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
= 17 15363
imp 15801 89
imp 15800 15802
imp 15803 89
imp 15804 89
all 15805
imp 11921 527
all 15807
all 15808
= 330 11930
imp 15810 89
all 15811
imp 15812 89
+ 11935 112
= 17 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 15813 15819
imp 15820 89
imp 15821 89
imp 15809 15822
imp 15823 89
imp 15824 89
imp 232 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 14429 6065
imp 15834 89
imp 15835 89
imp 232 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 15191
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15833 15849
imp 752 1685
all 15851
all 15852
imp 15853 772
imp 15854 89
imp 15855 89
imp 232 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 510 12488
all 15865
all 15866
imp 15867 547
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
imp 15878 15232
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15864 15883
all 15884
spec 808 112 2738
spec 15885 17 15886
spec 15850 5 15887
mp 15730 15888 2738
= 17 10000
imp 15890 89
imp 15844 15891
imp 15892 89
imp 15893 89
all 15894
= 563 11930
imp 15896 89
all 15897
imp 15898 89
+ 11935 127
= 17 15900
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 15899 15905
imp 15906 89
imp 15907 89
imp 15809 15908
imp 15909 89
imp 15910 89
imp 232 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 12005 1685
all 15920
all 15921
imp 15922 12025
imp 15923 89
imp 15924 89
imp 232 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 14463 11973
imp 15934 89
imp 15935 89
imp 232 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 15232
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15933 15949
spec 15262 112 15263
spec 15950 5 15951
mp 15919 15952 2738
* 17 395
= 15954 1
mp 15890 2738 2738
intro 15956
intro 15957
mp 15892 2738 15958
intro 15959
dne 15960
refl 17
law 15962
subst 1387 17 10000 15961 15963
= 15954 10054
imp 14429 13042
imp 15966 89
imp 15967 89
imp 232 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
= 1717 11602
imp 15977 89
all 15978
imp 15979 89
+ 11607 252
= 17 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
imp 15988 89
imp 14463 15989
imp 15990 89
imp 15991 89
imp 232 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 15944 1446
imp 16000 16001
imp 14847 104
imp 14509 16003
all 16004
spec 16005 5 2738
spec 16002 1 16006
= 112 253
imp 16008 89
imp 15976 16009
mp 15976 2738 2738
intro 16011
intro 16012
mp 16010 2738 16013
intro 16014
dne 16015
mp 15976 16007 16016
mp 15844 2738 2738
intro 16018
intro 16019
mp 15892 2738 16020
intro 16021
dne 16022
mp 15844 16017 16023
refl 253
law 16025
subst 15965 5 1 16024 16026
subst 15955 10000 17 15964 16027
mp 16008 2738 2738
intro 16029
intro 16030
mp 16010 2738 16031
intro 16032
dne 16033
subst 4888 253 17 16028 16034
mp 4698 2738 16035
intro 16036
gen 16037
mp 15895 15953 16038
intro 16039
dne 16040
mp 37 2738 16041
intro 16042
gen 16043
mp 15806 15889 16044
intro 16045
dne 16046
intro 16047
intro 16048
gen 16049
gen 16050
intro 16051
gen 16052
mp 15747 15789 16053
gen 16054
mp 1540 15703 16055
intro 16056
all 2234
imp 16058 89
= 113 148
imp 16060 89
all 16061
imp 16062 89
= 128 146
imp 16064 89
all 16065
imp 16066 89
imp 13233 1117
imp 16067 16068
spec 12385 70 12386
spec 16069 5 16070
= 128 1439
imp 16072 89
all 16073
imp 16074 89
imp 308 16075
spec 903 17 2738
spec 16076 1 16077
spec 5080 1 5081
mp 97 16079 4659
subst 191 0 1 2738 5086
mp 191 2738 16081
intro 16082
mp 5078 16080 16083
mp 308 16078 16084
mp 16063 16071 16085
= 148 1
imp 16087 13233
spec 110 70 2738
spec 16088 5 16089
mp 1503 16090 2738
mp 16059 16086 16091
intro 16092
mul0 17
law 16094
= 148 882
refl 70
law 16097
subst 16096 1 0 2738 16098
subst 16087 6603 0 16095 16099
= 1 148
subst 16101 70 5 2738 16098
subst 1446 70 0 16100 16102
mp 393 2738 16103
intro 16104
mp 192 16093 16105
mp 117 2738 16106
intro 16107
gen 16108
mp 1505 2738 16109
intro 16110
dne 16111
intro 16112
intro 16113
gen 16114
gen 16115
mp 1510 16057 16116
intro 16117
= 51 51
imp 1478 16119
+ 1488 51
= 16121 51
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 1860 16126
imp 16127 89
imp 1483 16128
imp 16129 89
imp 16120 16130
imp 16131 89
imp 1478 2166
= 2127 51
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 2126 16138
imp 16139 89
imp 1483 16140
imp 16141 89
imp 16133 16142
imp 16143 89
imp 1500 104
imp 16144 16145
all 16146
imp 505 2166
= 1460 51
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 1201 16153
imp 16154 89
imp 499 16155
imp 16156 89
imp 16148 16157
imp 16158 89
imp 505 721
= 1389 51
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 1000 16165
imp 16166 89
imp 499 16167
imp 16168 89
imp 16160 16169
imp 16170 89
imp 16171 104
imp 16159 16172
all 16173
all 16174
spec 1476 51 2738
spec 16175 216 16176
spec 16147 1 16177
spec 16146 51 16178
mp 1500 16179 2738
* 216 0
+ 16181 51
= 16182 51
imp 16183 89
imp 1860 16184
imp 16185 89
+ 16181 1
= 16187 51
imp 16188 89
imp 1487 16189
imp 16190 89
imp 16191 1500
= 4668 51
imp 16193 89
imp 1487 16194
imp 16195 89
imp 16196 1500
all 16197
= 1343 51
imp 16199 89
imp 1000 16200
imp 16201 89
imp 16202 16171
all 16203
all 16204
spec 1404 51 2738
spec 16205 216 16206
spec 16198 0 16207
spec 16192 51 16208
= 217 6
imp 16210 89
all 16211
imp 16212 89
imp 308 16213
spec 175 51 2738
spec 16214 51 16215
spec 92 51 2738
mp 5574 16216 16217
mp 1860 2738 16218
= 16182 1
+ 0 51
spec 3 51 2738
= 16182 10261
= 16181 1
* 11825 0
mul0 11825
law 16226
* 1 0
= 16181 16228
refl 16181
law 16230
subst 16229 216 11825 11874 16231
subst 16224 16225 0 16227 16232
refl 16182
law 16234
subst 16223 16181 0 16233 16235
subst 16220 16221 51 16222 16236
mp 16183 16219 16237
intro 16238
mp 16186 16209 16239
mp 16132 16180 16240
intro 16241
gen 16242
mp 1502 16118 16243
intro 16244
= 330 127
imp 16246 89
all 16247
imp 16248 89
imp 16249 1462
imp 16250 89
imp 4698 89
imp 104 16252
= 563 252
imp 16254 89
all 16255
imp 16256 89
+ 1439 112
= 16258 252
imp 16259 89
imp 16257 16260
imp 16261 89
= 1717 395
imp 16263 89
all 16264
imp 16265 89
+ 8248 127
= 16267 395
imp 16268 89
imp 16266 16269
imp 16270 89
imp 4888 89
imp 37 16272
imp 16273 89
imp 9571 16274
imp 16271 16275
= 2332 309
imp 16277 89
all 16278
imp 16279 89
+ 10427 252
= 16281 309
imp 16282 89
imp 16280 16283
imp 16284 89
imp 4453 89
imp 1445 16286
imp 16287 89
imp 11390 16288
imp 16285 16289
all 16290
+ 2090 17
= 16292 400
imp 16293 89
imp 11401 16294
imp 16295 89
imp 11410 13917
imp 16296 16297
all 16298
all 16299
spec 11433 5 11449
spec 16300 112 16301
spec 16291 1 16302
spec 16276 17 16303
mp 16262 16304 2738
mp 13909 16305 2738
mp 16253 16306 11458
intro 16307
dne 16308
intro 16309
mp 13909 16310 13934
mp 4698 2738 16311
intro 16312
gen 16313
mp 13903 2738 16314
intro 16315
dne 16316
intro 16317
mp 13904 16318 13948
intro 16319
mp 6560 16320 13956
intro 16321
mp 945 13968 5090
mp 13907 16322 16323
intro 16324
mp 16249 2738 2738
mp 1461 16326 2738
intro 16327
mp 16251 16325 16328
mp 37 2738 16329
intro 16330
gen 16331
mp 1463 2738 16332
intro 16333
dne 16334
intro 16335
mp 1464 2738 2738
intro 16337
intro 16338
mp 1466 2738 16339
intro 16340
dne 16341
mp 1464 16336 16342
intro 16343
mp 1201 2738 2738
intro 16345
intro 16346
mp 1466 2738 16347
intro 16348
dne 16349
mp 1201 16344 16350
intro 16351
mp 1468 2738 2738
intro 16353
intro 16354
mp 1470 2738 16355
intro 16356
dne 16357
mp 499 16358 11351
mp 1467 16352 16359
mp 104 2738 16360
intro 16361
subst 1950 1 112 13871 6486
mp 1459 2738 2738
intro 16364
intro 16365
mp 1470 2738 16366
intro 16367
dne 16368
mp 505 16369 2738
subst 1446 112 1 16363 16370
mp 104 2738 16371
intro 16372
mp 3383 16362 16373
intro 16374
dne 16375
intro 16376
intro 16377
gen 16378
gen 16379
gen 16380
gen 16381
mp 1477 16245 16382
intro 16383
= 252 193
imp 16385 89
all 16386
spec 923 127 2738
= 304 329
imp 16389 89
all 16390
imp 16391 89
= 304 420
imp 16393 89
all 16394
imp 16395 89
imp 1746 308
imp 16396 16397
spec 13151 168 13152
spec 16398 127 16399
imp 97 483
spec 175 0 2738
spec 16401 17 16402
mp 11344 16403 11346
mp 16392 16400 16404
intro 13932
intro 16406
mp 1433 2738 16407
intro 16408
dne 16409
mp 1428 16405 16410
mp 1647 16388 16411
= 127 17
imp 1445 89
imp 16413 16414
imp 16415 89
= 563 6
imp 16417 89
all 16418
imp 16419 89
* 193 127
+ 16421 112
= 16422 395
imp 16423 89
imp 16420 16424
imp 16425 89
* 193 17
+ 16427 5
= 16428 395
imp 16429 89
imp 173 16430
imp 16431 89
= 1661 112
imp 16433 89
all 16434
imp 16435 89
imp 11650 4453
imp 12376 16437
spec 214 127 2738
spec 16438 17 16439
= 330 168
imp 16441 89
all 16442
imp 16443 89
* 6 112
+ 16445 17
= 16446 309
+ 58 127
= 16448 309
imp 16449 562
imp 16447 16450
imp 16444 16451
= 563 329
imp 16453 89
all 16454
imp 16455 89
* 168 5
+ 16457 112
= 16458 400
* 168 1
+ 16460 252
= 16461 400
imp 16462 204
imp 16459 16463
imp 16456 16464
all 16465
= 1717 420
imp 16467 89
all 16468
imp 16469 89
+ 12845 127
= 16471 511
= 617 511
imp 16473 204
imp 16472 16474
imp 16470 16475
all 16476
all 16477
= 598 1669
= 601 1669
imp 16480 204
imp 16479 16481
imp 597 16482
all 16483
all 16484
all 16485
= 598 2154
= 601 2154
imp 16488 204
imp 16487 16489
imp 597 16490
all 16491
all 16492
all 16493
all 16494
spec 610 395 2738
spec 16495 1 16496
spec 16486 5 16497
spec 16478 112 16498
spec 16466 17 16499
spec 16452 127 16500
mp 173 16501 2738
mp 16429 16502 2738
mp 16423 16503 2738
mp 16436 16440 16504
= 1717 168
imp 16506 89
all 16507
imp 16508 89
* 6 252
+ 16510 127
= 16511 309
+ 58 17
= 16513 309
imp 16514 11650
imp 16512 16515
imp 16509 16516
= 2332 329
imp 16518 89
all 16519
imp 16520 89
+ 16457 252
= 16522 400
+ 16460 112
= 16524 400
imp 16525 204
imp 16523 16526
imp 16521 16527
all 16528
= 4380 420
imp 16530 89
all 16531
imp 16532 89
+ 12845 395
= 16534 511
imp 16535 16474
imp 16533 16536
all 16537
all 16538
spec 16486 112 16497
spec 16539 5 16540
spec 16529 127 16541
spec 16517 17 16542
mp 16420 16543 2738
mp 16423 16544 2738
mp 16429 16545 2738
mp 12326 16505 16546
mp 16413 2738 16547
+ 16421 5
= 16422 16549
= 4969 42
imp 16551 16413
= 15428 13
imp 16553 11391
all 16554
spec 46 112 2738
spec 16555 5 16556
spec 16552 16421 16557
= 16511 1
= 16446 16513
subst 4714 127 17 16547 12443
refl 16428
law 16562
subst 16560 17 127 16561 16563
= 1 16446
subst 16565 16428 395 2738 16563
subst 6873 16428 16549 16564 16566
subst 16559 395 16549 16567 2738
mp 16550 16558 16568
mp 1445 16548 16569
intro 16570
intro 16571
mp 16429 2738 2738
intro 16573
intro 16574
mp 16431 2738 16575
intro 16576
dne 16577
mp 16429 16572 16578
intro 16579
mp 173 2738 2738
intro 16581
intro 16582
mp 16431 2738 16583
intro 16584
dne 16585
mp 173 16580 16586
intro 16587
+ 798 17
= 16589 309
imp 16590 89
imp 4651 16591
imp 16592 89
subst 16593 252 193 2738 2738
mp 16432 16588 16594
intro 16595
mp 16423 2738 2738
intro 16597
intro 16598
mp 16425 2738 16599
intro 16600
dne 16601
mp 16423 16596 16602
intro 16603
mp 16420 2738 2738
intro 16605
intro 16606
mp 16425 2738 16607
intro 16608
dne 16609
mp 16420 16604 16610
intro 16611
+ 10000 127
= 16613 309
imp 16614 89
imp 4915 16615
imp 16616 89
subst 16617 252 193 2738 2738
mp 16426 16612 16618
mp 16416 2738 16619
intro 16620
gen 16621
mp 16387 16412 16622
intro 16623
dne 16624
intro 16625
intro 16626
gen 16627
gen 16628
gen 16629
gen 16630
gen 16631
gen 16632
mp 1457 16384 16633
intro 16634
imp 4688 89
all 16636
imp 16637 89
imp 308 16638
spec 1355 5 2738
spec 16639 1 16640
mp 308 16641 16084
imp 13735 89
imp 13765 89
all 16644
imp 16645 89
spec 16644 1 2738
imp 1365 13765
imp 1444 13790
all 16649
imp 13298 13816
all 16651
all 16652
spec 1404 112 2738
spec 16653 17 16654
spec 16650 5 16655
spec 16648 1 16656
mp 1347 16657 2738
mp 1400 16647 16658
intro 16659
mp 16646 2738 16660
intro 16661
gen 16662
mp 1349 2738 16663
intro 16664
dne 16665
mp 16643 2738 16666
intro 16667
gen 16668
mp 1352 16642 16669
intro 16670
dne 16671
mp 1422 2738 16672
intro 16673
= 5 5
imp 191 16675
+ 59 17
= 16677 17
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 186 16682
imp 16683 89
imp 308 16684
imp 16685 89
imp 16676 16686
imp 16687 89
spec 1420 5 2738
intro 5937
mp 16676 2738 16690
mp 308 14555 2738
mp 2723 16692 14562
intro 16693
dne 16694
intro 16695
mp 16685 16691 16696
intro 16697
mp 16688 16689 16698
intro 16699
mp 1422 2738 16700
intro 16701
mp 192 16674 16702
intro 16703
dne 16704
gen 16705
gen 16706
mp 1424 16635 16707
intro 16708
spec 11552 17 11553
imp 186 308
imp 1259 16711
spec 13151 193 13152
spec 16712 17 16713
spec 16401 1 16402
mp 97 16715 4659
mp 483 16714 16716
mp 1000 16717 13604
mp 499 16710 16718
subst 1387 17 0 2738 15963
mp 11339 16719 16720
intro 16721
dne 16722
intro 16723
mp 1388 2738 16724
mp 1000 2738 13604
spec 1391 5 2738
mp 1344 16727 13596
intro 16728
mp 1393 16726 16729
intro 16730
intro 16731
mp 1397 16725 16732
intro 16733
intro 16734
gen 16735
gen 16736
gen 16737
gen 16738
mp 1405 16709 16739
intro 16740
imp 1991 89
all 16742
imp 16743 89
imp 13291 89
all 16745
imp 16746 89
spec 16745 5 2738
imp 1365 2371
imp 1444 13778
all 16750
imp 13298 13804
all 16752
all 16753
spec 1376 112 2738
spec 16754 17 16755
spec 16751 5 16756
spec 16749 1 16757
mp 1347 16758 2738
mp 1372 16748 16759
intro 16760
mp 16747 2738 16761
intro 16762
gen 16763
mp 1349 2738 16764
intro 16765
dne 16766
mp 16744 2738 16767
intro 16768
gen 16769
mp 1352 16642 16770
intro 16771
dne 16772
mp 1384 2738 16773
intro 16774
+ 6599 1
= 16776 17
imp 16777 89
imp 292 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 308 16783
imp 16784 89
imp 299 16785
imp 16786 89
spec 1382 0 2738
mp 299 2738 6596
mp 16784 16789 16696
intro 16790
mp 16787 16788 16791
intro 16792
mp 1384 2738 16793
intro 16794
mp 192 16775 16795
intro 16796
dne 16797
gen 16798
gen 16799
mp 1386 16741 16800
intro 16801
mp 506 2738 16724
spec 1366 1 2738
mp 1347 16804 2738
intro 16805
intro 16806
mp 1369 16803 16807
intro 16808
intro 16809
gen 16810
gen 16811
gen 16812
gen 16813
mp 1377 16802 16814
intro 16815
spec 923 1 2738
mp 308 16817 2738
imp 1987 89
all 16819
imp 16820 89
imp 11541 89
all 16822
imp 16823 89
subst 1406 5 193 2738 5937
+ 16460 5
= 16826 127
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 4627 16831
imp 16832 89
imp 16833 89
all 16834
spec 735 1 2738
spec 734 17 16836
= 7 420
imp 16838 89
all 16839
imp 16840 89
+ 12845 1
= 16842 252
imp 16843 89
imp 16841 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
= 7 531
imp 16853 89
all 16854
imp 16855 89
+ 421 1
= 16857 395
imp 16858 89
imp 16856 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
spec 16865 1 2738
imp 615 16828
imp 16869 89
spec 16847 5 2738
mp 615 2738 2738
mp 16827 16872 2738
intro 16873
mp 16870 16871 16874
intro 16875
mp 16849 16868 16876
intro 16877
mp 16867 2738 16878
intro 16879
gen 16880
mp 16829 2738 16881
intro 16882
dne 16883
intro 16884
mp 16830 2738 2738
intro 16886
intro 16887
mp 16832 2738 16888
intro 16889
dne 16890
mp 16830 16885 16891
intro 16892
mp 4627 2738 2738
intro 16894
intro 16895
mp 16832 2738 16896
intro 16897
dne 16898
mp 4627 16893 16899
intro 16900
mp 16833 16901 2738
mp 16852 2738 16902
intro 16903
gen 16904
mp 16835 16837 16905
intro 16906
dne 16907
subst 16824 193 5 16825 16908
mp 16821 2738 16909
intro 16910
gen 16911
mp 196 16818 16912
intro 16913
dne 16914
intro 16915
gen 16916
gen 16917
mp 1356 16816 16918
intro 16919
imp 783 89
all 16921
imp 16922 89
imp 1340 16923
all 16924
imp 720 89
all 16926
imp 16927 89
ind 1340
spec 16926 51 2738
mp 287 16930 6675
intro 16931
mp 16928 16929 16932
imp 15741 89
all 16934
imp 16935 89
spec 16934 10680 2738
s 10415
+ 16938 1
= 16939 15205
imp 16940 89
all 16941
imp 16942 89
+ 15210 10415
= 17 16944
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
imp 16943 16949
imp 16950 89
imp 16951 89
imp 15706 16952
imp 16953 89
imp 16954 89
imp 232 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 797 16963
* 112 309
s 16965
+ 16966 1
= 16967 758
imp 16968 89
all 16969
imp 16970 89
+ 763 16965
= 17 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16971 16977
imp 16978 89
imp 16979 89
imp 14995 16980
imp 16981 89
imp 16982 89
imp 232 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 1554 16991
all 16992
spec 1248 17 2738
spec 16993 5 16994
spec 16964 1 16995
mp 831 16996 2738
mp 1245 16937 16997
intro 16998
mp 16936 2738 16999
intro 17000
gen 17001
mp 1339 2738 17002
intro 17003
dne 17004
intro 17005
gen 17006
mp 16925 16933 17007
gen 17008
mp 1342 16920 17009
intro 17010
imp 296 89
spec 198 1 2738
mp 192 17013 2738
imp 503 191
imp 1554 571
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 499 17020
imp 495 17021
imp 17022 89
imp 1982 17023
imp 17024 89
imp 17025 89
imp 17015 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 1665 191
imp 399 1685
all 17033
all 17034
imp 17035 436
imp 17036 89
imp 17037 89
imp 232 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
= 330 691
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 451 17051
imp 17052 89
imp 17053 89
imp 17046 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 387 17059
imp 1660 17060
imp 17061 89
imp 394 17062
imp 17063 89
imp 17064 89
imp 17032 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
= 1265 691
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 1263 17075
imp 17076 89
imp 17077 89
imp 17046 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 1259 17083
imp 1660 17084
imp 17085 89
imp 1255 17086
imp 17087 89
imp 17088 89
imp 17032 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
spec 1291 17 2738
imp 391 89
imp 1117 89
imp 17097 1360
spec 486 17 2738
spec 17098 51 17099
mp 17096 17100 2738
mp 383 17095 17101
spec 17094 1 17102
subst 17070 193 5 16825 17103
mp 17031 2738 17104
intro 17105
gen 17106
mp 196 17014 17107
intro 17108
dne 17109
mp 1335 2738 17110
intro 17111
spec 1333 0 2738
imp 391 297
imp 15061 863
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 308 17119
imp 383 17120
imp 17121 89
imp 299 17122
imp 17123 89
imp 17124 89
imp 17114 17125
imp 17126 89
spec 1328 5 2738
subst 17127 0 1 14562 17128
mp 376 17113 17129
intro 17130
mp 1335 2738 17131
intro 17132
mp 192 17112 17133
intro 17134
dne 17135
mp 1335 2738 17136
intro 17137
imp 391 17127
spec 1331 5 2738
spec 17139 1 17140
mp 296 17141 2738
mp 376 17113 17142
intro 17143
mp 1335 2738 17144
intro 17145
mp 17012 17138 17146
intro 17147
dne 17148
gen 17149
gen 17150
mp 1337 17011 17151
intro 17152
mp 298 2738 6596
spec 181 51 2738
imp 121 1253
imp 383 17156
imp 108 1253
imp 303 17158
all 17159
spec 125 216 2738
spec 17160 5 17161
spec 17157 51 17162
mp 303 17163 2738
mp 296 17164 2738
mp 1855 17155 17165
intro 17166
dne 17167
intro 17168
intro 17169
mp 370 16789 17170
intro 17171
mp 373 17154 17172
intro 17173
intro 17174
gen 17175
gen 17176
mp 1332 17153 17177
intro 17178
mp 1297 2738 6596
mp 1298 2738 6596
spec 181 0 2738
= 2 0
imp 17183 89
all 17184
imp 17185 89
imp 97 308
imp 1302 17187
spec 13151 0 13152
spec 17188 0 17189
mp 1302 17190 2738
spec 92 0 2738
mp 17186 17191 17192
mp 1302 17182 17193
intro 17194
dne 17195
intro 17196
intro 17197
mp 1322 17181 17198
intro 17199
mp 1325 17180 17200
intro 17201
gen 17202
mp 1329 17179 17203
intro 17204
s 6
= 17206 0
imp 17207 191
= 304 256
imp 17209 89
all 17210
imp 17211 89
= 8 1264
imp 17213 89
all 17214
imp 17215 89
s 1264
+ 17217 1
= 17218 452
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 17216 17223
imp 17224 89
imp 17225 89
imp 447 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17212 17231
imp 383 17232
imp 17233 89
imp 17208 17234
imp 17235 89
imp 17236 89
imp 392 17237
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 1289 17242
all 17243
imp 296 191
imp 5569 191
= 217 355
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 1296 17251
imp 17252 89
imp 17253 89
imp 831 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 5574 17259
imp 303 17260
imp 17261 89
imp 17246 17262
imp 17263 89
imp 17264 89
imp 17245 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
ind 1289
imp 5569 297
= 217 1307
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
imp 1296 17277
imp 17278 89
imp 17279 89
imp 720 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 5574 17285
imp 1253 17286
imp 17287 89
imp 17272 17288
imp 17289 89
imp 17290 89
imp 1297 17291
imp 17292 89
spec 17268 0 2738
spec 378 1 2738
spec 377 51 17295
mp 1253 17296 2738
mp 17293 17294 17297
intro 17298
mp 17270 17271 17299
= 256 0
imp 17301 191
= 304 1264
imp 17303 89
all 17304
imp 17305 89
= 8 756
imp 17307 89
all 17308
imp 17309 89
s 756
+ 17311 1
= 17312 253
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 17310 17317
imp 17318 89
imp 17319 89
imp 1554 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17306 17325
imp 495 17326
imp 17327 89
imp 17302 17328
imp 17329 89
imp 17330 89
imp 17015 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
= 168 0
imp 17337 191
= 8 420
imp 17339 89
all 17340
imp 17341 89
+ 756 1
= 17343 253
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17342 17348
imp 17349 89
imp 17350 89
imp 1554 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 16392 17356
imp 495 17357
imp 17358 89
imp 17338 17359
imp 17360 89
imp 17361 89
imp 17015 17362
imp 17363 89
imp 17364 17356
imp 16392 17365
imp 495 17366
imp 17067 17059
imp 387 17368
imp 1660 17369
all 17370
spec 478 17 2738
spec 17371 6 17372
spec 17367 1 17373
mp 383 17374 2738
spec 483 5 2738
mp 1259 17375 17376
mp 1286 17377 2738
= 1264 0
imp 17379 191
= 304 756
imp 17381 89
all 17382
imp 17383 89
= 8 15203
imp 17385 89
all 17386
imp 17387 89
s 15203
+ 17389 1
= 17390 691
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17388 17395
imp 17396 89
imp 17397 89
imp 17046 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17384 17403
imp 1660 17404
imp 17405 89
imp 17380 17406
imp 17407 89
imp 17408 89
imp 17032 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 503 1254
imp 17301 1254
imp 15199 527
all 17417
all 17418
imp 17419 15219
imp 17420 89
imp 17421 89
imp 232 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 17320
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17306 17435
imp 495 17436
imp 17437 89
imp 17416 17438
imp 17439 89
imp 17440 89
imp 17415 17441
imp 17442 89
spec 17412 6 2738
imp 1665 17337
imp 191 17337
imp 14150 15822
imp 17447 89
imp 17448 89
imp 232 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
= 169 691
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 204 17462
imp 17463 89
imp 17464 89
imp 17457 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 308 17470
imp 1660 17471
imp 17472 89
imp 17446 17473
imp 17474 89
imp 17475 89
imp 17445 17476
imp 17477 89
= 9210 1264
imp 17479 89
all 17480
imp 17481 89
+ 10413 1
= 17483 5
imp 17484 89
all 17485
imp 17486 89
= 8 10413
imp 17488 89
all 17489
imp 17490 89
= 452 1
imp 17491 17492
imp 17487 17493
spec 214 798 2738
spec 17494 256 17495
= 17312 5
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17501 17310
spec 490 256 2738
spec 17502 798 17503
mp 17223 17504 2738
mp 17482 17496 17505
mp 1269 17506 2738
imp 752 416
all 17508
all 17509
= 16939 758
imp 17511 89
all 17512
imp 17513 89
+ 763 10415
= 17 17515
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
imp 17514 17520
imp 17521 89
imp 17522 89
imp 17510 17523
imp 17524 89
imp 17525 89
imp 232 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17430 17478
imp 1660 17535
imp 12471 393
= 169 310
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 204 17542
imp 17543 89
imp 17544 89
imp 15878 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 308 17550
imp 12467 17551
imp 17552 89
imp 855 17553
imp 17554 89
imp 17555 89
imp 17537 17556
imp 17557 89
imp 17046 17558
imp 12467 17559
all 17560
spec 880 112 2738
spec 17561 6 17562
spec 17536 798 17563
mp 495 17564 2738
= 16967 15205
imp 17566 89
all 17567
imp 17568 89
+ 15210 16965
= 17 17570
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
imp 17569 17575
imp 17576 89
imp 17577 89
imp 17419 17578
imp 17579 89
imp 17580 89
imp 232 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 558 17589
= 14153 758
imp 17591 89
all 17592
imp 17593 89
+ 763 14151
= 17 17595
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 17594 17600
imp 17601 89
imp 17602 89
imp 15853 17603
imp 17604 89
imp 17605 89
imp 232 17606
imp 17607 89
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17046 17614
all 17615
spec 1248 112 2738
spec 17616 5 17617
spec 17590 1 17618
mp 447 17619 2738
mp 17534 17565 17620
subst 17478 798 256 17507 17621
mp 17443 17444 17622
intro 17623
mp 17414 2738 17624
intro 17625
imp 17301 393
imp 558 17320
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17306 17632
imp 495 17633
imp 17634 89
imp 17627 17635
imp 17636 89
imp 17637 89
imp 504 17638
imp 17639 89
spec 17412 5 2738
imp 17379 505
imp 1712 17398
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17384 17647
imp 1660 17648
imp 17649 89
imp 17642 17650
imp 17651 89
imp 17652 89
imp 1666 17653
imp 17654 89
imp 17316 17655
imp 17310 17656
imp 558 17657
imp 17384 17658
imp 1660 17659
= 304 15203
imp 17661 89
all 17662
imp 17663 89
= 756 0
imp 17665 393
= 8 11928
imp 17667 89
all 17668
imp 17669 89
s 11928
+ 17671 1
= 17672 310
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
imp 17670 17677
imp 17678 89
imp 17679 89
imp 15878 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17664 17685
imp 12467 17686
imp 17687 89
imp 17666 17688
imp 17689 89
imp 17690 89
imp 17537 17691
imp 17692 89
imp 17394 17693
imp 17388 17694
imp 17046 17695
imp 17664 17696
imp 12467 17697
all 17698
= 330 310
imp 17700 89
all 17701
imp 17702 89
imp 12554 393
= 563 401
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 562 17709
imp 17710 89
imp 17711 89
imp 14523 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 499 17717
imp 12550 17718
imp 17719 89
imp 506 17720
imp 17721 89
imp 17722 89
imp 17704 17723
imp 17724 89
imp 17703 17725
imp 451 17726
imp 12624 17727
imp 499 17728
imp 12550 17729
all 17730
all 17731
spec 592 112 2738
spec 17732 256 17733
spec 17699 5 17734
spec 17660 1 17735
mp 495 17736 2738
spec 483 168 2738
mp 17306 17737 17738
mp 447 17739 2738
= 330 1264
imp 17741 89
all 17742
imp 17743 89
= 25 420
imp 17745 89
all 17746
imp 17747 89
imp 1746 108
imp 17748 17749
spec 125 1 2738
spec 124 168 17751
spec 17750 256 17752
mp 1263 17753 2738
spec 102 168 2738
mp 17744 17754 17755
mp 17216 17740 17756
mp 17222 17757 2738
mp 17640 17641 17758
intro 17759
mp 17414 2738 17760
intro 17761
mp 17223 17626 17762
intro 17763
dne 17764
intro 17765
mp 1269 2738 2738
intro 17767
intro 17768
mp 1271 2738 17769
intro 17770
dne 17771
mp 1269 17766 17772
intro 17773
mp 1263 2738 2738
intro 17775
intro 17776
mp 1271 2738 17777
intro 17778
dne 17779
mp 1263 17774 17780
intro 17781
mp 1272 2738 2738
intro 17783
intro 17784
mp 1274 2738 17785
intro 17786
dne 17787
mp 1272 17782 17788
intro 17789
mp 447 2738 2738
intro 17791
intro 17792
mp 1274 2738 17793
intro 17794
dne 17795
mp 447 17790 17796
intro 17797
mp 1275 17798 2738
mp 17414 2738 17799
intro 17800
gen 17801
mp 1277 17378 17802
intro 17803
dne 17804
mp 17336 2738 17805
intro 17806
gen 17807
mp 1288 2738 17808
intro 17809
dne 17810
intro 17811
gen 17812
mp 17244 17300 17813
intro 17814
gen 17815
mp 1292 17205 17816
intro 17817
* 127 395
s 17819
+ 17820 1
= 17821 15205
imp 17822 89
all 17823
imp 17824 89
+ 15210 17819
= 17 17826
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
imp 17825 17831
imp 17832 89
imp 17833 89
imp 15706 17834
imp 17835 89
imp 17836 89
imp 232 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
* 252 309
s 17846
+ 17847 1
= 17848 11930
imp 17849 89
all 17850
imp 17851 89
+ 11935 17846
= 17 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 17852 17858
imp 17859 89
imp 17860 89
imp 15809 17861
imp 17862 89
imp 17863 89
imp 232 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
= 7 958
imp 17873 89
all 17874
imp 17875 89
* 1 958
+ 17877 5
= 395 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
imp 17876 17883
imp 17884 89
imp 17885 251
imp 11921 17886
all 17887
all 17888
imp 17889 89
imp 17860 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 1084 251
imp 12005 17898
all 17899
all 17900
imp 17901 89
imp 12024 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
= 511 1154
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 1152 17915
imp 17916 89
imp 17917 251
imp 399 17918
all 17919
all 17920
imp 17921 89
imp 435 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
all 17930
all 17931
spec 1177 5 2738
spec 17932 1 17933
spec 1175 329 17934
spec 17910 10391 17935
* 395 400
s 17937
+ 17938 1
= 17939 12011
imp 17940 89
all 17941
imp 17942 89
+ 12016 17937
= 17 17944
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 17943 17949
imp 17950 89
imp 17951 89
imp 15922 17952
imp 17953 89
imp 17954 89
imp 232 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 14226 12488
all 17964
all 17965
* 309 511
s 17967
+ 17968 1
= 17969 14232
imp 17970 89
all 17971
imp 17972 89
+ 14237 17967
= 17 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17973 17979
imp 17980 89
imp 17981 89
imp 17966 17982
imp 17983 89
imp 17984 89
imp 232 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
= 112 225
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 223 17998
imp 17999 89
= 252 244
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 242 18005
imp 18006 89
= 252 1677
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 1676 18012
imp 18013 89
imp 18007 18014
imp 12005 18015
all 18016
all 18017
= 112 17944
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
imp 17943 18023
imp 18024 89
imp 18025 89
imp 18018 18026
imp 18027 89
imp 18028 89
imp 18000 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
spec 17991 5 2738
spec 18032 1 2738
= 217 4957
imp 18037 89
all 18038
imp 18039 89
* 1 4957
+ 18041 51
= 127 18042
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
imp 18040 18047
imp 18048 89
= 304 748
imp 18050 89
all 18051
imp 18052 89
= 304 4379
imp 18054 89
all 18055
imp 18056 89
= 7 4933
imp 18058 89
all 18059
imp 18060 89
* 1 4933
+ 18062 5
= 252 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 18061 18068
imp 18069 89
= 7 5047
imp 18071 89
all 18072
imp 18073 89
* 1 5047
+ 18075 5
= 112 18076
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 18074 18081
imp 18082 89
imp 18070 18083
imp 18057 18084
spec 17888 0 2738
spec 18085 51 18086
spec 483 252 2738
mp 18053 18087 18088
mp 18049 18089 2738
mp 232 2738 18090
imp 8736 89
* 256 252
s 18093
= 514 18094
imp 18095 89
all 18096
imp 18097 89
* 1 18094
+ 18099 512
= 395 18100
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 18098 18105
imp 18106 89
+ 256 1
= 18108 2277
imp 18109 89
all 18110
imp 18111 89
= 1265 2020
imp 18113 89
all 18114
imp 18115 89
* 1264 395
s 18117
= 7 18118
imp 18119 89
all 18120
imp 18121 89
* 1 18118
+ 18123 5
= 309 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
* 1264 127
s 18132
= 7 18133
imp 18134 89
all 18135
imp 18136 89
* 1 18133
+ 18138 5
= 252 18139
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
imp 18137 18144
imp 18145 89
imp 18131 18146
imp 18116 18147
* 1 400
imp 1161 17885
imp 14226 18150
all 18151
spec 18152 6 2738
spec 18148 18149 18153
= 1265 6
imp 18155 89
all 18156
imp 18157 89
imp 4651 18158
spec 175 6 2738
spec 18159 309 18160
mp 1605 18161 2738
mp 18112 18154 18162
* 329 395
s 18164
= 7 18165
imp 18166 89
all 18167
imp 18168 89
* 1 18165
+ 18170 5
= 309 18171
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
imp 18169 18176
imp 18177 89
= 1672 18118
imp 18179 89
all 18180
imp 18181 89
+ 18123 1670
= 309 18183
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 18182 18188
imp 18189 89
imp 18178 18190
imp 11420 18191
* 256 309
s 18193
= 12475 18194
imp 18195 89
all 18196
imp 18197 89
* 1 18194
+ 18199 12473
= 400 18200
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
imp 18198 18205
imp 18206 89
imp 1161 18207
imp 11597 18208
all 18209
spec 18210 5 2738
spec 18192 1 18211
mp 1605 18212 2738
all 18152
imp 14277 1194
all 18215
all 18216
= 330 2020
imp 18218 89
all 18219
imp 18220 89
imp 683 18178
imp 18221 18222
imp 18217 18223
= 169 3274
imp 18225 89
all 18226
imp 18227 89
* 168 511
s 18229
= 7 18230
imp 18231 89
all 18232
imp 18233 89
* 1 18230
+ 18235 5
= 1669 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 18234 18241
imp 18242 89
imp 18243 1161
imp 18228 18244
all 18245
all 18246
imp 17885 1161
imp 14226 18248
imp 18247 18249
all 18250
* 168 1669
s 18252
= 7 18253
imp 18254 89
all 18255
imp 18256 89
* 1 18253
+ 18258 5
= 2154 18259
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 18257 18264
imp 18265 89
imp 18266 1193
imp 1069 18267
all 18268
all 18269
imp 1084 1193
imp 1201 18271
imp 18270 18272
all 18273
all 18274
* 168 2154
s 18276
= 7 18277
imp 18278 89
all 18279
imp 18280 89
* 1 18277
+ 18282 5
= 2012 18283
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 18281 18288
imp 18289 89
= 1669 1077
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 1075 18295
imp 18296 89
imp 18290 18297
imp 1069 18298
all 18299
all 18300
= 400 1125
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 1123 18306
imp 18307 89
imp 18308 18243
imp 1201 18309
imp 18301 18310
all 18311
all 18312
all 18313
* 168 2012
s 18315
= 7 18316
imp 18317 89
all 18318
imp 18319 89
* 1 18316
+ 18321 5
= 2160 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18320 18327
imp 18328 89
imp 18329 1084
imp 1069 18330
all 18331
all 18332
imp 1208 18266
imp 1201 18334
imp 18333 18335
all 18336
all 18337
all 18338
all 18339
= 2756 1186
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 1184 18345
imp 18346 89
imp 18347 1084
imp 1069 18348
all 18349
all 18350
= 2012 1077
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
imp 1075 18356
imp 18357 89
imp 1208 18358
imp 1201 18359
imp 18351 18360
all 18361
all 18362
all 18363
all 18364
all 18365
spec 1217 252 2738
spec 18366 127 18367
spec 18340 112 18368
spec 18314 17 18369
spec 18275 4379 18370
spec 18251 5 18371
spec 18224 1 18372
mp 18214 18373 2738
mp 11921 18374 2738
mp 251 18375 2738
mp 17885 18213 18376
mp 18107 18163 18377
intro 18378
= 25 400
imp 18380 89
all 18381
imp 18382 89
imp 1447 4651
imp 121 18384
spec 210 5 2738
spec 18385 309 18386
spec 6025 309 6026
mp 11921 18388 2738
mp 18383 18387 18389
mp 18092 18390 2738
mp 1605 18379 18391
mp 526 2738 18392
intro 18393
* 17 1669
s 18395
+ 18396 1
* 17206 127
s 18398
= 18397 18399
imp 18400 89
all 18401
imp 18402 89
* 1 18399
+ 18404 18395
= 252 18405
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
imp 18403 18410
imp 18411 89
subst 1406 5 309 2738 5937
* 14281 127
s 18414
= 1672 18415
imp 18416 89
all 18417
imp 18418 89
* 1 18415
+ 18420 1670
= 252 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18419 18426
imp 18427 89
* 2277 112
s 18429
= 7 18430
imp 18431 89
all 18432
imp 18433 89
* 1 18430
+ 18435 5
= 127 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 18434 18441
imp 18442 89
= 4380 18430
imp 18444 89
all 18445
imp 18446 89
+ 18435 309
= 127 18448
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 18447 18453
imp 18454 89
* 2020 127
s 18456
= 2278 18457
imp 18458 89
all 18459
imp 18460 89
* 1 18457
+ 18462 400
= 252 18463
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
imp 18461 18468
imp 18469 89
= 7 18457
imp 18471 89
all 18472
imp 18473 89
+ 18462 5
= 252 18475
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
imp 18474 18480
imp 18481 89
imp 18482 6873
imp 18470 18483
* 2022 252
s 18485
= 169 18486
imp 18487 89
all 18488
imp 18489 89
* 1 18486
+ 18491 17
= 395 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18490 18497
imp 18498 89
= 7 18486
imp 18500 89
all 18501
imp 18502 89
+ 18491 5
= 395 18504
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 18503 18509
imp 18510 89
imp 18511 104
imp 18499 18512
all 18513
= 169 18165
imp 18515 89
all 18516
imp 18517 89
+ 18170 17
= 309 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18518 18524
imp 18525 89
imp 18178 104
imp 18526 18527
all 18528
all 18529
= 400 664
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
imp 662 18535
imp 18536 89
= 400 676
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 675 18542
imp 18543 89
imp 18544 104
imp 18537 18545
all 18546
all 18547
all 18548
spec 689 112 2738
spec 18549 17 18550
spec 18530 309 18551
spec 18514 395 18552
spec 18484 1 18553
* 2277 252
s 18555
= 4380 18556
imp 18557 89
all 18558
imp 18559 89
* 1 18556
+ 18561 309
= 395 18562
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18560 18567
imp 18568 89
= 2278 2277
imp 18570 89
all 18571
imp 18572 89
= 2021 2020
imp 18574 89
all 18575
imp 18576 89
* 2020 395
s 18578
= 7 18579
imp 18580 89
all 18581
imp 18582 89
* 1 18579
+ 18584 5
= 309 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
imp 18583 18590
imp 18591 89
imp 18592 18482
imp 18577 18593
spec 18152 309 2738
spec 18594 395 18595
spec 92 4379 2738
mp 18573 18596 18597
mp 18569 18598 2738
mp 18455 18554 18599
= 169 1002
imp 18601 89
all 18602
imp 18603 89
* 1 1002
+ 18605 17
= 252 18606
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
imp 18604 18611
imp 18612 89
subst 18613 5 309 2738 2738
mp 18443 18600 18614
subst 18428 395 1 18615 2738
subst 18412 309 5 18413 18616
mp 526 2738 18617
intro 18618
mp 18092 18394 18619
intro 18620
dne 18621
intro 18622
intro 18623
gen 18624
gen 18625
mp 15809 2738 18626
mp 17860 18627 2738
intro 18628
mp 17863 18091 18629
intro 18630
mp 17866 18036 18631
intro 18632
mp 18034 18035 18633
intro 18634
intro 18635
mp 17889 2738 2738
intro 18637
intro 18638
mp 17891 2738 18639
intro 18640
dne 18641
mp 17889 18636 18642
intro 18643
mp 17860 2738 2738
intro 18645
intro 18646
mp 17891 2738 18647
intro 18648
dne 18649
mp 17860 18644 18650
intro 18651
mp 17892 18652 2738
mp 17993 2738 18653
intro 18654
gen 18655
mp 17894 2738 18656
intro 18657
dne 18658
mp 17963 2738 18659
intro 18660
gen 18661
mp 17897 17936 18662
intro 18663
dne 18664
intro 18665
mp 435 2738 2738
intro 18667
intro 18668
mp 821 2738 18669
intro 18670
dne 18671
mp 435 18666 18672
intro 18673
mp 820 2738 2738
intro 18675
intro 18676
mp 821 2738 18677
intro 18678
dne 18679
mp 820 18674 18680
intro 18681
mp 822 2738 2738
intro 18683
intro 18684
mp 824 2738 18685
intro 18686
dne 18687
mp 822 18682 18688
intro 18689
mp 232 2738 2738
intro 18691
intro 18692
mp 824 2738 18693
intro 18694
dne 18695
mp 232 18690 18696
intro 18697
mp 825 18698 2738
mp 17872 2738 18699
intro 18700
gen 18701
mp 827 2738 18702
intro 18703
dne 18704
mp 17845 2738 18705
intro 18706
gen 18707
mp 830 2738 18708
intro 18709
dne 18710
intro 18711
gen 18712
gen 18713
gen 18714
mp 1249 17818 18715
intro 18716
* 329 309
s 18718
= 7 18719
imp 18720 89
all 18721
imp 18722 89
* 1 18719
+ 18724 5
= 400 18725
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
imp 18723 18730
imp 18731 89
imp 18732 89
all 18733
imp 1193 89
all 18735
imp 18736 89
= 1669 244
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
imp 242 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
all 18747
spec 746 395 2738
spec 18748 252 18749
spec 18737 5 18750
= 169 18719
imp 18752 89
all 18753
imp 18754 89
+ 18724 17
= 400 18756
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18755 18761
imp 18762 89
* 420 400
s 18764
= 7 18765
imp 18766 89
all 18767
imp 18768 89
* 1 18765
+ 18770 5
= 511 18771
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
imp 18769 18776
imp 18777 89
= 169 961
imp 18779 89
all 18780
imp 18781 89
* 1 961
+ 18783 17
= 395 18784
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 18782 18789
imp 18790 89
= 7 961
imp 18792 89
all 18793
imp 18794 89
+ 18783 5
= 395 18796
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18795 18801
imp 18802 89
* 420 395
s 18804
= 169 18805
imp 18806 89
all 18807
imp 18808 89
* 1 18805
+ 18810 17
= 309 18811
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 18809 18816
imp 18817 89
= 7 18805
imp 18819 89
all 18820
imp 18821 89
+ 18810 5
= 309 18823
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
imp 18822 18828
imp 18829 89
imp 18830 104
imp 18818 18831
* 531 309
s 18833
= 169 18834
imp 18835 89
all 18836
imp 18837 89
* 1 18834
+ 18839 17
= 400 18840
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
imp 18838 18845
imp 18846 89
= 7 18834
imp 18848 89
all 18849
imp 18850 89
+ 18839 5
= 400 18852
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 18851 18857
imp 18858 89
imp 18859 104
imp 18847 18860
all 18861
* 329 400
s 18863
= 169 18864
imp 18865 89
all 18866
imp 18867 89
* 1 18864
+ 18869 17
= 511 18870
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
imp 18868 18875
imp 18876 89
= 7 18864
imp 18878 89
all 18879
imp 18880 89
+ 18869 5
= 511 18882
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
imp 18881 18887
imp 18888 89
imp 18889 104
imp 18877 18890
all 18891
all 18892
= 1669 664
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
imp 662 18898
imp 18899 89
= 1669 676
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
imp 675 18905
imp 18906 89
imp 18907 104
imp 18900 18908
all 18909
all 18910
all 18911
spec 689 252 2738
spec 18912 127 18913
spec 18893 17 18914
spec 18862 1 18915
spec 18832 5 18916
imp 18778 18830
imp 16257 18918
imp 399 18244
all 18920
spec 18921 17 2738
spec 18919 1 18922
mp 16249 18923 2738
mp 18732 18924 2738
mp 18803 18917 18925
mp 18791 18926 2738
subst 18778 1 5 18927 2738
mp 18763 2738 18928
intro 18929
gen 18930
mp 18734 18751 18931
intro 18932
dne 18933
intro 18934
intro 18935
intro 18936
gen 18937
gen 18938
gen 18939
gen 18940
gen 18941
gen 18942
gen 18943
mp 1218 18717 18944
intro 18945
imp 562 908
imp 308 18947
all 18948
+ 252 17
+ 18950 1
= 18951 5
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 18949 18956
imp 18957 89
imp 18958 89
imp 308 18959
imp 18960 89
imp 18961 89
all 18962
+ 395 112
+ 18964 1
= 18965 5
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 911 18970
imp 18971 89
imp 18972 89
imp 308 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
spec 921 113 2738
spec 18978 5 18979
imp 1193 251
imp 510 18981
all 18982
all 18983
imp 18984 89
imp 1522 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 1161 1132
imp 399 18994
all 18995
all 18996
imp 18997 89
all 18998
imp 1716 908
imp 308 19000
all 19001
imp 1193 1132
imp 510 19003
all 19004
all 19005
imp 19006 89
all 19007
imp 19008 89
imp 12376 19009
imp 19002 19010
imp 308 19011
= 10298 5
imp 19013 89
all 19014
imp 19015 89
imp 18243 1132
imp 1069 19017
all 19018
all 19019
imp 19020 89
all 19021
imp 19022 89
imp 19016 19023
imp 911 19024
imp 308 19025
all 19026
= 10309 5
imp 19028 89
all 19029
imp 19030 89
= 2154 1077
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 1075 19036
imp 19037 89
imp 19038 1132
imp 1069 19039
all 19040
all 19041
imp 19042 89
all 19043
imp 19044 89
imp 19031 19045
imp 911 19046
imp 308 19047
all 19048
all 19049
spec 1145 127 2738
spec 19050 112 19051
spec 19027 17 19052
spec 19012 1 19053
mp 308 19054 2738
mp 18949 19055 2738
= 1661 18950
imp 19057 89
all 19058
imp 19059 89
= 10223 18964
imp 19061 89
all 19062
imp 19063 89
imp 18969 12376
imp 19064 19065
= 10298 17
imp 19067 89
all 19068
imp 19069 89
imp 108 19016
imp 19070 19071
all 19072
spec 125 127 2738
spec 19073 13521 19074
spec 19066 1 19075
= 13521 13521
spec 19058 5 2738
refl 13521
law 19079
mp 19077 19078 19080
intro 19081
mp 19060 19076 19082
mp 18955 19083 2738
mp 5038 19056 19084
imp 18243 251
imp 1605 19086
all 19087
all 19088
imp 19089 89
imp 1926 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
* 531 112
s 19099
= 563 19100
imp 19101 89
all 19102
imp 19103 89
* 1 19100
+ 19105 127
= 5 19106
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
imp 19104 19111
imp 19112 89
= 127 17878
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 17876 19118
imp 19119 89
= 112 17878
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
imp 17876 19125
imp 19126 89
imp 19120 19127
imp 510 19128
all 19129
all 19130
imp 19131 89
imp 19113 19132
imp 19133 89
imp 19134 89
all 19135
imp 1716 993
imp 308 19137
all 19138
imp 11650 1055
imp 308 19140
all 19141
* 748 127
s 19143
= 169 19144
imp 19145 89
all 19146
imp 19147 89
* 1 19144
+ 19149 17
= 5 19150
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 19148 19155
imp 19156 89
= 252 1077
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
imp 1075 19162
imp 19163 89
imp 19164 1091
imp 1605 19165
all 19166
all 19167
imp 19168 89
imp 19157 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 451 19174
imp 19142 19175
imp 499 19176
imp 451 949
imp 308 19178
all 19179
= 5 18784
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 18782 19185
imp 19186 89
= 395 1154
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
imp 1152 19192
imp 19193 89
= 112 1154
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
imp 1152 19199
imp 19200 89
imp 19194 19201
imp 1069 19202
all 19203
all 19204
imp 19205 89
imp 19187 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 562 19211
imp 19180 19212
imp 945 19213
all 19214
spec 1107 1 2738
spec 1106 5 19216
spec 19215 112 19217
spec 19177 17 19218
mp 387 19219 2738
mp 19139 19220 2738
= 18965 17
imp 19222 89
all 19223
imp 19224 89
= 113 18964
imp 19226 89
all 19227
imp 19228 89
+ 309 127
= 128 19230
imp 19231 89
all 19232
imp 19233 89
+ 19230 1
= 19235 5
imp 19236 89
all 19237
imp 19238 89
imp 19239 1117
imp 19234 19240
spec 12385 18950 12386
spec 19241 5 19242
+ 17 252
= 19244 18950
spec 19227 252 2738
spec 13560 252 13561
mp 19245 19246 19247
intro 19248
mp 19229 19243 19249
mp 19225 19250 2738
mp 117 19221 19251
imp 18266 251
imp 6046 19253
all 19254
all 19255
imp 19256 89
imp 11567 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
spec 19263 1 2738
imp 1193 19127
imp 510 19267
all 19268
all 19269
imp 19270 89
imp 19113 19271
imp 19272 89
spec 19093 17 2738
mp 19113 2738 2738
= 252 18171
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
imp 18169 19280
imp 19281 89
= 127 18171
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 18169 19287
imp 19288 89
imp 19282 19289
imp 11401 19290
= 252 1154
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 1152 19296
imp 19297 89
imp 19194 19298
imp 6046 19299
all 19300
spec 19301 5 2738
spec 19291 1 19302
mp 510 19303 2738
* 329 511
s 19305
= 7 19306
imp 19307 89
all 19308
imp 19309 89
* 1 19306
+ 19311 5
= 1669 19312
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
imp 19310 19317
imp 19318 89
imp 19319 19282
imp 11401 19320
imp 18266 19194
imp 6046 19322
all 19323
spec 19324 5 2738
spec 19321 1 19325
mp 510 19326 2738
mp 1193 19327 2738
mp 19120 19304 19328
intro 19329
intro 19330
gen 19331
gen 19332
mp 19270 19275 19333
intro 19334
mp 19273 19274 19335
intro 19336
mp 19095 19266 19337
intro 19338
intro 19339
mp 19131 2738 2738
intro 19341
intro 19342
mp 19133 2738 19343
intro 19344
dne 19345
mp 19131 19340 19346
intro 19347
intro 19275
intro 19349
mp 19133 2738 19350
intro 19351
dne 19352
mp 19113 19348 19353
intro 19354
mp 19134 19355 2738
mp 19265 2738 19356
intro 19357
gen 19358
mp 19136 19252 19359
intro 19360
dne 19361
mp 19098 2738 19362
intro 19363
gen 19364
mp 18999 19085 19365
intro 19366
dne 19367
intro 19368
mp 18955 2738 2738
intro 19370
intro 19371
mp 18957 2738 19372
intro 19373
dne 19374
mp 18955 19369 19375
intro 19376
mp 18949 2738 2738
intro 19378
intro 19379
mp 18957 2738 19380
intro 19381
dne 19382
mp 18949 19377 19383
intro 19384
mp 18958 2738 2738
intro 19386
intro 19387
mp 18960 2738 19388
intro 19389
dne 19390
mp 18958 19385 19391
intro 19392
mp 308 2738 2738
intro 19394
intro 19395
mp 18960 2738 19396
intro 19397
dne 19398
mp 308 19393 19399
intro 19400
mp 18961 19401 2738
mp 18993 2738 19402
intro 19403
gen 19404
mp 18963 18980 19405
intro 19406
dne 19407
gen 19408
gen 19409
gen 19410
gen 19411
mp 1178 18946 19412
intro 19413
imp 1161 19127
imp 6560 19415
all 19416
all 19417
imp 19418 89
all 19419
imp 19420 89
imp 451 19421
all 19422
= 25 17
imp 19424 89
all 19425
imp 19426 89
spec 19422 5 2738
spec 92 5 2738
mp 19427 19428 19429
intro 19430
= 169 420
imp 19432 89
all 19433
imp 19434 89
imp 19435 19415
all 19436
all 19437
imp 19438 89
all 19439
imp 19440 89
imp 1000 19441
imp 19422 19442
all 19443
= 2 17
imp 19445 89
all 19446
imp 19447 89
imp 236 1133
all 19449
all 19450
imp 19451 89
all 19452
imp 19453 89
imp 19448 19454
ind 19422
= 0 244
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
imp 242 19461
imp 19462 89
imp 17885 19463
imp 236 19464
all 19465
all 19466
spec 19452 0 2738
= 169 17
imp 19469 89
all 19470
imp 19471 89
spec 181 5 2738
= 330 0
imp 19474 89
all 19475
imp 19476 89
imp 97 4651
imp 19477 19478
= 563 17
imp 19480 89
all 19481
imp 19482 89
imp 108 1746
imp 19483 19484
all 19485
spec 125 6 2738
spec 19486 0 19487
spec 19479 5 19488
mp 236 19489 2738
spec 97 5 2738
mp 19448 19490 19491
mp 19472 19473 19492
intro 19493
dne 19494
intro 19495
intro 19496
gen 19497
gen 19498
mp 19467 19468 19499
intro 19500
intro 19501
mp 19455 19456 19502
mp 451 2738 2738
= 169 531
imp 19505 89
all 19506
imp 19507 89
imp 1193 1091
imp 19508 19509
all 19510
all 19511
imp 19512 89
all 19513
imp 19514 89
imp 18178 89
all 19516
imp 1161 89
all 19518
imp 19519 89
= 511 244
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
imp 242 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
all 19530
spec 746 252 2738
spec 19531 127 19532
spec 19520 5 19533
imp 18243 19201
imp 752 19535
all 19536
all 19537
imp 19538 89
all 19539
imp 19540 89
* 420 252
s 19542
= 169 19543
imp 19544 89
all 19545
imp 19546 89
* 1 19543
+ 19548 17
= 5 19549
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
imp 19547 19554
imp 19555 89
imp 19298 19201
imp 399 19557
all 19558
all 19559
imp 19560 89
imp 19556 19561
imp 19562 89
imp 19563 89
all 19564
= 59 395
imp 19566 89
all 19567
imp 19568 89
imp 1716 19569
imp 308 19570
all 19571
* 531 395
s 19573
= 169 19574
imp 19575 89
all 19576
imp 19577 89
* 1 19574
+ 19579 17
= 5 19580
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
imp 19578 19585
imp 19586 89
= 395 1186
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
imp 1184 19592
imp 19593 89
= 112 1186
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 1184 19599
imp 19600 89
imp 19594 19601
imp 510 19602
all 19603
all 19604
imp 19605 89
imp 19587 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
imp 1716 19611
imp 19572 19612
imp 1647 19613
= 59 309
imp 19615 89
all 19616
imp 19617 89
imp 451 19618
imp 308 19619
all 19620
= 5 18756
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 18755 19626
imp 19627 89
= 309 18236
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
imp 18234 19633
imp 19634 89
= 112 18236
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
imp 18234 19640
imp 19641 89
imp 19635 19642
imp 1069 19643
all 19644
all 19645
imp 19646 89
imp 19628 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 11650 19652
imp 19621 19653
imp 2307 19654
all 19655
= 400 1077
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
imp 1075 19661
imp 19662 89
imp 19663 1091
imp 1069 19664
all 19665
all 19666
imp 19667 89
imp 1065 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 451 19673
imp 1058 19674
imp 499 19675
all 19676
all 19677
spec 1107 5 2738
spec 19678 112 19679
spec 19656 17 19680
spec 19614 1 19681
mp 945 19682 2738
imp 11675 19569
imp 308 19684
spec 19685 1 2738
mp 308 19686 2738
imp 5038 108
imp 12610 19688
spec 124 112 17751
spec 19689 252 19690
mp 562 19691 2738
mp 12372 19692 2738
mp 11650 19687 19693
intro 19694
intro 19695
gen 19696
mp 952 19683 19697
= 10298 127
imp 19699 89
all 19700
imp 19701 89
imp 19031 108
imp 18383 19703
spec 124 395 17751
spec 19704 112 19705
* 420 309
s 19707
= 7 19708
imp 19709 89
all 19710
imp 19711 89
* 1 19708
+ 19713 5
= 400 19714
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
imp 19712 19719
imp 19720 89
imp 19721 12069
imp 1193 12112
all 19723
= 8 1669
imp 19725 89
all 19726
imp 19727 89
imp 18744 19728
all 19729
all 19730
spec 1112 395 2738
spec 19731 252 19732
spec 19724 17 19733
spec 19722 1 19734
mp 18178 19735 2738
mp 11675 19706 19736
mp 19702 19737 2738
mp 562 19698 19738
imp 18266 19601
imp 15199 19740
all 19741
all 19742
imp 19743 89
all 19744
imp 19745 89
spec 19744 1 2738
imp 3836 89
= 330 309
imp 19749 89
all 19750
imp 19751 89
= 395 18882
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 18881 19757
imp 19758 89
= 127 18882
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 18881 19764
imp 19765 89
imp 19759 19766
imp 19752 19767
= 252 18236
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
imp 18234 19773
imp 19774 89
imp 19635 19775
imp 1605 19776
all 19777
spec 19778 5 2738
spec 19768 1 19779
mp 399 19780 2738
* 329 1669
s 19782
= 7 19783
imp 19784 89
all 19785
imp 19786 89
* 1 19783
+ 19788 5
= 2154 19789
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
imp 19787 19794
imp 19795 89
imp 19796 19759
imp 19752 19797
imp 18290 19635
imp 1605 19799
all 19800
spec 19801 5 2738
spec 19798 1 19802
mp 399 19803 2738
mp 18243 19804 2738
mp 19298 19781 19805
intro 19806
spec 18385 252 18386
spec 6025 252 6026
mp 752 19809 2738
mp 12396 19808 19810
mp 19748 19811 2738
mp 399 19807 19812
mp 19201 2738 19813
intro 19814
* 6 400
s 19816
= 169 19817
imp 19818 89
all 19819
imp 19820 89
* 1 19817
+ 19822 17
= 127 19823
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
imp 19821 19828
imp 19829 89
subst 1406 5 252 2738 5937
* 748 511
s 19832
= 7 19833
imp 19834 89
all 19835
imp 19836 89
* 1 19833
+ 19838 5
= 1669 19839
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 19837 19844
imp 19845 89
* 4379 400
s 19847
= 7 19848
imp 19849 89
all 19850
imp 19851 89
* 1 19848
+ 19853 5
= 127 19854
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 19852 19859
imp 19860 89
= 563 19833
imp 19862 89
all 19863
imp 19864 89
+ 19838 127
= 1669 19866
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
imp 19865 19871
imp 19872 89
* 4379 1669
s 19874
= 1717 19875
imp 19876 89
all 19877
imp 19878 89
* 1 19875
+ 19880 252
= 2154 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
imp 19879 19886
imp 19887 89
= 7 19875
imp 19889 89
all 19890
imp 19891 89
+ 19880 5
= 2154 19893
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
imp 19892 19898
imp 19899 89
imp 19900 4888
imp 19888 19901
* 2277 2154
s 19903
= 169 19904
imp 19905 89
all 19906
imp 19907 89
* 1 19904
+ 19909 17
= 2012 19910
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 19908 19915
imp 19916 89
= 7 19904
imp 19918 89
all 19919
imp 19920 89
+ 19909 5
= 2012 19922
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
imp 19921 19927
imp 19928 89
imp 19929 104
imp 19917 19930
all 19931
* 329 2012
s 19933
= 169 19934
imp 19935 89
all 19936
imp 19937 89
* 1 19934
+ 19939 17
= 2160 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19938 19945
imp 19946 89
= 7 19934
imp 19948 89
all 19949
imp 19950 89
+ 19939 5
= 2160 19952
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
imp 19951 19957
imp 19958 89
imp 19959 104
imp 19947 19960
all 19961
all 19962
= 2756 664
imp 19964 89
all 19965
imp 19966 89
imp 19967 89
imp 662 19968
imp 19969 89
= 2756 676
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 675 19975
imp 19976 89
imp 19977 104
imp 19970 19978
all 19979
all 19980
all 19981
spec 689 511 2738
spec 19982 400 19983
spec 19963 252 19984
spec 19932 112 19985
spec 19902 1 19986
mp 19873 19987 2738
mp 19846 19988 2738
subst 19861 112 1 19989 2738
intro 19990
* 6 1669
s 19992
= 169 19993
imp 19994 89
all 19995
imp 19996 89
* 1 19993
+ 19998 17
= 2154 19999
imp 20000 89
all 20001
imp 20002 89
imp 20003 89
imp 19997 20004
imp 20005 89
refl 252
law 20007
subst 4793 252 5 19831 20008
subst 20006 5 252 20009 2738
mp 19846 19991 20010
subst 19830 252 5 19831 20011
mp 19201 2738 20012
intro 20013
mp 19748 19815 20014
intro 20015
dne 20016
intro 20017
intro 20018
gen 20019
gen 20020
mp 19538 19747 20021
intro 20022
intro 20023
mp 19560 2738 2738
intro 20025
intro 20026
mp 19562 2738 20027
intro 20028
dne 20029
mp 19560 20024 20030
intro 20031
mp 19556 2738 2738
intro 20033
intro 20034
mp 19562 2738 20035
intro 20036
dne 20037
mp 19556 20032 20038
intro 20039
mp 19563 20040 2738
mp 19746 2738 20041
intro 20042
gen 20043
mp 19565 19739 20044
intro 20045
dne 20046
mp 19541 2738 20047
intro 20048
gen 20049
mp 19517 19534 20050
intro 20051
dne 20052
mp 19515 2738 20053
intro 20054
gen 20055
mp 19420 19504 20056
intro 20057
dne 20058
intro 20059
= 25 168
imp 20061 89
all 20062
imp 20063 89
imp 186 108
imp 20064 20065
spec 124 193 17751
spec 20066 17 20067
spec 102 1 2738
mp 102 20068 20069
mp 1000 20070 2738
mp 451 20060 20071
intro 20072
intro 20073
gen 20074
mp 19444 19503 20075
mp 19423 19431 20076
intro 20077
intro 20078
intro 20079
gen 20080
gen 20081
gen 20082
gen 20083
mp 1146 19414 20084
intro 20085
mp 248 2738 2738
intro 20087
intro 20088
mp 250 2738 20089
intro 20090
dne 20091
+ 5 243
= 20093 127
spec 12608 243 2738
* 5 658
+ 17 20096
= 20097 1
subst 4714 127 244 2738 12443
spec 10025 243 10026
subst 20098 244 127 20099 20100
mp 20094 20095 20101
intro 20102
mp 12610 2738 20103
intro 20104
gen 20105
mp 247 20092 20106
intro 20107
dne 20108
intro 20109
gen 20110
gen 20111
gen 20112
gen 20113
mp 1113 20086 20114
intro 20115
s 16510
* 20117 1
* 19543 17
s 20119
= 20118 20120
imp 20121 89
all 20122
imp 20123 89
imp 1360 20124
all 20125
imp 20126 89
all 20127
imp 204 949
imp 308 20129
all 20130
* 6 395
s 20132
* 20133 1
* 18165 17
s 20135
= 20134 20136
imp 20137 89
all 20138
imp 20139 89
imp 1000 20140
all 20141
imp 20142 89
all 20143
imp 20144 89
imp 20131 20145
imp 945 20146
spec 1017 17 2738
spec 20147 5 20148
mp 499 20149 2738
mp 1058 20150 2738
= 330 19543
imp 20152 89
all 20153
imp 20154 89
+ 19548 112
= 5 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20155 20161
imp 20162 89
imp 1161 19201
imp 399 20164
all 20165
all 20166
imp 20167 89
imp 20163 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
* 658 5
s 20174
* 657 252
+ 20176 17
* 20175 20177
+ 252 20178
= 20179 664
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
imp 662 20184
imp 20185 89
* 19574 112
s 20187
* 19573 309
+ 20189 127
* 20188 20190
+ 309 20191
= 20192 1077
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 1075 20197
imp 20198 89
imp 1084 20199
imp 1069 20200
all 20201
all 20202
imp 20203 89
imp 20186 20204
imp 20205 89
s 643
* 237 127
+ 20208 5
* 20207 20209
+ 127 20210
spec 20171 20211 2738
= 25 657
imp 20213 89
all 20214
imp 20215 89
imp 121 6024
spec 175 5 2738
spec 20217 237 20218
= 128 657
imp 20220 89
all 20221
imp 20222 89
= 25 127
imp 20224 89
all 20225
imp 20226 89
imp 5038 121
imp 12326 20228
spec 12986 112 12987
spec 20229 237 20230
mp 20227 20231 2738
+ 4932 1
= 20233 657
imp 20234 89
all 20235
imp 20236 89
= 128 4932
imp 20238 89
all 20239
imp 20240 89
= 1661 4943
imp 20242 89
all 20243
imp 20244 89
= 5579 5
imp 20246 89
all 20247
imp 20248 89
imp 20249 5038
imp 20245 20250
= 10223 17
imp 20252 89
all 20253
imp 20254 89
imp 108 12376
imp 20255 20256
all 20257
spec 125 112 2738
spec 20258 4956 20259
spec 20251 237 20260
= 112 4956
imp 4888 5038
spec 110 112 2738
spec 20263 4956 20264
= 1 4932
refl 4956
law 20267
subst 20266 4956 112 4993 20268
mp 20262 20265 20269
mp 20241 20261 20270
= 5579 421
imp 20272 89
all 20273
imp 20274 89
imp 5038 20275
imp 16396 20276
= 304 531
imp 20278 89
all 20279
imp 20280 89
= 5666 532
imp 20282 89
all 20283
imp 20284 89
imp 108 20285
imp 20281 20286
all 20287
= 5666 148
imp 20289 89
all 20290
imp 20291 89
imp 108 20292
imp 499 20293
all 20294
all 20295
spec 157 51 2738
spec 20296 168 20297
spec 20288 112 20298
spec 20277 112 20299
spec 483 17 2738
mp 16392 20300 20301
mp 5034 20302 5092
mp 20237 20271 20303
mp 20223 20232 20304
mp 20216 20219 20305
mp 662 2738 20306
* 1 20209
+ 20308 127
* 20309 238
+ 20310 5
= 20211 20311
spec 20181 20309 2738
s 1032
* 20314 20177
+ 252 20315
* 1 20177
+ 20317 252
* 20318 658
+ 20319 17
= 20316 20320
* 19543 1
s 20322
* 19542 395
+ 20324 5
* 20323 20325
+ 395 20326
* 1 20325
+ 20328 395
* 20329 19543
+ 20330 5
= 20327 20331
all 20332
* 19574 1
s 20334
* 19573 17
+ 20336 5
* 20335 20337
+ 17 20338
* 1 20337
+ 20340 17
* 20341 19574
+ 20342 5
= 20339 20343
all 20344
all 20345
spec 1030 237 2738
spec 20346 127 20347
spec 20333 5 20348
spec 20321 1 20349
mp 20312 20313 20350
intro 20351
mp 20183 20307 20352
intro 20353
mp 20186 2738 20354
* 1071 1
= 20356 20191
imp 20357 89
all 20358
imp 20359 89
* 18719 1
= 20361 5
imp 20362 89
all 20363
imp 20364 89
+ 400 5
= 20366 18756
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
imp 18755 20371
imp 20372 89
imp 20365 20373
imp 18763 20374
+ 20324 112
* 20120 20376
= 169 18765
imp 20378 89
all 20379
imp 20380 89
+ 18770 17
= 511 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20381 20387
imp 20388 89
* 18765 1
= 20390 5
imp 20391 89
all 20392
imp 20393 89
+ 511 5
= 20395 20382
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 20381 20400
imp 20401 89
imp 20394 20402
imp 20389 20403
all 20404
= 169 19306
imp 20406 89
all 20407
imp 20408 89
+ 19311 17
= 1669 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
imp 20409 20415
imp 20416 89
* 19306 1
= 20418 5
imp 20419 89
all 20420
imp 20421 89
+ 1669 5
= 20423 20410
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 20409 20428
imp 20429 89
imp 20422 20430
imp 20417 20431
all 20432
all 20433
= 2154 664
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 662 20439
imp 20440 89
+ 2154 5
= 20442 664
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
imp 662 20447
imp 20448 89
imp 1036 20449
imp 20441 20450
all 20451
all 20452
all 20453
spec 1050 395 2738
spec 20454 252 20455
spec 20434 5 20456
spec 20405 1 20457
spec 20375 20377 20458
mp 1084 20459 2738
= 20356 20188
imp 20461 89
all 20462
imp 20463 89
* 748 309
s 20465
* 20466 127
s 20467
= 20361 20468
imp 20469 89
all 20470
imp 20471 89
* 20468 5
= 20361 20473
imp 20474 89
all 20475
imp 20476 89
imp 20472 20477
= 20390 17
imp 20479 89
all 20480
imp 20481 89
= 20390 69
imp 20483 89
all 20484
imp 20485 89
imp 20482 20486
all 20487
spec 893 20117 2738
spec 20488 20120 20489
spec 20478 20376 20490
* 6 309
s 20492
* 20493 1
= 20494 20468
imp 20495 89
all 20496
imp 20497 89
imp 6195 20498
spec 20499 5 2738
mp 1069 20500 2738
mp 20464 20491 20501
mp 20360 20460 20502
intro 20503
intro 20504
gen 20505
gen 20506
mp 20203 20355 20507
intro 20508
mp 20206 20212 20509
intro 20510
mp 20173 2738 20511
intro 20512
gen 20513
mp 20128 20151 20514
intro 20515
dne 20516
intro 20517
intro 20518
intro 20519
gen 20520
gen 20521
gen 20522
gen 20523
mp 1108 20116 20524
intro 20525
mp 662 2738 2738
intro 20527
intro 20528
mp 670 2738 20529
intro 20530
dne 20531
mp 662 2738 20532
mp 668 2738 2738
intro 20534
intro 20535
mp 670 2738 20536
intro 20537
dne 20538
+ 395 17
= 20540 20156
imp 20541 89
all 20542
imp 20543 89
= 20322 17
imp 20545 89
all 20546
+ 309 112
+ 19579 127
= 20548 20549
imp 20550 89
all 20551
imp 20552 89
* 8 19543
+ 20554 112
= 20540 20555
spec 20551 8 2738
* 18 19574
+ 20558 127
= 13559 20559
* 5 19543
+ 20561 112
subst 3366 395 20562 2738 8099
* 17 19574
+ 20564 127
+ 20565 1
= 20566 20559
* 19574 5
= 1 20568
refl 20322
law 20570
subst 20569 20322 17 2738 20571
subst 1387 17 20322 20572 15963
+ 20565 20568
= 20574 1
* 1 10358
* 5 10358
+ 253 112
+ 20577 20578
+ 5 20579
+ 10000 20580
+ 20576 20581
+ 1 20582
= 1 20559
= 20559 1
+ 20577 253
+ 5 20586
+ 10000 20587
+ 20576 20588
+ 1 20589
+ 20590 112
* 5 10365
* 17 10365
+ 20593 15954
+ 17 20594
+ 691 20595
+ 20592 20596
+ 5 20597
+ 20598 127
= 20599 1
+ 20589 112
+ 1 20601
+ 20597 127
+ 5 20603
= 20604 8
= 20603 1
+ 20588 112
+ 20576 20607
+ 20596 127
+ 20592 20609
+ 20592 1
= 20610 20611
= 20609 1
+ 20587 112
+ 10000 20614
+ 20595 127
+ 691 20616
= 20617 10008
= 20616 1
+ 20586 112
+ 5 20620
+ 20594 127
+ 17 20622
= 20623 25
+ 20594 1
+ 15954 1
+ 20593 20626
= 20625 20627
* 112 10492
+ 20629 5
+ 20630 1
+ 20629 8
= 20631 20632
all 20633
spec 23 20577 2738
spec 20634 253 20635
spec 20628 112 20636
refl 20621
law 20638
subst 20624 20620 20579 20637 20639
+ 20595 1
+ 17 20625
= 20641 20642
+ 112 8
= 159 20644
all 20645
spec 23 5 2738
spec 20646 20586 20647
spec 20643 112 20648
subst 20619 20621 20580 20640 20649
refl 20615
law 20651
subst 20618 20614 20580 20650 20652
+ 20596 1
+ 691 20641
= 20654 20655
spec 10080 20587 10081
spec 20656 112 20657
subst 20613 20615 20581 20653 20658
refl 20608
law 20660
subst 20612 20607 20581 20659 20661
+ 20597 1
+ 20592 20654
= 20663 20664
* 17 10492
+ 20666 5
+ 20667 1
+ 20666 8
= 20668 20669
all 20670
spec 23 20576 2738
spec 20671 20588 20672
spec 20665 112 20673
subst 20606 20608 20582 20662 20674
refl 20602
law 20676
subst 20605 20601 20582 20675 20677
+ 20598 1
+ 5 20663
= 20679 20680
spec 23 1 2738
spec 22 20589 20682
spec 20681 112 20683
subst 20600 20602 20583 20678 20684
= 20559 4969
= 20558 1
+ 10358 252
+ 51 20688
* 13 20689
+ 5 17
+ 10365 395
+ 51 20692
* 20691 20693
= 20694 1
+ 20576 10000
+ 1 20696
+ 20697 20587
+ 20592 691
+ 5 20699
+ 20700 20595
= 20701 1
+ 20696 20587
+ 1 20703
+ 20699 20595
+ 5 20705
= 20706 8
+ 20699 1
+ 20592 10008
= 20708 20709
spec 20671 10000 20672
spec 20710 20587 20711
refl 20704
law 20713
subst 20707 20703 20589 20712 20714
+ 20700 1
+ 5 20708
= 20716 20717
spec 22 20696 20682
spec 20718 20587 20719
subst 20702 20704 20590 20715 20720
* 1 20689
* 5 20689
+ 20722 20723
* 5 20693
* 17 20693
+ 20725 20726
= 20727 1
+ 20697 20723
+ 20700 20726
= 20730 20716
= 20726 1
* 5 51
* 5 20688
+ 20733 20734
* 17 20692
+ 11829 20736
= 20737 1
+ 5 20734
+ 17 20736
= 20740 25
+ 10365 1
* 17 20742
+ 20593 70
= 20743 20744
* 112 8
+ 148 882
= 20746 20747
all 20748
spec 74 5 2738
spec 20749 10358 20750
spec 20745 252 20751
refl 20739
law 20753
subst 20741 20734 20586 20752 20754
+ 1 20736
= 20737 20756
refl 20735
law 20758
subst 20757 20733 5 15147 20759
subst 20738 20739 20587 20755 20760
* 17 304
+ 11829 70
= 20762 20763
spec 20749 51 20750
spec 20764 20688 20765
subst 20732 20735 20587 20761 20766
refl 20729
law 20768
subst 20731 20723 20587 20767 20769
+ 1 20726
= 20727 20771
= 20725 1
* 1 20688
+ 52 20774
* 5 20692
+ 20733 20776
= 20777 1
+ 1 20774
+ 5 20776
= 20780 8
* 5 20742
+ 20592 59
= 20782 20783
spec 74 1 2738
spec 73 10358 20785
spec 20784 252 20786
refl 20779
law 20788
subst 20781 20774 20696 20787 20789
+ 1 20776
= 20777 20791
spec 53 1 2738
refl 20775
law 20794
subst 20792 52 1 20793 20795
subst 20778 20779 20697 20790 20796
* 5 304
+ 20733 59
= 20798 20799
spec 73 51 20785
spec 20800 20688 20801
subst 20773 20775 20697 20797 20802
refl 20724
law 20804
subst 20772 20722 20697 20803 20805
subst 20728 20729 20698 20770 20806
* 20691 1
+ 59 70
= 20808 20809
spec 80 1 2738
spec 79 5 20811
spec 20810 20689 20812
subst 20695 20724 20698 20807 20813
subst 20695 20698 20590 20721 20814
* 13 19543
* 20691 19574
= 20817 20808
= 19574 1
+ 20688 51
+ 20692 51
= 20821 1
+ 51 252
+ 10358 20823
+ 10365 304
+ 51 20742
= 20825 20826
+ 10492 8
+ 10492 1
+ 5 20829
= 20828 20830
all 20831
spec 34 10358 2738
spec 20832 51 20833
spec 20827 252 20834
+ 10358 15484
+ 395 51
+ 10365 20837
= 20838 20742
spec 10225 51 10226
refl 20836
law 20841
subst 20839 15484 20823 20840 20842
+ 20692 1
+ 10365 10223
= 20844 20845
+ 10492 5
+ 20847 1
= 20848 20828
all 20849
spec 23 10358 2738
spec 20850 252 20851
spec 20846 51 20852
subst 20822 20836 20824 20843 20853
subst 20822 20824 20689 20835 20854
s 20688
= 1 20821
+ 20688 0
s 20858
+ 20692 0
s 20860
= 20861 193
add0 20688
law 20863
refl 20859
law 20865
subst 20862 20858 20688 20864 20866
addS 20688 0
law 20868
subst 20822 20859 20856 20867 20869
refl 20820
law 20871
subst 20857 20820 20856 20870 20872
= 19574 193
= 19573 1
* 15471 252
* 20823 395
= 20877 1
+ 252 10358
spec 10225 10358 10226
+ 4943 10358
+ 5014 10365
+ 1 10365
= 20882 20883
refl 20881
law 20885
subst 20884 4943 252 5889 20886
* 20823 1
+ 55 9851
= 20888 20889
spec 11904 127 11905
spec 20890 252 20891
subst 20878 20881 20879 20887 20892
subst 20878 20879 20688 20880 20893
= 19573 10054
= 531 1
= 1 15484
= 15484 1
= 15072 193
refl 4979
law 20900
subst 20899 4978 127 5924 20901
addS 127 0
law 20903
subst 20898 4979 420 20902 20904
refl 4973
law 20906
subst 20897 4973 420 20905 20907
subst 20896 4973 15471 15487 20908
refl 19542
law 20910
subst 20895 420 15471 20909 20911
subst 20875 20876 20688 20894 20912
refl 19543
law 20914
subst 20874 19542 20688 20913 20915
subst 20819 20856 20820 20873 20916
subst 20819 20820 20689 20855 20917
refl 20816
law 20919
subst 20818 19543 20689 20918 20920
= 20558 19579
spec 10025 1 10026
refl 20554
law 20924
subst 20922 8 13 20923 20925
subst 20687 20816 20690 20921 20926
subst 20687 20690 20590 20815 20927
refl 20555
law 20929
subst 20686 20554 20590 20928 20930
subst 20585 20591 20583 20685 20931
subst 20584 20555 20583 20932 20930
+ 20580 20697
+ 15954 127
+ 20593 20935
+ 17 20936
+ 20937 20700
= 20938 1
+ 10000 20579
+ 20576 20940
+ 1 20941
+ 5 20942
+ 691 20936
+ 20592 20944
+ 5 20945
+ 17 20946
= 20947 1
+ 5 20941
+ 1 20949
+ 17 20945
+ 5 20951
= 20952 8
= 20951 1
+ 5 20940
+ 20576 20955
+ 17 20944
+ 20592 20957
= 20958 20611
+ 17 10008
= 20960 10075
+ 5 113
= 20644 20962
all 20963
spec 34 5 2738
spec 20964 10000 20965
spec 20961 20579 20966
refl 20956
law 20968
subst 20959 20955 20581 20967 20969
+ 17 20611
+ 20592 25
= 20971 20972
spec 20964 20576 20965
spec 20973 20940 20974
subst 20954 20956 20582 20970 20975
refl 20950
law 20977
subst 20953 20949 20582 20976 20978
spec 20964 1 20965
spec 32 20941 20980
subst 20948 20950 20583 20979 20981
+ 20579 20697
+ 5 20983
+ 20936 20700
+ 17 20985
= 20986 25
= 20985 1
+ 10000 20578
+ 20576 20989
+ 1 20990
+ 20577 20991
+ 691 20935
+ 20592 20993
+ 5 20994
+ 20593 20995
= 20996 1
+ 20577 20990
+ 1 20998
+ 20593 20994
+ 5 21000
= 21001 8
= 21000 1
+ 20577 20989
+ 20576 21004
+ 20593 20993
+ 20592 21006
= 21007 20611
+ 20593 10008
+ 20593 1
+ 691 21010
= 21009 21011
+ 20629 1
+ 5 21013
= 20632 21014
all 21015
spec 34 20577 2738
spec 21016 10000 21017
spec 21012 20578 21018
refl 21005
law 21020
subst 21008 21004 20940 21019 21021
+ 20593 20611
+ 20592 21010
= 21023 21024
spec 21016 20576 21017
spec 21025 20989 21026
subst 21003 21005 20941 21022 21027
refl 20999
law 21029
subst 21002 20998 20941 21028 21030
+ 20593 8
+ 5 21010
= 21032 21033
spec 21016 1 21017
spec 21034 20990 21035
subst 20997 20999 20942 21031 21036
+ 20578 20697
+ 20577 21038
+ 20935 20700
+ 20593 21040
= 21041 21010
= 21040 1
+ 10000 112
+ 20576 21044
+ 1 21045
+ 253 21046
+ 691 127
+ 20592 21048
+ 5 21049
+ 15954 21050
= 21051 1
+ 253 21045
+ 1 21053
+ 15954 21049
+ 5 21055
= 21056 8
= 21055 1
+ 253 21044
+ 20576 21059
+ 15954 21048
+ 20592 21061
= 21062 20611
+ 15954 10008
+ 691 20626
= 21064 21065
+ 16965 8
+ 16965 1
+ 5 21068
= 21067 21069
all 21070
spec 34 253 2738
spec 21071 10000 21072
spec 21066 112 21073
refl 21060
law 21075
subst 21063 21059 20989 21074 21076
+ 15954 20611
+ 20592 20626
= 21078 21079
spec 21071 20576 21072
spec 21080 21044 21081
subst 21058 21060 20990 21077 21082
refl 21054
law 21084
subst 21057 21053 20990 21083 21085
+ 15954 8
+ 5 20626
= 21087 21088
spec 21071 1 21072
spec 21089 21045 21090
subst 21052 21054 20991 21086 21091
+ 112 20697
+ 253 21093
+ 127 20700
+ 15954 21095
= 21096 20626
= 21095 1
+ 112 20696
+ 1 21099
+ 127 20699
+ 5 21101
= 21102 8
= 21101 1
+ 112 10000
+ 20576 21105
+ 127 691
+ 20592 21107
= 21108 20611
spec 4970 10000 4971
refl 21106
law 21111
subst 21109 21105 21044 21110 21112
+ 127 20611
+ 20592 128
= 21114 21115
+ 252 8
+ 5 1661
= 21117 21118
all 21119
spec 34 112 2738
spec 21120 20576 21121
spec 21116 10000 21122
subst 21104 21106 21045 21113 21123
refl 21100
law 21125
subst 21103 21099 21045 21124 21126
spec 21120 1 21121
spec 15478 20696 21128
subst 21098 21100 21046 21127 21129
refl 21094
law 21131
subst 21097 21093 21046 21130 21132
+ 20935 1
+ 15954 128
= 21134 21135
+ 16965 5
+ 21137 1
= 21138 21067
all 21139
spec 23 253 2738
spec 21140 112 21141
spec 21136 20697 21142
subst 21043 21094 21047 21133 21143
subst 21043 21047 20991 21092 21144
refl 21039
law 21146
subst 21042 21038 20991 21145 21147
+ 20936 1
+ 20593 21134
= 21149 21150
spec 20634 20578 20635
spec 21151 20697 21152
subst 20988 21039 20992 21148 21153
subst 20988 20992 20942 21037 21154
refl 20984
law 21156
subst 20987 20983 20942 21155 21157
+ 20937 1
+ 17 21149
= 21159 21160
spec 20646 20579 20647
spec 21161 20697 21162
subst 20939 20984 20943 21158 21163
subst 20939 20943 20583 20982 21164
+ 20580 20322
+ 20937 20568
= 21167 21159
= 20568 1
* 20689 1
* 20693 5
= 21171 1
* 20688 1
+ 55 21173
* 20692 5
+ 218 21175
= 21176 1
+ 1 21173
+ 5 21175
= 21179 8
= 21175 1
* 10358 1
+ 21182 9851
* 10365 5
+ 21184 9618
= 21185 1
+ 20576 9851
+ 20592 9618
= 21188 20611
refl 21187
law 21190
subst 21189 9851 10000 10057 21191
= 21185 10239
= 21184 1
* 127 10000
* 252 691
= 21196 1
* 15363 252
* 253 1
* 5 9851
= 21199 21200
spec 85 127 15359
spec 21201 252 21202
* 6561 252
* 9566 395
= 21205 10054
spec 10473 1 10474
refl 21204
law 21208
subst 21206 6561 15363 21207 21209
= 1 21205
spec 10537 1 10538
spec 15373 252 21212
subst 21211 21204 21195 21213 21209
subst 21197 21204 21198 21210 21214
subst 21197 21198 20576 21203 21215
* 127 9851
* 252 9618
= 21218 9851
refl 21217
law 21220
subst 21219 9851 10000 10057 21221
spec 10552 1 10553
subst 21194 21217 21195 21222 21223
subst 21194 21195 20576 21216 21224
refl 21183
law 21226
subst 21193 21182 20576 21225 21227
subst 21186 21187 20696 21192 21228
* 20692 1
+ 10550 10053
= 21230 21231
* 20847 1
* 10492 1
+ 21234 59
= 21233 21235
all 21236
spec 80 10358 2738
spec 21237 252 21238
spec 21232 1 21239
subst 21181 21183 20696 21229 21240
refl 21178
law 21242
subst 21180 21173 20696 21241 21243
+ 1 21175
= 21176 21245
refl 21174
law 21247
subst 21246 55 1 6643 21248
subst 21177 21178 20697 21244 21249
* 20693 1
+ 55 21230
= 21251 21252
spec 11904 20688 11905
spec 21253 1 21254
subst 21172 21174 20697 21250 21255
= 20568 64
subst 21257 19543 20689 20918 20571
subst 21169 21170 20697 21256 21258
refl 21166
law 21260
subst 21168 20322 20697 21259 21261
+ 1 20568
= 20574 21263
= 20565 1
= 20565 4969
= 20564 1
= 20564 70
refl 20561
law 21269
subst 21268 19543 20689 20918 21270
subst 21267 20723 20587 20767 21271
refl 20562
law 21273
subst 21266 20561 20587 21272 21274
subst 21265 20614 20580 20650 21275
+ 20562 20322
refl 21277
law 21278
subst 21264 20562 20580 21276 21279
subst 20575 21166 20934 21262 21280
subst 20575 20934 20583 21165 21281
subst 20575 20583 20555 20933 21282
subst 20567 20322 17 20573 21283
subst 20560 20562 395 20563 21284
mp 20556 20557 21285
intro 21286
mp 20553 2738 21287
intro 21288
gen 21289
mp 20547 2738 21290
intro 21291
dne 21292
mp 20544 2738 21293
intro 21294
gen 21295
mp 667 20539 21296
intro 21297
dne 21298
mp 1041 20533 21299
intro 21300
intro 21301
intro 21302
gen 21303
gen 21304
gen 21305
gen 21306
gen 21307
mp 1051 20526 21308
intro 21309
* 422 1430
+ 112 21311
= 21312 1
* 1 355
* 1 9126
* 112 112
* 17 21316
* 1 21317
+ 17 9126
+ 5 21319
+ 21318 21320
+ 21315 21321
+ 21314 21322
+ 64 21323
* 5 1430
+ 21325 112
* 21326 420
+ 21327 17
= 1 21328
= 21328 1
+ 21318 21319
+ 21315 21331
+ 21314 21332
+ 64 21333
+ 21334 5
* 5 10391
* 5 6644
* 127 127
* 112 21338
* 5 21339
+ 112 6644
+ 21340 21341
+ 21337 21342
+ 21336 21343
+ 1307 21344
+ 21345 17
= 21346 1
+ 21333 5
+ 64 21348
+ 21344 17
+ 1307 21350
= 21351 13458
= 21350 1
+ 21332 5
+ 21314 21354
+ 21343 17
+ 21336 21356
+ 21336 1
= 21357 21358
= 21356 1
+ 21331 5
+ 21315 21361
+ 21342 17
+ 21337 21363
+ 21337 1
= 21364 21365
= 21363 1
+ 21319 5
+ 21318 21368
+ 21341 17
+ 21340 21370
+ 21340 1
= 21371 21372
= 21370 1
+ 5 9126
+ 17 21375
+ 112 25
+ 17 113
= 21377 21378
spec 15479 5 15480
spec 21379 9126 21380
+ 9126 5
+ 17 21382
+ 6644 17
+ 112 21384
= 21385 113
+ 1 6644
= 9140 21387
spec 15 9126 2738
spec 21388 5 21389
refl 21383
law 21391
subst 21386 21382 21375 21390 21392
+ 21341 1
+ 112 9140
= 21394 21395
spec 15496 9126 15497
spec 21396 5 21397
subst 21374 21383 21376 21393 21398
subst 21374 21376 21320 21381 21399
refl 21369
law 21401
subst 21373 21368 21320 21400 21402
+ 21342 1
+ 21340 21394
= 21404 21405
* 252 252
* 127 21407
* 17 21408
+ 21409 5
+ 21410 1
+ 21409 8
= 21411 21412
all 21413
spec 23 21318 2738
spec 21414 21319 21415
spec 21406 5 21416
subst 21367 21369 21321 21403 21417
refl 21362
law 21419
subst 21366 21361 21321 21418 21420
+ 21343 1
+ 21337 21404
= 21422 21423
+ 10370 1
+ 10359 8
= 21425 21426
all 21427
spec 23 21315 2738
spec 21428 21331 21429
spec 21424 5 21430
subst 21360 21362 21322 21421 21431
refl 21355
law 21433
subst 21359 21354 21322 21432 21434
+ 21344 1
+ 21336 21422
= 21436 21437
* 17 1219
+ 21439 5
+ 21440 1
+ 21439 8
= 21441 21442
all 21443
spec 23 21314 2738
spec 21444 21332 21445
spec 21438 5 21446
subst 21353 21355 21323 21435 21447
refl 21349
law 21449
subst 21352 21348 21323 21448 21450
+ 21345 1
+ 1307 21436
= 21452 21453
+ 21382 1
+ 9126 8
= 21455 21456
all 21457
spec 23 64 2738
spec 21458 21333 21459
spec 21454 5 21460
subst 21347 21349 21324 21451 21461
= 21328 42
= 21327 1
+ 21315 17
+ 64 21465
* 21466 4965
+ 21337 112
+ 1307 21468
* 21469 15471
= 21470 1
+ 64 21314
+ 21472 21332
+ 1307 21336
+ 21474 1
+ 1307 21358
= 21475 21476
spec 21458 21314 21459
spec 21477 21332 21478
* 64 4965
* 21465 4965
+ 21480 21481
* 1307 15471
* 21468 15471
+ 21483 21484
= 21485 1
+ 21472 21481
+ 21474 21484
= 21488 21475
= 21484 1
+ 21315 21318
+ 21491 21319
+ 21337 21340
+ 21493 1
+ 21337 21372
= 21494 21495
spec 21428 21318 21429
spec 21496 21319 21497
* 21315 4965
* 17 4965
+ 21499 21500
* 21337 15471
* 112 15471
+ 21502 21503
= 21504 1
+ 21491 21500
+ 21493 21503
= 21507 21494
= 21503 1
+ 11829 9126
+ 11831 6644
= 21511 21387
refl 21510
law 21513
subst 21512 11829 17 11837 21514
spec 11849 112 11855
subst 21509 21510 21319 21515 21516
refl 21506
law 21518
subst 21508 21500 21319 21517 21519
+ 1 21503
= 21504 21521
= 21502 1
* 21315 51
* 21315 112
+ 21524 21525
* 21337 51
* 21337 127
+ 21527 21528
= 21529 1
+ 21315 21525
+ 21337 21528
= 21532 21365
= 21528 1
* 9126 112
* 1 21535
* 6644 127
* 5 21537
= 21538 59
* 6644 1
* 112 6561
= 21540 21541
spec 10422 112 10423
spec 21542 112 21543
refl 21536
law 21545
subst 21539 21535 21317 21544 21546
* 21337 1
* 5 21540
= 21548 21549
spec 85 9126 15359
spec 21550 112 21551
subst 21534 21536 21318 21547 21552
refl 21531
law 21554
subst 21533 21525 21318 21553 21555
+ 1 21528
= 21529 21557
spec 53 21315 2738
refl 21526
law 21560
subst 21558 21524 21315 21559 21561
subst 21530 21531 21491 21556 21562
* 21337 304
+ 21527 21548
= 21564 21565
* 10359 8
* 10359 5
* 10359 1
+ 21568 21569
= 21567 21570
all 21571
spec 74 21315 2738
spec 21572 51 21573
spec 21566 112 21574
subst 21523 21526 21491 21563 21575
refl 21501
law 21577
subst 21522 21499 21491 21576 21578
subst 21505 21506 21492 21520 21579
* 21468 1
+ 21548 882
= 21581 21582
* 10370 1
+ 21569 59
= 21584 21585
all 21586
spec 80 21315 2738
spec 21587 17 21588
spec 21583 4965 21589
subst 21490 21501 21492 21580 21590
subst 21490 21492 21332 21498 21591
refl 21487
law 21593
subst 21489 21481 21332 21592 21594
+ 1 21484
= 21485 21596
= 21483 1
* 64 51
* 64 112
+ 21599 21600
* 1307 51
* 1307 127
+ 21602 21603
= 21604 1
+ 64 21600
+ 1307 21603
= 21607 13458
* 1307 1
* 5 70
= 21609 21610
spec 85 5 15359
spec 21611 112 21612
refl 21606
law 21614
subst 21608 21600 21314 21613 21615
+ 1 21603
= 21604 21617
spec 53 64 2738
refl 21601
law 21620
subst 21618 21599 64 21619 21621
subst 21605 21606 21472 21616 21622
* 1307 304
+ 21602 21609
= 21624 21625
* 9126 8
* 9126 5
* 9126 1
+ 21628 21629
= 21627 21630
all 21631
spec 74 64 2738
spec 21632 51 21633
spec 21626 112 21634
subst 21598 21601 21472 21623 21635
refl 21482
law 21637
subst 21597 21480 21472 21636 21638
subst 21486 21487 21473 21595 21639
* 21469 1
+ 21609 21581
= 21641 21642
* 21382 1
+ 21629 59
= 21644 21645
all 21646
spec 80 64 2738
spec 21647 21465 21648
spec 21643 4965 21649
subst 21471 21482 21473 21640 21650
subst 21471 21473 21334 21479 21651
* 21466 329
* 21469 420
= 21654 21641
refl 21653
law 21656
subst 21655 329 4965 5000 21657
* 1 420
= 21327 21659
= 21326 1
+ 64 21315
+ 21662 17
+ 1307 21337
+ 21664 1
+ 1307 21365
= 21665 21666
spec 21458 21315 21459
spec 21667 17 21668
= 21326 13559
= 21325 1
* 1 21375
* 5 25
+ 1307 59
= 21673 21674
spec 73 5 20785
spec 21675 9126 21676
= 21325 59
= 1430 1
= 1430 42
spec 15364 17 15365
refl 1020
law 21682
subst 21680 934 9126 21681 21683
subst 21679 21382 21375 21390 21684
refl 1023
law 21686
subst 21678 1020 21375 21685 21687
subst 21671 21672 21662 21677 21688
refl 1024
law 21690
subst 21670 1023 21662 21689 21691
subst 21661 21663 21466 21669 21692
refl 1025
law 21694
subst 21660 1024 21466 21693 21695
subst 21464 21653 21467 21658 21696
subst 21464 21467 21334 21652 21697
refl 1026
law 21699
subst 21463 1025 21334 21698 21700
subst 21330 21335 21324 21462 21701
subst 21329 1026 21324 21702 21700
+ 21318 21375
+ 21315 21704
+ 21314 21705
+ 64 21706
+ 17 21707
+ 17 6644
+ 21340 21709
+ 21337 21710
+ 21336 21711
+ 1307 21712
+ 112 21713
= 21714 1
+ 17 21706
+ 64 21716
+ 112 21712
+ 1307 21718
= 21719 13458
= 21718 1
+ 17 21705
+ 21314 21722
+ 112 21711
+ 21336 21724
= 21725 21358
= 21724 1
+ 17 21704
+ 21315 21728
+ 112 21710
+ 21337 21730
= 21731 21365
= 21730 1
+ 21318 21376
+ 112 21709
+ 21340 21735
= 21736 21372
refl 21734
law 21738
subst 21737 21376 21320 21381 21739
+ 112 21372
+ 21340 113
= 21741 21742
spec 15479 21318 15480
spec 21743 21375 21744
subst 21733 21734 21321 21740 21745
refl 21729
law 21747
subst 21732 21728 21321 21746 21748
+ 112 21365
+ 21337 113
= 21750 21751
spec 15479 21315 15480
spec 21752 21704 21753
subst 21727 21729 21322 21749 21754
refl 21723
law 21756
subst 21726 21722 21322 21755 21757
+ 112 21358
+ 21336 113
= 21759 21760
spec 15479 21314 15480
spec 21761 21705 21762
subst 21721 21723 21323 21758 21763
refl 21717
law 21765
subst 21720 21716 21323 21764 21766
+ 112 13458
+ 1307 113
= 21768 21769
spec 15479 64 15480
spec 21770 21706 21771
subst 21715 21717 21324 21767 21772
= 21312 113
= 21311 1
+ 1 798
+ 51 21776
* 21777 21375
+ 5 452
+ 51 21779
* 21780 21709
= 21781 1
+ 21314 21491
+ 64 21783
+ 21375 21784
+ 21336 21493
+ 1307 21786
+ 21709 21787
= 21788 1
+ 21318 9126
+ 21315 21790
+ 21314 21791
+ 64 21792
+ 5 21793
+ 21340 6644
+ 21337 21795
+ 21336 21796
+ 1307 21797
+ 17 21798
= 21799 1
+ 5 21792
+ 64 21801
+ 17 21797
+ 1307 21803
= 21804 13458
= 21803 1
+ 5 21791
+ 21314 21807
+ 17 21796
+ 21336 21809
= 21810 21358
= 21809 1
+ 5 21790
+ 21315 21813
+ 17 21795
+ 21337 21815
= 21816 21365
+ 17 21372
+ 21340 25
= 21818 21819
spec 20964 21318 20965
spec 21820 9126 21821
refl 21814
law 21823
subst 21817 21813 21704 21822 21824
+ 17 21365
+ 21337 25
= 21826 21827
spec 20964 21315 20965
spec 21828 21790 21829
subst 21812 21814 21705 21825 21830
refl 21808
law 21832
subst 21811 21807 21705 21831 21833
+ 17 21358
+ 21336 25
= 21835 21836
spec 20964 21314 20965
spec 21837 21791 21838
subst 21806 21808 21706 21834 21839
refl 21802
law 21841
subst 21805 21801 21706 21840 21842
+ 17 13458
+ 1307 25
= 21844 21845
spec 20964 64 20965
spec 21846 21792 21847
subst 21800 21802 21707 21843 21848
+ 9126 21784
+ 5 21850
+ 6644 21787
+ 17 21852
= 21853 25
= 21852 1
+ 9126 21783
+ 64 21856
+ 6644 21786
+ 1307 21858
= 21859 13458
= 21858 1
+ 9126 21491
+ 21314 21862
+ 6644 21493
+ 21336 21864
= 21865 21358
= 21864 1
+ 9126 21318
+ 21315 21868
+ 6644 21340
+ 21337 21870
= 21871 21365
spec 21388 21318 21389
refl 21869
law 21874
subst 21872 21868 21790 21873 21875
+ 6644 21365
+ 21337 9140
= 21877 21878
+ 10358 8
+ 10358 1
+ 5 21881
= 21880 21882
all 21883
spec 34 9126 2738
spec 21884 21315 21885
spec 21879 21318 21886
subst 21867 21869 21791 21876 21887
refl 21863
law 21889
subst 21866 21862 21791 21888 21890
+ 6644 21358
+ 21336 9140
= 21892 21893
spec 21884 21314 21885
spec 21894 21491 21895
subst 21861 21863 21792 21891 21896
refl 21857
law 21898
subst 21860 21856 21792 21897 21899
+ 6644 13458
+ 1307 9140
= 21901 21902
spec 21884 64 21885
spec 21903 21783 21904
subst 21855 21857 21793 21900 21905
refl 21851
law 21907
subst 21854 21850 21793 21906 21908
+ 21709 1
+ 17 9140
= 21910 21911
spec 20646 9126 20647
spec 21912 21784 21913
subst 21789 21851 21794 21909 21914
subst 21789 21794 21707 21849 21915
* 51 21375
* 21776 21375
+ 21917 21918
* 51 21709
* 21779 21709
+ 21920 21921
= 21922 1
+ 21375 21918
+ 21709 21921
= 21925 21910
= 21921 1
+ 21314 21318
+ 21662 21928
+ 21336 21340
+ 21664 21930
= 21931 1
+ 21315 21928
+ 64 21933
+ 21337 21930
+ 1307 21935
= 21936 13458
+ 21337 21358
+ 21336 21365
= 21938 21939
+ 10359 1
+ 5 21941
= 21426 21942
all 21943
spec 34 21315 2738
spec 21944 21314 21945
spec 21940 21318 21946
refl 21934
law 21948
subst 21937 21933 21783 21947 21949
spec 21667 21928 21668
subst 21932 21934 21784 21950 21951
* 798 21375
+ 21672 21953
* 5 21709
* 452 21709
+ 21955 21956
= 21957 1
+ 21662 21953
+ 21664 21956
= 21960 21665
= 21956 1
* 798 5
* 798 9126
+ 21963 21964
* 452 17
* 452 6644
+ 21966 21967
= 21968 1
+ 21314 21964
+ 21336 21967
= 21971 21358
= 21967 1
* 112 9126
* 1 21974
* 127 6644
* 5 21976
= 21977 59
= 21976 1
* 934 112
* 1429 127
= 21981 15363
refl 21980
law 21983
subst 21982 934 9126 21681 21984
= 1 21981
* 1429 1
* 127 882
= 21987 21988
spec 15374 17 15375
spec 21989 112 21990
subst 21986 21980 21974 21991 21984
subst 21979 21980 21535 21985 21992
subst 21979 21535 21317 21544 21993
refl 21975
law 21995
subst 21978 21974 21317 21994 21996
spec 15358 9126 15360
subst 21973 21975 21318 21997 21998
refl 21970
law 22000
subst 21972 21964 21318 21999 22001
+ 1 21967
= 21968 22003
= 21966 1
* 1 148
* 5 146
= 22007 59
spec 15364 5 15365
refl 22006
law 22010
subst 22008 148 355 22009 22011
spec 15358 5 15360
subst 22005 22006 21314 22012 22013
refl 21965
law 22015
subst 22004 21963 21314 22014 22016
subst 21969 21970 21928 22002 22017
* 452 25
+ 21966 15356
= 22019 22020
* 10413 8
* 10413 5
* 10413 1
+ 22023 22024
= 22022 22025
all 22026
spec 74 798 2738
spec 22027 5 22028
spec 22021 9126 22029
subst 21962 21965 21928 22018 22030
refl 21959
law 22032
subst 21961 21953 21928 22031 22033
+ 1 21956
= 21957 22035
refl 21954
law 22037
subst 22036 21672 21662 21677 22038
subst 21958 21959 21929 22034 22039
* 21779 1
+ 59 15356
= 22041 22042
spec 79 798 20811
spec 22043 21375 22044
subst 21927 21954 21929 22040 22045
subst 21927 21929 21784 21952 22046
refl 21924
law 22048
subst 21926 21918 21784 22047 22049
+ 1 21921
= 21922 22051
= 21920 1
* 51 9126
+ 218 22054
* 51 6644
+ 5046 22056
= 22057 1
+ 5 22054
+ 17 22056
= 22060 25
spec 56 9126 2738
refl 22059
law 22063
subst 22061 22054 9126 22062 22064
+ 1 22056
= 22057 22066
spec 56 5 2738
refl 22055
law 22069
subst 22067 218 5 22068 22070
subst 22058 22059 21375 22065 22071
* 51 25
+ 5046 55
= 22073 22074
* 51 8
+ 218 55
= 22076 22077
all 22078
spec 74 51 2738
spec 22079 5 22080
spec 22075 9126 22081
subst 22053 22055 21375 22072 22082
refl 21919
law 22084
subst 22052 21917 21375 22083 22085
subst 21923 21924 21785 22050 22086
* 21780 1
+ 55 22041
= 22088 22089
spec 11904 21776 11905
spec 22090 21375 22091
subst 21782 21919 21785 22087 22092
subst 21782 21785 21707 21916 22093
* 21777 1020
* 21780 1430
= 22096 22088
refl 22095
law 22098
subst 22097 1020 21375 21685 22099
* 1 1430
= 21311 22101
= 422 1
+ 21776 51
+ 21779 51
= 22105 1
+ 51 798
+ 1 22107
+ 5 304
+ 51 8
= 22109 22110
spec 34 1 2738
spec 33 51 22112
spec 22111 798 22113
+ 798 51
+ 1 22115
+ 452 51
+ 5 22117
= 22118 8
+ 1 452
= 9210 22120
spec 15 798 2738
spec 22121 51 22122
refl 22116
law 22124
subst 22119 22115 22107 22123 22125
+ 21779 1
+ 5 9210
= 22127 22128
spec 22 798 20682
spec 22129 51 22130
subst 22106 22116 22108 22126 22131
subst 22106 22108 21777 22114 22132
s 21776
= 1 22105
+ 21776 0
s 22136
+ 21779 0
s 22138
= 22139 193
add0 21776
law 22141
refl 22137
law 22143
subst 22140 22136 21776 22142 22144
addS 21776 0
law 22146
subst 22106 22137 22134 22145 22147
refl 22104
law 22149
subst 22135 22104 22134 22148 22150
= 422 193
= 421 1
* 4965 1
* 15471 5
= 22155 1
+ 55 882
+ 218 1439
= 22158 1
+ 1 882
+ 5 1439
= 22161 8
refl 22160
law 22163
subst 22162 882 798 15366 22164
+ 1 1439
= 22158 22166
refl 22157
law 22168
subst 22167 55 1 6643 22169
subst 22159 22160 21776 22165 22170
* 15471 1
+ 55 6561
= 22172 22173
spec 11904 112 11905
spec 22174 1 22175
subst 22156 22157 21776 22171 22176
= 421 64
refl 616
law 22179
subst 22178 329 4965 5000 22180
subst 22153 22154 21776 22177 22181
refl 1019
law 22183
subst 22152 616 21776 22182 22184
subst 22103 22134 22104 22151 22185
subst 22103 22104 21777 22133 22186
refl 1021
law 22188
subst 22102 1019 21777 22187 22189
subst 21775 22095 21778 22100 22190
subst 21775 21778 21707 22094 22191
refl 1022
law 22193
subst 21774 1021 21707 22192 22194
subst 21313 21708 21324 21773 22195
subst 21313 21324 1026 21703 22196
gen 22197
gen 22198
gen 22199
gen 22200
mp 1031 21310 22201
intro 22202
imp 1000 20124
all 22204
imp 22205 89
all 22206
imp 22207 89
imp 204 22208
all 22209
spec 22209 1 2738
spec 92 1 2738
mp 92 22211 22212
intro 22213
imp 628 20124
all 22215
imp 22216 89
all 22217
imp 22218 89
imp 292 22219
imp 22209 22220
all 22221
imp 4641 1009
all 22223
imp 22224 89
all 22225
imp 22226 89
imp 97 22227
ind 22209
s 16445
* 22230 1
* 238 0
s 22232
= 22231 22233
imp 22234 89
all 22235
imp 22236 89
imp 4641 22237
all 22238
spec 22225 0 2738
mp 22239 22240 4665
intro 22241
intro 22242
mp 22228 22229 22243
spec 20066 5 20067
mp 102 22245 20069
mp 292 22246 2738
mp 204 2738 22247
* 19574 17
s 22249
= 20134 22250
imp 22251 89
all 22252
imp 22253 89
imp 16841 22254
all 22255
imp 22256 89
all 22257
imp 22258 89
* 961 5
= 22260 20323
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
all 22265
* 1071 5
= 22267 20335
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
imp 1360 22274
imp 5034 22275
imp 19572 22276
imp 1647 22277
imp 11650 19618
imp 308 22279
all 22280
* 1148 5
s 20361
= 22282 22283
imp 22284 89
all 22285
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 292 22290
imp 12610 22291
imp 22281 22292
imp 2307 22293
all 22294
= 59 400
imp 22296 89
all 22297
imp 22298 89
imp 562 22299
imp 308 22300
all 22301
* 1180 5
* 18864 1
s 22304
= 22303 22305
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
all 22310
imp 22311 89
imp 292 22312
imp 956 22313
imp 22302 22314
imp 2056 22315
all 22316
all 22317
spec 977 112 2738
spec 22318 17 22319
spec 22295 17 22320
spec 22278 5 22321
mp 945 22322 2738
mp 952 22323 2738
mp 13253 22324 13281
mp 1201 22325 2738
* 20466 17
s 22327
= 20494 22328
imp 22329 89
all 22330
imp 22331 89
imp 16856 22332
all 22333
imp 22334 89
all 22335
imp 22336 89
= 7 748
imp 22338 89
all 22339
imp 22340 89
* 19817 1
* 19848 17
s 22343
= 22342 22344
imp 22345 89
all 22346
imp 22347 89
imp 22341 22348
all 22349
imp 22350 89
all 22351
imp 22352 89
* 127 22328
+ 22354 17
* 20466 22355
s 22356
= 20494 22357
imp 22358 89
all 22359
imp 22360 89
imp 16856 22361
all 22362
* 17 20323
+ 22364 1
spec 22351 22365 2738
* 1180 1
= 22367 5
imp 22368 89
all 22369
imp 22370 89
s 20568
* 20188 22372
* 112 22372
+ 22374 5
* 19574 22375
s 22376
= 1 22357
* 20466 1
s 22379
* 127 22380
+ 22381 1
* 20466 22382
s 22383
* 20468 22380
= 22384 22385
* 19848 1
s 22387
* 5 22388
+ 22389 1
* 19848 22390
s 22391
* 19848 5
s 22393
* 22394 22388
= 22392 22395
all 22396
spec 988 19574 2738
spec 22397 112 22398
spec 22386 5 22399
refl 22377
law 22401
subst 22378 22377 22373 22400 22402
imp 4699 89
* 20468 22328
= 20494 22405
imp 22406 89
all 22407
imp 22408 89
* 19848 252
s 22410
= 22367 22411
imp 22412 89
all 22413
imp 22414 89
* 22411 5
= 22367 22416
imp 22417 89
all 22418
imp 22419 89
imp 22415 22420
= 20418 17
imp 22422 89
all 22423
imp 22424 89
= 20418 69
imp 22426 89
all 22427
imp 22428 89
imp 22425 22429
all 22430
* 193 395
s 22432
spec 893 22433 2738
spec 22431 20188 22434
spec 22421 22372 22435
= 22342 22411
imp 22437 89
all 22438
imp 22439 89
imp 6195 22440
spec 22441 1 2738
spec 210 1 2738
spec 209 127 22443
spec 896 1 2738
spec 895 127 22445
mp 16856 22446 2738
mp 1716 22444 22447
mp 22404 22448 2738
mp 1438 22442 22449
mp 20498 22436 22450
mp 22409 2738 22451
intro 22452
* 19848 112
s 22454
* 22411 22455
= 22342 22456
imp 22457 89
all 22458
imp 22459 89
subst 1950 1 127 2738 6486
* 748 400
s 22462
* 22463 1
= 22464 5
imp 22465 89
all 22466
imp 22467 89
* 22372 20188
= 1 22405
* 20468 1
* 1 20468
= 22471 22472
spec 66 20188 2738
spec 22473 22372 22474
refl 22373
law 22476
subst 22470 22373 22469 22475 22477
* 18834 1
= 22479 22328
imp 22480 89
all 22481
imp 22482 89
= 22464 22455
imp 22484 89
all 22485
imp 22486 89
* 22455 5
= 22464 22488
imp 22489 89
all 22490
imp 22491 89
imp 22487 22492
* 4379 511
s 22494
* 22495 1
= 22496 17
imp 22497 89
all 22498
imp 22499 89
= 22496 69
imp 22501 89
all 22502
imp 22503 89
imp 22500 22504
all 22505
spec 893 18805 2738
spec 22506 22372 22507
spec 22493 20188 22508
* 18805 17
= 22510 22372
spec 22481 17 2738
mp 22511 22512 2738
intro 22513
mp 22483 22509 22514
subst 22468 22469 22373 22478 22515
subst 22460 127 1 22461 22516
mp 22409 2738 22517
intro 22518
mp 22404 22453 22519
intro 22520
dne 22521
subst 22371 22373 22377 22403 22522
intro 22523
gen 22524
mp 22363 22366 22525
intro 22526
mp 22353 2738 22527
intro 22528
gen 22529
mp 22263 2738 22530
intro 22531
dne 22532
mp 22337 2738 22533
intro 22534
gen 22535
mp 22266 22326 22536
intro 22537
dne 22538
mp 22259 2738 22539
intro 22540
gen 22541
mp 22207 22248 22542
intro 22543
dne 22544
intro 22545
intro 22546
gen 22547
mp 22222 22244 22548
mp 22210 22214 22549
intro 22550
intro 22551
gen 22552
gen 22553
mp 1018 22203 22554
intro 22555
s 148
* 17 22557
+ 22558 5
* 112 22559
s 22560
= 22561 1
* 17 17
* 5 22563
* 1 22564
+ 10680 1307
+ 22565 22566
+ 51 22567
s 934
* 22569 22557
= 1 22570
= 22570 1
+ 51 1307
+ 51 10680
* 22573 22574
+ 51 9126
+ 51 355
* 22576 22577
= 22578 1
+ 22565 1307
+ 22574 22580
* 5 21317
+ 22582 9126
+ 22577 22583
= 22584 1
+ 10680 22580
+ 51 22586
+ 355 22583
+ 51 22588
= 22589 304
+ 22582 1
+ 355 22591
+ 355 1
+ 22582 22593
= 22592 22594
+ 10391 8
+ 5 10466
= 22596 22597
all 22598
spec 34 10680 2738
spec 22599 22565 22600
spec 22595 1307 22601
refl 22587
law 22603
subst 22590 22586 22567 22602 22604
+ 22577 1
+ 51 22593
= 22606 22607
+ 10005 1
= 22609 22110
all 22610
spec 23 51 2738
spec 22611 10680 22612
spec 22608 22580 22613
subst 22585 22587 22568 22605 22614
* 51 22574
* 1307 22574
+ 22616 22617
* 51 22577
* 9126 22577
+ 22619 22620
= 22621 1
+ 22574 22617
+ 22577 22620
= 22624 22606
= 22620 1
+ 1307 22565
spec 13460 22565 13461
* 1307 10680
+ 21602 22629
* 9126 51
* 9126 355
+ 22631 22632
= 22633 1
+ 1307 22629
+ 9126 22632
= 22636 9127
= 22632 1
* 1 22563
* 5 22639
* 5 21316
* 17 22641
= 22642 1
* 64 22563
spec 21611 22563 21612
* 59 22563
* 69 21316
* 1 21316
= 22647 22648
= 70 10680
spec 66 5 2738
spec 22650 1 22651
refl 22646
law 22653
subst 22649 59 64 22652 22654
= 1 22647
* 148 1
* 112 59
= 22657 22658
all 22659
spec 86 5 2738
spec 22660 1 22661
spec 84 22563 22662
subst 22656 22646 22640 22663 22654
subst 22643 22646 22644 22655 22664
subst 22643 22644 22565 22645 22665
* 17 10680
* 5 22667
* 112 355
* 17 22669
= 22670 70
= 22669 1
* 10680 17
* 355 1
* 5 882
= 22674 22675
spec 85 17 15359
spec 22676 17 22677
* 70 17
* 148 112
= 22680 798
spec 13451 1 13452
refl 22679
law 22683
subst 22681 70 10680 22682 22684
= 1 22680
spec 10422 1 10423
spec 22659 17 22687
subst 22686 22679 22667 22688 22684
subst 22672 22679 22673 22685 22689
subst 22672 22673 22639 22678 22690
refl 22668
law 22692
subst 22671 22667 22639 22691 22693
* 17 882
= 21629 22695
spec 22660 17 22661
spec 22696 10680 22697
subst 22638 22668 22640 22694 22698
subst 22638 22640 22565 22666 22699
refl 22635
law 22701
subst 22637 22629 22565 22700 22702
+ 1 22632
= 22633 22704
spec 53 1307 2738
refl 22630
law 22707
subst 22705 21602 1307 22706 22708
subst 22634 22635 22627 22703 22709
* 9126 304
+ 22631 21629
= 22711 22712
* 6644 8
* 6644 5
+ 22715 21540
= 22714 22716
all 22717
spec 74 1307 2738
spec 22718 51 22719
spec 22713 10680 22720
subst 22626 22630 22627 22710 22721
subst 22626 22627 22580 22628 22722
refl 22623
law 22724
subst 22625 22617 22580 22723 22725
+ 1 22620
= 22621 22727
= 22619 1
* 51 51
* 51 10680
+ 22730 22731
* 51 355
+ 22730 22733
= 22734 1
+ 51 22731
+ 51 22733
= 22737 304
spec 56 10680 2738
refl 22736
law 22740
subst 22738 22731 10680 22739 22741
+ 1 22733
= 22734 22743
spec 56 51 2738
refl 22732
law 22746
subst 22744 22730 51 22745 22747
subst 22735 22736 22574 22742 22748
* 51 304
+ 22730 55
= 22750 22751
spec 22079 51 22080
spec 22752 10680 22753
subst 22729 22732 22574 22749 22754
refl 22618
law 22756
subst 22728 22616 22574 22755 22757
subst 22622 22623 22581 22726 22758
* 22576 1
+ 55 21629
= 22760 22761
spec 11904 1307 11905
spec 22762 22574 22763
subst 22579 22618 22581 22759 22764
subst 22579 22581 22568 22615 22765
* 22573 979
* 22576 22557
= 22768 22760
= 22557 1
+ 10680 51
+ 1 355
= 22593 22772
spec 15 10680 2738
spec 22773 51 22774
s 10680
+ 355 51
= 1 22777
= 22777 1
+ 10680 0
s 22780
+ 355 0
s 22782
= 22783 193
add0 10680
law 22785
refl 22781
law 22787
subst 22784 22780 10680 22786 22788
addS 10680 0
law 22790
subst 22779 22781 22776 22789 22791
refl 22771
law 22793
subst 22778 22771 22776 22792 22794
= 22557 193
refl 979
law 22797
subst 22796 70 10680 22682 22798
subst 22770 22776 22771 22795 22799
subst 22770 22771 22574 22775 22800
refl 22767
law 22802
subst 22769 979 22574 22801 22803
* 1 22557
= 22570 22805
= 22569 1
+ 1307 51
spec 13460 51 13461
s 1307
+ 9126 51
= 1 22811
= 22811 1
+ 1307 0
s 22814
+ 9126 0
s 22816
= 22817 193
add0 1307
law 22819
refl 22815
law 22821
subst 22818 22814 1307 22820 22822
addS 1307 0
law 22824
subst 22813 22815 22810 22823 22825
refl 22808
law 22827
subst 22812 22808 22810 22826 22828
= 22569 193
refl 984
law 22831
subst 22830 69 1307 13453 22832
subst 22807 22810 22808 22829 22833
subst 22807 22808 22573 22809 22834
refl 985
law 22836
subst 22806 984 22573 22835 22837
subst 22572 22767 22575 22804 22838
subst 22572 22575 22568 22766 22839
subst 22571 985 22568 22840 22837
+ 22567 51
+ 355 9126
+ 22582 22843
+ 22844 51
= 22845 1
+ 51 22566
+ 22565 22847
+ 22582 304
+ 51 22591
= 22849 22850
* 17 21339
+ 22852 8
+ 22852 1
+ 5 22854
= 22853 22855
all 22856
spec 34 22565 2738
spec 22857 51 22858
spec 22851 22566 22859
+ 22566 51
+ 22565 22861
+ 22843 51
+ 22582 22863
= 22864 22591
= 22863 1
+ 10680 22573
+ 355 304
= 22868 22607
spec 22599 51 22600
spec 22869 1307 22870
+ 10680 22808
+ 355 22811
= 22873 22593
refl 22872
law 22875
subst 22874 22808 22573 22809 22876
+ 22843 1
+ 355 9127
= 22878 22879
+ 10391 5
+ 22881 1
= 22882 22596
all 22883
spec 23 10680 2738
spec 22884 1307 22885
spec 22880 51 22886
subst 22866 22872 22867 22877 22887
subst 22866 22867 22847 22871 22888
refl 22862
law 22890
subst 22865 22861 22847 22889 22891
+ 22844 1
+ 22582 22878
= 22893 22894
+ 22852 5
+ 22896 1
= 22897 22853
all 22898
spec 23 22565 2738
spec 22899 22566 22900
spec 22895 51 22901
subst 22846 22862 22848 22892 22902
subst 22846 22848 22568 22860 22903
s 22567
= 1 22845
+ 22567 0
s 22907
+ 22844 0
s 22909
= 22910 193
add0 22567
law 22912
refl 22908
law 22914
subst 22911 22907 22567 22913 22915
addS 22567 0
law 22917
subst 22846 22908 22905 22916 22918
refl 22842
law 22920
subst 22906 22842 22905 22919 22921
= 22561 193
= 22560 1
* 1 1307
+ 22925 5
+ 1 22926
* 17 22927
* 5 9126
+ 22929 17
+ 5 22930
* 112 22931
= 22932 1
* 17 22926
+ 70 22934
* 112 22930
+ 148 22936
= 22937 1
+ 10680 22934
+ 355 22936
= 22940 22593
= 22936 1
* 17 22925
+ 22943 69
* 112 22929
+ 22945 934
= 22946 1
+ 22565 69
+ 22582 934
= 22949 22591
refl 22948
law 22951
subst 22950 69 1307 13453 22952
= 22946 13570
= 22945 1
* 17 1307
* 1 22956
* 5 21974
= 22958 59
= 21974 1
* 1307 17
spec 22696 17 22697
* 69 17
= 21980 798
refl 22963
law 22965
subst 22964 69 1307 13453 22966
= 1 21980
* 934 1
* 112 70
= 22969 22970
spec 10422 5 10423
spec 22971 17 22972
subst 22968 22963 22956 22973 22966
subst 22960 22963 22961 22967 22974
subst 22960 22961 22564 22962 22975
refl 22957
law 22977
subst 22959 22956 22564 22976 22978
* 10680 1307
spec 22676 1307 22677
* 70 1307
* 148 9126
= 22983 21315
refl 22982
law 22985
subst 22984 70 10680 22682 22986
= 1 22983
spec 22659 1307 22687
subst 22988 22982 22943 22989 22986
subst 22955 22982 22980 22987 22990
subst 22955 22980 22957 22981 22991
subst 22955 22957 22565 22979 22992
refl 22944
law 22994
subst 22954 22943 22565 22993 22995
subst 22947 22948 22580 22953 22996
+ 22929 1
* 112 22998
+ 22945 882
= 22999 23000
spec 11853 22925 11854
spec 23001 5 23002
subst 22942 22944 22580 22997 23003
refl 22939
law 23005
subst 22941 22934 22580 23004 23006
+ 1 22936
= 22937 23008
refl 22935
law 23010
subst 23009 70 10680 22682 23011
subst 22938 22939 22586 23007 23012
spec 11853 1 11854
spec 20748 22926 23014
subst 22933 22935 22586 23013 23015
subst 22933 22586 22567 22602 23016
= 22560 882
= 22559 1
+ 22926 1
+ 22930 5
= 23021 1
+ 22925 13
+ 22929 8
+ 5 22998
= 23024 23025
* 17 6644
+ 23027 8
+ 23027 1
+ 5 23029
= 23028 23030
all 23031
spec 34 22925 2738
spec 23032 1 23033
spec 23026 5 23034
+ 22925 8
+ 22929 18
= 23037 22998
refl 23036
law 23039
subst 23038 8 13 20923 23040
+ 22930 1
+ 22929 25
= 23042 23043
+ 23027 5
+ 23045 1
= 23046 23028
all 23047
spec 23 22925 2738
spec 23048 5 23049
spec 23044 1 23050
subst 23022 23036 23023 23041 23051
subst 23022 23023 22927 23035 23052
= 22559 13
= 22558 1
* 5 22574
* 17 22577
= 23057 1
+ 5 22925
spec 10025 22925 10026
* 5 10680
+ 20733 23061
* 17 355
+ 11829 23063
= 23064 1
+ 5 23061
+ 17 23063
= 23067 25
= 23063 1
* 64 17
spec 21611 17 21612
* 59 17
* 69 112
= 23073 798
refl 23072
law 23075
subst 23074 59 64 22652 23076
= 1 23073
spec 84 17 22662
subst 23078 23072 23061 23079 23076
subst 23069 23072 23070 23077 23080
subst 23069 23070 22925 23071 23081
refl 23066
law 23083
subst 23068 23061 22925 23082 23084
+ 1 23063
= 23064 23086
refl 23062
law 23088
subst 23087 20733 5 15147 23089
subst 23065 23066 23059 23085 23090
spec 20764 10680 20765
subst 23058 23062 23059 23091 23092
subst 23058 23059 22926 23060 23093
= 22558 70
refl 980
law 23096
subst 23095 979 22574 22801 23097
subst 23055 23056 22926 23094 23098
refl 981
law 23100
subst 23054 980 22926 23099 23101
subst 23019 23020 22927 23053 23102
refl 982
law 23104
subst 23018 981 22927 23103 23105
subst 22924 22928 22567 23017 23106
refl 983
law 23108
subst 22923 982 22567 23107 23109
subst 22562 22905 22842 22922 23110
subst 22562 22842 22568 22904 23111
subst 22562 22568 985 22841 23112
gen 23113
gen 23114
gen 23115
mp 989 22556 23116
intro 23117
* 18165 5
* 18805 1
s 23120
= 23119 23121
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
= 58 252
imp 23129 89
all 23130
spec 19571 193 2738
spec 483 1 2738
mp 483 23132 23133
imp 1117 186
imp 6560 23135
spec 4654 17 4655
spec 23136 112 23137
+ 193 5
= 23139 17
spec 998 5 2738
+ 6 17
= 23142 1
+ 51 13
+ 168 5
= 1 23145
= 23145 1
+ 13555 5
= 23148 1
+ 51 18
= 23150 304
refl 22110
law 23152
subst 23151 8 13 20923 23153
+ 13555 1
+ 51 25
= 23155 23156
spec 22611 5 22612
spec 23157 1 23158
subst 23149 22110 23144 23154 23159
= 23145 13
refl 7
law 23162
subst 23161 6 10005 10047 23163
subst 23147 22609 23144 23160 23164
subst 23146 7 23144 23165 23163
+ 304 5
spec 22611 1 22612
spec 22610 5 23168
= 23142 42
refl 23139
law 23171
subst 23170 193 304 10279 23172
subst 23143 23167 23144 23169 23173
subst 23143 23144 7 23166 23174
subst 23143 7 17 2738 23175
mp 23140 23141 23176
intro 23177
mp 1000 23138 23178
mp 12527 23179 2738
mp 1360 23134 23180
* 19708 5
s 22479
= 23182 23183
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
* 18165 1
* 18164 18164
* 18164 23192
s 23193
= 23191 23194
imp 23195 89
all 23196
= 304 18164
imp 23198 89
all 23199
imp 23200 89
spec 932 957 2738
= 304 421
imp 23203 89
all 23204
imp 23205 89
imp 308 23206
imp 16396 23207
spec 816 168 2738
spec 23208 252 23209
mp 16392 23210 20301
mp 2307 23211 2738
mp 23201 23202 23212
* 531 400
s 23214
* 23215 5
s 22464
= 23216 23217
imp 23218 89
all 23219
imp 23220 89
imp 23221 89
all 23222
imp 23223 89
* 420 17
* 420 19707
* 23225 23226
+ 23227 5
* 19708 23228
= 23229 23183
imp 23230 89
all 23231
imp 23232 89
* 329 18164
* 12845 23234
+ 23235 1
spec 23222 23236 2738
* 18165 23236
* 18805 23235
s 23239
= 23238 23240
spec 23231 23235 2738
= 23229 1
* 18165 23235
+ 23244 23191
* 19708 23227
+ 23246 23182
= 23247 1
+ 23244 23194
* 19707 19707
* 19707 23250
s 23251
+ 23246 23252
= 23253 1
* 1070 23235
s 23255
+ 23244 23256
* 18718 23227
s 23258
+ 23246 23259
= 23260 1
+ 18165 1070
* 23262 23235
s 23263
+ 19708 18718
* 23265 23227
s 23266
* 1 23227
s 23268
= 23267 23269
= 1 18834
= 18834 1
+ 329 168
* 23273 395
s 23274
+ 420 329
* 23276 309
s 23277
= 23278 1
+ 18164 1070
s 23280
= 1 23265
+ 19708 1
+ 19707 1
s 23284
= 23283 23285
spec 11 18164 2738
spec 23286 1070 23287
refl 23262
law 23289
subst 23282 23262 23281 23288 23290
= 23278 193
* 23276 1
+ 600 616
= 23293 23294
+ 531 5
* 23296 1
* 531 1
+ 23298 59
= 23297 23299
all 23300
spec 80 329 2738
spec 23301 168 23302
spec 23295 395 23303
refl 23275
law 23305
subst 23292 23274 23280 23304 23306
subst 23279 23281 23262 23291 23307
s 15253
= 18834 23309
+ 329 17
s 23311
= 1 23276
addS 329 17
law 23314
refl 23273
law 23316
subst 23313 23273 23312 23315 23317
= 531 193
+ 420 112
= 1 23320
refl 23311
law 23322
subst 23321 23311 127 2738 23323
refl 420
law 23325
subst 23319 127 23311 23324 23326
subst 20896 23312 23273 23318 23327
refl 18805
law 23329
subst 23310 420 23273 23328 23330
subst 23272 23275 23262 23308 23331
subst 23271 18805 23262 23332 23330
refl 23264
law 23334
subst 23270 23262 18805 23333 23335
+ 23244 23255
s 23337
+ 23246 23258
s 23339
= 23340 193
= 1 23266
* 23265 1
* 19708 1
* 18718 1
+ 23344 23345
= 23343 23346
+ 23215 5
* 23348 1
* 23215 1
+ 23350 59
= 23349 23351
all 23352
spec 80 18165 2738
spec 23353 1070 23354
spec 23347 23235 23355
refl 23263
law 23357
subst 23342 23263 23337 23356 23358
refl 23338
law 23360
subst 23341 23337 23263 23359 23361
addS 23244 23255
law 23363
subst 23261 23338 23264 23362 23364
subst 23261 23264 23240 23336 23365
+ 23246 193
= 23253 23367
= 1 23258
= 23258 1
* 168 12845
* 395 23234
* 23371 23372
* 309 23226
* 1 23374
= 23375 23251
* 329 23225
= 1 23377
= 23377 1
* 329 16457
* 329 17
* 420 23381
= 23382 600
refl 23380
law 23384
subst 23383 16457 395 2738 23385
+ 22929 355
+ 1307 23387
+ 5 23388
= 1 23382
= 23382 1
+ 5 1307
* 4965 23392
* 15471 21319
= 23394 1
+ 23392 23387
+ 21319 1
+ 17 9127
= 23397 23398
spec 20646 1307 20647
spec 23399 23387 23400
* 51 23392
* 112 23392
+ 23402 23403
* 51 21319
* 127 21319
+ 23405 23406
= 23407 1
+ 23392 23403
+ 21319 23406
= 23410 23397
= 23406 1
+ 355 22929
= 10466 10392
spec 15 355 2738
spec 23414 22929 23415
* 112 1307
+ 148 23417
* 127 9126
+ 146 23419
= 23420 1
+ 355 23417
+ 10391 23419
= 23423 10466
= 23419 1
* 5 934
* 17 1429
= 23427 70
refl 23426
law 23429
subst 23428 934 9126 21681 23430
* 355 17
* 10391 1
* 17 6561
= 23433 23434
spec 22660 112 22661
spec 23435 17 23436
* 148 17
* 146 112
= 23439 798
refl 23438
law 23441
subst 23440 148 355 22009 23442
= 1 23439
* 146 1
* 127 70
= 23445 23446
spec 15374 5 15375
spec 23447 17 23448
subst 23444 23438 23417 23449 23442
subst 23425 23438 23432 23443 23450
subst 23425 23432 23426 23437 23451
subst 23425 23426 22929 23431 23452
refl 23422
law 23454
subst 23424 23417 22929 23453 23455
+ 1 23419
= 23420 23457
refl 23418
law 23459
subst 23458 148 355 22009 23460
subst 23421 23422 23413 23456 23461
* 127 25
+ 146 6561
= 23463 23464
* 252 8
+ 9566 9851
= 23466 23467
all 23468
spec 74 112 2738
spec 23469 5 23470
spec 23465 1307 23471
subst 23412 23418 23413 23462 23472
subst 23412 23413 23387 23416 23473
refl 23409
law 23475
subst 23411 23403 23387 23474 23476
+ 1 23406
= 23407 23478
= 23405 1
* 51 1307
+ 218 23481
+ 5046 22054
= 23483 1
+ 5 23481
+ 17 22054
= 23486 25
spec 56 1307 2738
refl 23485
law 23489
subst 23487 23481 1307 23488 23490
+ 1 22054
= 23483 23492
refl 23482
law 23494
subst 23493 218 5 22068 23495
subst 23484 23485 23392 23491 23496
spec 22075 1307 22081
subst 23480 23482 23392 23497 23498
refl 23404
law 23500
subst 23479 23402 23392 23499 23501
subst 23408 23409 23396 23477 23502
spec 22174 23392 22175
subst 23395 23404 23396 23503 23504
subst 23395 23396 23389 23401 23505
* 4965 16457
* 15471 23381
= 23508 22172
= 23381 1
* 13555 5
* 4965 17
= 23512 1
+ 218 69
+ 5046 934
= 23515 1
+ 5 69
+ 17 934
= 23518 25
refl 23517
law 23520
subst 23519 69 1307 13453 23521
= 23515 13570
refl 23514
law 23524
subst 23523 218 5 22068 23525
subst 23516 23517 23392 23522 23526
= 22154 22157
spec 11904 17 11905
spec 23528 5 23529
subst 23513 23514 23392 23527 23530
= 23381 10680
refl 16457
law 23533
subst 23532 168 13555 15461 23534
subst 23510 23511 23392 23531 23535
refl 23507
law 23537
subst 23509 16457 23392 23536 23538
* 1 23381
= 23382 23540
subst 23541 329 4965 5000 23385
subst 23391 23507 23393 23539 23542
subst 23391 23393 23389 23506 23543
subst 23390 23380 23389 23544 23385
+ 5 355
* 13555 23546
+ 17 10391
* 4965 23548
= 23549 1
+ 1307 22929
+ 23546 23551
+ 9126 23027
+ 23548 23553
= 23554 1
+ 355 23551
+ 5 23556
+ 10391 23553
+ 17 23558
= 23559 25
= 23558 1
+ 1307 23413
+ 10391 23027
+ 9126 23563
= 23564 9127
refl 23562
law 23566
subst 23565 23413 23387 23416 23567
+ 10391 9127
+ 9126 10466
= 23569 23570
+ 1219 8
+ 5 10467
= 23572 23573
all 23574
spec 34 355 2738
spec 23575 1307 23576
spec 23571 22929 23577
subst 23561 23562 23388 23568 23578
refl 23557
law 23580
subst 23560 23556 23388 23579 23581
+ 23548 1
+ 17 10466
= 23583 23584
spec 20646 355 20647
spec 23585 23551 23586
subst 23555 23557 23389 23582 23587
* 51 23546
* 17 23546
+ 23589 23590
* 51 23548
* 112 23548
+ 23592 23593
= 23594 1
+ 23546 23590
+ 23548 23593
= 23597 23583
= 23593 1
+ 69 23063
* 112 10391
+ 934 23601
= 23602 1
+ 1307 23063
+ 9126 23601
= 23605 9127
= 23601 1
* 1307 112
spec 22696 112 22697
* 934 127
= 23610 15363
refl 23073
law 23612
subst 23611 69 1307 13453 23613
= 1 23610
spec 22971 112 22972
subst 23615 23073 23063 23616 23613
subst 23607 23073 23608 23614 23617
subst 23607 23608 22929 23609 23618
refl 23604
law 23620
subst 23606 23063 22929 23619 23621
+ 1 23601
= 23602 23623
refl 23600
law 23625
subst 23624 69 1307 13453 23626
subst 23603 23604 23551 23622 23627
* 112 25
+ 934 882
= 23629 23630
spec 11853 5 11854
spec 23631 355 23632
subst 23599 23600 23551 23628 23633
refl 23596
law 23635
subst 23598 23590 23551 23634 23636
+ 1 23593
= 23594 23638
= 23592 1
+ 218 22733
* 51 10391
+ 5046 23642
= 23643 1
+ 5 22733
+ 17 23642
= 23646 25
spec 56 355 2738
refl 23645
law 23649
subst 23647 22733 355 23648 23650
+ 1 23642
= 23643 23652
refl 23641
law 23654
subst 23653 218 5 22068 23655
subst 23644 23645 23546 23651 23656
spec 22075 355 22081
subst 23640 23641 23546 23657 23658
refl 23591
law 23660
subst 23639 23589 23546 23659 23661
subst 23595 23596 23552 23637 23662
spec 23528 23546 23529
subst 23550 23591 23552 23663 23664
subst 23550 23552 23389 23588 23665
* 13555 12845
* 4965 23225
= 23668 22154
= 23225 1
* 4965 5
* 15471 17
= 23672 1
+ 218 148
+ 5046 146
= 23675 1
+ 5 148
+ 17 146
= 23678 25
refl 23677
law 23680
subst 23679 148 355 22009 23681
+ 1 146
= 23675 23683
refl 23674
law 23685
subst 23684 218 5 22068 23686
subst 23676 23677 23546 23682 23687
spec 22174 5 22175
subst 23673 23674 23546 23688 23689
= 23225 10680
refl 12845
law 23692
subst 23691 329 4965 5000 23693
subst 23670 23671 23546 23690 23694
refl 23667
law 23696
subst 23669 12845 23546 23695 23697
* 1 23225
= 23377 23699
refl 23371
law 23701
subst 23700 168 13555 15461 23702
subst 23379 23667 23547 23698 23703
subst 23379 23547 23389 23666 23704
subst 23379 23389 23380 23545 23705
subst 23379 23380 18164 23386 23706
subst 23378 23371 18164 23707 23702
* 19707 1
= 23709 23251
= 1 23374
= 23374 1
* 395 329
* 23713 18164
* 309 420
* 23715 19707
* 1 19707
= 23716 23717
= 10250 15253
spec 66 395 2738
spec 23719 329 23720
refl 23714
law 23722
subst 23718 23713 18164 23721 23723
= 1 23716
* 23715 1
* 309 600
= 23726 23727
* 10314 1
* 400 59
= 23729 23730
all 23731
spec 86 395 2738
spec 23732 329 23733
spec 23728 18164 23734
subst 23725 23714 23372 23735 23723
subst 23712 23714 23192 23724 23736
refl 23372
law 23738
subst 23711 23372 23192 23737 23739
refl 23193
law 23741
subst 23710 23192 23372 23740 23742
subst 23376 18164 23371 23708 23743
* 23225 1
* 18718 23745
* 23377 10250
= 23746 23747
* 18764 59
* 400 1
* 421 23750
= 23749 23751
all 23752
* 531 17
* 23754 59
* 532 70
= 23755 23756
all 23757
all 23758
spec 940 168 2738
spec 23759 395 23760
spec 23753 12845 23761
spec 23748 23234 23762
subst 23370 23373 23193 23744 23763
refl 23255
law 23765
subst 23369 23255 23193 23764 23766
refl 23249
law 23768
subst 23368 23193 23255 23767 23769
subst 23254 23257 23240 23366 23770
+ 23246 1
= 23247 23772
refl 23245
law 23774
subst 23773 23191 23194 2738 23775
subst 23248 23249 23240 23771 23776
+ 23227 1
* 19708 23778
+ 23246 23344
= 23779 23780
* 23215 8
+ 23216 23350
= 23782 23783
all 23784
spec 74 18165 2738
spec 23785 23235 23786
spec 23781 1 23787
subst 23243 23245 23240 23777 23788
mp 23241 23242 23789
intro 23790
mp 23233 23237 23791
intro 23792
mp 23224 2738 23793
intro 23794
gen 23795
mp 23197 23213 23796
intro 23797
dne 23798
mp 23190 2738 23799
intro 23800
gen 23801
mp 23131 23181 23802
intro 23803
dne 23804
mp 23128 2738 23805
intro 23806
gen 23807
mp 291 2738 23808
intro 23809
dne 23810
intro 23811
intro 23812
intro 23813
intro 23814
gen 23815
gen 23816
gen 23817
gen 23818
mp 978 23118 23819
intro 23820
* 1429 69
= 23822 1
* 112 83
* 112 69
* 127 23825
= 23826 1
* 112 21610
* 146 148
= 1 23829
spec 23447 70 23448
refl 936
law 23832
subst 23830 936 23828 23831 23833
= 23826 6561
= 23825 1
* 17 148
= 1 23837
= 23837 1
= 23837 70
refl 21610
law 23841
subst 23840 70 10680 22682 23842
subst 23839 23061 22925 23082 23843
subst 23838 21610 22925 23844 23842
* 17 64
= 23417 1
* 1 69
= 23426 59
refl 23848
law 23850
subst 23849 69 1307 13453 23851
* 10680 5
spec 22676 5 22677
* 70 5
= 23438 10680
refl 23855
law 23857
subst 23856 70 10680 22682 23858
= 1 23438
spec 22659 5 22687
subst 23860 23855 23846 23861 23858
subst 23847 23855 23853 23859 23862
subst 23847 23853 23848 23854 23863
subst 23847 23848 22925 23852 23864
= 23825 882
refl 83
law 23867
subst 23866 59 64 22652 23868
subst 23836 23846 22925 23865 23869
subst 23836 22925 21610 23845 23870
refl 23824
law 23872
subst 23835 83 21610 23871 23873
subst 23827 23828 936 23834 23874
spec 21989 59 21990
subst 23823 23824 936 23875 23876
gen 23877
gen 23878
gen 23879
gen 23880
mp 941 23821 23881
intro 23882
* 17 22563
s 23884
= 16460 23885
imp 23886 89
all 23887
imp 23888 89
s 59
* 6 23890
= 23891 927
spec 23887 23890 2738
s 64
* 193 23894
* 1 1
* 1 23896
s 23897
= 23895 23898
* 6 5
s 23900
* 17206 23901
= 23902 1
+ 23896 23897
+ 23896 23904
+ 23896 23905
+ 1 23906
+ 1 23907
+ 1 23908
+ 51 23909
+ 51 23910
* 193 193
* 193 23912
s 23913
* 6 6
* 6 23915
s 23916
= 1 23917
= 23917 1
+ 23910 51
+ 925 926
+ 925 23921
+ 925 23922
+ 5 23923
+ 5 23924
+ 5 23925
+ 51 23926
+ 23927 51
= 23928 1
+ 23909 51
+ 51 23930
+ 23926 51
+ 51 23932
= 23933 304
= 23932 1
+ 51 23908
+ 1 23936
spec 22111 23908 22113
+ 23908 51
+ 1 23939
+ 23925 51
+ 5 23941
= 23942 8
= 23941 1
+ 51 23907
+ 1 23945
spec 22111 23907 22113
+ 23907 51
+ 1 23948
+ 23924 51
+ 5 23950
= 23951 8
= 23950 1
+ 51 23906
+ 1 23954
spec 22111 23906 22113
+ 23906 51
+ 1 23957
+ 23923 51
+ 5 23959
= 23960 8
= 23959 1
+ 51 23905
+ 23896 23963
+ 925 304
+ 925 1
+ 51 23966
= 23965 23967
+ 22563 8
+ 22563 1
+ 5 23970
= 23969 23971
all 23972
spec 34 23896 2738
spec 23973 51 23974
spec 23968 23905 23975
+ 23905 51
+ 23896 23977
+ 23922 51
+ 925 23979
= 23980 23966
= 23979 1
+ 51 23904
+ 23896 23983
spec 23968 23904 23975
+ 23904 51
+ 23896 23986
+ 23921 51
+ 925 23988
= 23989 23966
= 23988 1
+ 51 23897
+ 23896 23992
spec 23968 23897 23975
+ 23897 51
+ 23896 23995
+ 926 51
+ 925 23997
= 23998 23966
+ 926 1
+ 1 926
= 24000 24001
spec 15 23897 2738
spec 24002 51 24003
refl 23996
law 24005
subst 23999 23995 23992 24004 24006
+ 23921 1
+ 925 24000
= 24008 24009
+ 22563 5
+ 24011 1
= 24012 23969
all 24013
spec 23 23896 2738
spec 24014 23897 24015
spec 24010 51 24016
subst 23991 23996 23993 24007 24017
subst 23991 23993 23983 23994 24018
refl 23987
law 24020
subst 23990 23986 23983 24019 24021
+ 23922 1
+ 925 24008
= 24023 24024
spec 24014 23904 24015
spec 24025 51 24026
subst 23982 23987 23984 24022 24027
subst 23982 23984 23963 23985 24028
refl 23978
law 24030
subst 23981 23977 23963 24029 24031
+ 23923 1
+ 925 24023
= 24033 24034
spec 24014 23905 24015
spec 24035 51 24036
subst 23962 23978 23964 24032 24037
subst 23962 23964 23954 23976 24038
refl 23958
law 24040
subst 23961 23957 23954 24039 24041
+ 23924 1
+ 5 24033
= 24043 24044
spec 22 23906 20682
spec 24045 51 24046
subst 23953 23958 23955 24042 24047
subst 23953 23955 23945 23956 24048
refl 23949
law 24050
subst 23952 23948 23945 24049 24051
+ 23925 1
+ 5 24043
= 24053 24054
spec 22 23907 20682
spec 24055 51 24056
subst 23944 23949 23946 24052 24057
subst 23944 23946 23936 23947 24058
refl 23940
law 24060
subst 23943 23939 23936 24059 24061
+ 23926 1
+ 5 24053
= 24063 24064
spec 22 23908 20682
spec 24065 51 24066
subst 23935 23940 23937 24062 24067
subst 23935 23937 23910 23938 24068
refl 23931
law 24070
subst 23934 23930 23910 24069 24071
+ 23927 1
+ 51 24063
= 24073 24074
spec 22611 23909 22612
spec 24075 51 24076
subst 23929 23931 23911 24072 24077
s 23910
= 1 23928
+ 23910 0
s 24081
+ 23927 0
s 24083
= 24084 193
add0 23910
law 24086
refl 24082
law 24088
subst 24085 24081 23910 24087 24089
addS 23910 0
law 24091
subst 23929 24082 24079 24090 24092
refl 23920
law 24094
subst 24080 23920 24079 24093 24095
= 23917 193
= 23916 1
+ 1 23896
+ 1 24099
+ 51 24100
* 304 24101
+ 5 925
+ 5 24103
+ 51 24104
* 10005 24105
= 24106 1
+ 1 23905
+ 24101 24108
+ 5 23922
+ 24105 24110
= 24111 1
+ 24100 24108
+ 51 24113
+ 24104 24110
+ 51 24115
= 24116 304
= 24115 1
+ 24099 24108
+ 1 24119
+ 24103 24110
+ 5 24121
= 24122 8
= 24121 1
+ 23896 24108
+ 1 24125
+ 925 24110
+ 5 24127
= 24128 8
+ 925 8
+ 5 23966
= 24130 24131
spec 23973 1 23974
spec 24132 23905 24133
refl 24126
law 24135
subst 24129 24125 23907 24134 24136
+ 24103 1
= 24138 24131
spec 22 23896 20682
spec 24139 24108 24140
subst 24124 24126 23908 24137 24141
refl 24120
law 24143
subst 24123 24119 23908 24142 24144
+ 24104 1
+ 5 24138
= 24146 24147
spec 22 24099 20682
spec 24148 24108 24149
subst 24118 24120 23909 24145 24150
refl 24114
law 24152
subst 24117 24113 23909 24151 24153
+ 24105 1
+ 51 24146
= 24155 24156
spec 22611 24100 22612
spec 24157 24108 24158
subst 24112 24114 23910 24154 24159
* 51 24101
* 1 24101
+ 24161 24162
* 51 24105
* 5 24105
+ 24164 24165
= 24166 1
+ 24101 24162
+ 24105 24165
= 24169 24155
= 24165 1
* 1 24100
+ 52 24172
* 5 24104
+ 20733 24174
= 24175 1
+ 1 24172
+ 5 24174
= 24178 8
= 24174 1
* 1 24099
+ 23896 24181
* 5 24103
+ 925 24183
= 24184 23966
* 5 8
+ 925 59
= 24186 24187
spec 73 1 20785
spec 24188 23896 24189
refl 24182
law 24191
subst 24185 24181 23904 24190 24192
spec 24188 24099 24189
subst 24180 24182 23905 24193 24194
refl 24177
law 24196
subst 24179 24172 23905 24195 24197
+ 1 24174
= 24175 24199
refl 24173
law 24201
subst 24200 52 1 20793 24202
subst 24176 24177 24108 24198 24203
spec 20800 24100 20801
subst 24171 24173 24108 24204 24205
refl 24168
law 24207
subst 24170 24162 24108 24206 24208
+ 1 24165
= 24166 24210
= 24164 1
* 51 24100
+ 22730 24213
* 51 24104
+ 22730 24215
= 24216 1
+ 51 24213
+ 51 24215
= 24219 304
= 24215 1
* 51 24099
+ 55 24222
* 51 24103
+ 218 24224
= 24225 1
+ 1 24222
+ 5 24224
= 24228 8
= 24224 1
* 51 23896
+ 55 24231
* 51 925
+ 218 24233
= 24234 1
+ 1 24231
+ 5 24233
= 24237 8
spec 56 23896 2738
refl 24236
law 24240
subst 24238 24231 23896 24239 24241
+ 1 24233
= 24234 24243
refl 24232
law 24245
subst 24244 55 1 6643 24246
subst 24235 24236 24099 24242 24247
spec 22079 1 22080
spec 22078 23896 24249
subst 24230 24232 24099 24248 24250
refl 24227
law 24252
subst 24229 24222 24099 24251 24253
+ 1 24224
= 24225 24255
refl 24223
law 24257
subst 24256 55 1 6643 24258
subst 24226 24227 24100 24254 24259
spec 22078 24099 24249
subst 24221 24223 24100 24260 24261
refl 24218
law 24263
subst 24220 24213 24100 24262 24264
+ 1 24215
= 24216 24266
refl 24214
law 24268
subst 24267 22730 51 22745 24269
subst 24217 24218 24101 24265 24270
spec 22752 24100 22753
subst 24212 24214 24101 24271 24272
refl 24163
law 24274
subst 24211 24161 24101 24273 24275
subst 24167 24168 24109 24209 24276
spec 11904 1 11905
spec 11903 24101 24278
subst 24107 24163 24109 24277 24279
subst 24107 24109 23910 24160 24280
* 304 23912
* 10005 23915
= 24283 11901
= 23915 1
* 304 304
* 10005 10005
= 24287 1
+ 304 24099
spec 22610 24099 23168
* 1 304
+ 22750 24291
* 51 10005
* 5 10005
+ 24293 24294
= 24295 1
+ 304 24291
+ 10005 24294
= 24298 22609
= 24294 1
+ 52 23896
+ 20733 925
+ 1 925
= 24302 24303
refl 24301
law 24305
subst 24304 52 1 20793 24306
spec 20800 1 20801
subst 24300 24301 24099 24307 24308
refl 24297
law 24310
subst 24299 24291 24099 24309 24311
+ 1 24294
= 24295 24313
= 24293 1
+ 22730 218
= 24316 1
+ 51 55
+ 51 218
= 24319 304
refl 24318
law 24321
subst 24320 55 1 6643 24322
+ 1 218
= 24316 24324
refl 22751
law 24326
subst 24325 22730 51 22745 24327
subst 24317 24318 304 24323 24328
spec 22752 1 22753
subst 24315 22751 304 24329 24330
refl 24292
law 24332
subst 24314 22750 304 24331 24333
subst 24296 24297 24289 24312 24334
spec 11903 304 24278
subst 24288 24292 24289 24335 24336
subst 24288 24289 24101 24290 24337
* 304 193
* 10005 6
= 24340 11901
refl 24339
law 24342
subst 24341 193 304 10279 24343
* 1 6
= 23915 24345
refl 23912
law 24347
subst 24346 193 304 10279 24348
subst 24285 24339 24286 24344 24349
subst 24285 24286 24101 24338 24350
refl 24282
law 24352
subst 24284 23912 24101 24351 24353
* 1 23915
= 23916 24355
refl 23913
law 24357
subst 24356 193 304 10279 24358
subst 24098 24282 24102 24354 24359
subst 24098 24102 23910 24281 24360
refl 23914
law 24362
subst 24097 23913 23910 24361 24363
subst 23919 24079 23920 24096 24364
subst 23919 23920 23911 24078 24365
subst 23918 23914 23911 24366 24363
+ 51 304
+ 51 24099
* 24368 24369
+ 51 10005
+ 51 24103
* 24371 24372
= 24373 1
+ 1 24108
+ 51 24375
+ 24369 24376
+ 5 24110
+ 51 24378
+ 24372 24379
= 24380 1
+ 24099 24376
+ 51 24382
+ 24103 24379
+ 51 24384
= 24385 304
= 24384 1
+ 23896 24376
+ 1 24388
+ 925 24379
+ 5 24390
= 24391 8
= 24390 1
+ 23896 24375
+ 51 24394
+ 925 24378
+ 51 24396
= 24397 304
= 24396 1
spec 24132 24108 24133
subst 24399 24126 23908 24137 24400
refl 24395
law 24402
subst 24398 24394 23908 24401 24403
spec 23968 24375 23975
subst 24393 24395 23936 24404 24405
refl 24389
law 24407
subst 24392 24388 23936 24406 24408
spec 24139 24376 24140
subst 24387 24389 23937 24409 24410
subst 24387 23937 23910 23938 24411
refl 24383
law 24413
subst 24386 24382 23910 24412 24414
+ 24372 1
+ 51 24138
= 24416 24417
spec 22611 24099 22612
spec 24418 24376 24419
subst 24381 24383 23911 24415 24420
* 51 24369
* 304 24369
+ 24422 24423
* 51 24372
* 10005 24372
+ 24425 24426
= 24427 1
+ 24369 24423
+ 24372 24426
= 24430 24416
= 24426 1
+ 1 23904
+ 24369 24433
+ 5 23921
+ 24372 24435
= 24436 1
+ 24099 24433
+ 51 24438
+ 24103 24435
+ 51 24440
= 24441 304
= 24440 1
+ 23896 24433
+ 1 24444
+ 925 24435
+ 5 24446
= 24447 8
spec 24132 23904 24133
refl 24445
law 24450
subst 24448 24444 24108 24449 24451
spec 24139 24433 24140
subst 24443 24445 24375 24452 24453
refl 24439
law 24455
subst 24442 24438 24375 24454 24456
spec 24418 24433 24419
subst 24437 24439 24376 24457 24458
* 1 24369
+ 24422 24460
* 5 24372
+ 24425 24462
= 24463 1
+ 24369 24460
+ 24372 24462
= 24466 24416
= 24462 1
+ 52 24181
+ 20733 24183
= 24470 1
+ 1 24181
+ 5 24183
= 24473 8
refl 24472
law 24475
subst 24474 24181 23904 24190 24476
+ 1 24183
= 24470 24478
refl 24469
law 24480
subst 24479 52 1 20793 24481
subst 24471 24472 24433 24477 24482
spec 20800 24099 20801
subst 24468 24469 24433 24483 24484
refl 24465
law 24486
subst 24467 24460 24433 24485 24487
+ 1 24462
= 24463 24489
= 24425 1
+ 22730 24222
+ 22730 24224
= 24493 1
+ 51 24222
+ 51 24224
= 24496 304
refl 24495
law 24498
subst 24497 24222 24099 24251 24499
= 24493 24255
refl 24492
law 24502
subst 24501 22730 51 22745 24503
subst 24494 24495 24369 24500 24504
spec 22752 24099 22753
subst 24491 24492 24369 24505 24506
refl 24461
law 24508
subst 24490 24422 24369 24507 24509
subst 24464 24465 24434 24488 24510
spec 11903 24369 24278
subst 24432 24461 24434 24511 24512
subst 24432 24434 24376 24459 24513
refl 24429
law 24515
subst 24431 24423 24376 24514 24516
+ 1 24426
= 24427 24518
refl 24424
law 24520
subst 24519 24422 24369 24507 24521
subst 24428 24429 24377 24517 24522
* 24371 1
+ 55 11901
= 24524 24525
spec 11904 304 11905
spec 24526 24369 24527
subst 24374 24424 24377 24523 24528
subst 24374 24377 23911 24421 24529
* 193 1
s 24531
* 24368 24532
* 24371 23901
= 24534 24524
= 23901 1
+ 24099 51
+ 24103 51
= 24538 1
+ 51 23896
+ 1 24540
spec 22111 23896 22113
+ 23896 51
+ 1 24543
+ 925 51
+ 5 24545
= 24546 8
= 23966 24303
spec 15 23896 2738
spec 24548 51 24549
refl 24544
law 24551
subst 24547 24543 24540 24550 24552
spec 24139 51 24140
subst 24539 24544 24541 24553 24554
subst 24539 24541 24369 24542 24555
s 24099
= 1 24538
+ 24099 0
s 24559
+ 24103 0
s 24561
= 24562 193
add0 24099
law 24564
refl 24560
law 24566
subst 24563 24559 24099 24565 24567
addS 24099 0
law 24569
subst 24539 24560 24557 24568 24570
refl 24537
law 24572
subst 24558 24537 24557 24571 24573
= 23901 193
= 23900 1
* 304 1
* 10005 5
= 24578 1
+ 55 23896
+ 218 925
= 24581 24303
refl 24580
law 24583
subst 24582 55 1 6643 24584
spec 11903 1 24278
subst 24579 24580 24099 24585 24586
= 23900 64
refl 24531
law 24589
subst 24588 193 304 10279 24590
subst 24576 24577 24099 24587 24591
refl 24532
law 24593
subst 24575 24531 24099 24592 24594
subst 24536 24557 24537 24574 24595
subst 24536 24537 24369 24556 24596
refl 24533
law 24598
subst 24535 24532 24369 24597 24599
* 1 23901
= 23902 24601
s 193
= 17206 1
+ 304 51
+ 10005 51
= 24606 1
+ 51 10261
+ 51 10024
= 24609 304
refl 24608
law 24611
subst 24610 10261 304 10263 24612
spec 22610 51 23168
subst 24607 24608 24368 24613 24614
s 304
= 1 24606
+ 304 0
s 24618
+ 10005 0
s 24620
= 24621 193
add0 304
law 24623
refl 24619
law 24625
subst 24622 24618 304 24624 24626
addS 304 0
law 24628
subst 24607 24619 24616 24627 24629
refl 24605
law 24631
subst 24617 24605 24616 24630 24632
= 17206 193
refl 24603
law 24635
subst 24634 193 304 10279 24636
subst 24604 24616 24605 24633 24637
subst 24604 24605 24368 24615 24638
* 24603 24532
refl 24640
law 24641
subst 24602 24603 24368 24639 24642
subst 23903 24533 24370 24600 24643
subst 23903 24370 23911 24530 24644
subst 23903 23911 23914 24367 24645
subst 23899 193 5 16825 24646
mp 23892 23893 24647
intro 24648
mp 23889 2738 24649
intro 24650
gen 24651
mp 196 16818 24652
intro 24653
dne 24654
intro 24655
gen 24656
mp 933 23883 24657
intro 24658
mp 192 17013 16694
intro 24660
gen 24661
mp 924 24659 24662
intro 24663
imp 1263 908
imp 308 24665
all 24666
imp 24667 912
imp 24668 89
imp 24669 89
imp 308 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
imp 920 24675
all 24676
imp 1306 908
imp 308 24678
all 24679
imp 24680 200
imp 24681 89
imp 24682 89
imp 308 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
ind 920
= 59 168
imp 24690 89
all 24691
imp 24692 89
imp 1306 24693
imp 308 24694
all 24695
imp 102 89
imp 24696 24697
imp 24698 89
imp 24699 89
imp 483 24700
imp 24701 89
spec 24686 193 2738
mp 483 2738 23133
spec 13150 0 14096
mp 308 24705 2738
mp 1306 24706 2738
mp 1302 17182 24707
intro 24708
dne 24709
intro 24710
intro 24711
gen 24712
mp 24696 2738 24713
mp 102 24714 20069
intro 24715
mp 24699 24704 24716
intro 24717
mp 24702 24703 24718
intro 24719
mp 24688 24689 24720
imp 17342 908
imp 308 24722
all 24723
imp 24724 17097
imp 24725 89
imp 24726 89
imp 308 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
* 5 168
= 304 24733
imp 24734 89
all 24735
imp 24736 89
* 17 329
= 59 24738
imp 24739 89
all 24740
imp 24741 89
imp 1263 24742
imp 308 24743
all 24744
= 113 24733
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
imp 24745 24750
imp 24751 89
imp 24752 89
imp 24737 24753
imp 24754 89
spec 24730 24345 2738
spec 816 1 2738
spec 815 6 24757
mp 308 24758 2738
mp 1259 24759 17376
mp 24737 2738 24760
= 1 168
imp 24762 89
= 70 112
imp 24764 89
all 24765
imp 24766 89
= 70 148
imp 24768 89
all 24769
imp 24770 89
imp 24767 24771
spec 893 1 2738
spec 892 5 24773
spec 24772 168 24774
imp 562 993
imp 308 24776
spec 24777 1 2738
mp 308 24778 2738
spec 895 17 22445
spec 209 168 22443
mp 1263 24781 2738
mp 24763 24782 2738
mp 628 24780 24783
mp 451 24779 24784
mp 908 24775 24785
mp 24742 2738 24786
intro 24787
= 64 24733
spec 24740 5 2738
= 10680 24738
subst 1950 1 168 2738 6486
* 1 329
= 616 24793
spec 66 168 2738
spec 24794 5 24795
subst 24791 168 1 24792 24796
mp 24789 24790 24797
intro 24798
mp 24742 2738 24799
intro 24800
mp 24763 24788 24801
intro 24802
dne 24803
intro 24804
intro 24805
gen 24806
mp 24745 2738 24807
= 8 24733
imp 24809 89
all 24810
imp 24811 89
spec 12385 1 12386
spec 12985 24345 24813
mp 121 24814 2738
spec 903 1 2738
spec 902 6 24816
mp 1259 24817 17376
mp 24812 24815 24818
mp 24749 24808 24819
intro 24820
mp 24752 24761 24821
intro 24822
mp 24755 24756 24823
intro 24824
intro 24825
mp 121 2738 2738
intro 24827
intro 24828
mp 913 2738 24829
intro 24830
dne 24831
mp 121 24826 24832
intro 24833
mp 911 2738 2738
intro 24835
intro 24836
mp 913 2738 24837
intro 24838
dne 24839
mp 911 24834 24840
intro 24841
mp 914 2738 2738
intro 24843
intro 24844
mp 916 2738 24845
intro 24846
dne 24847
mp 914 24842 24848
intro 24849
mp 916 2738 19396
intro 24851
dne 24852
mp 308 24850 24853
intro 24854
mp 917 24855 2738
mp 24732 2738 24856
intro 24857
gen 24858
mp 919 2738 24859
intro 24860
dne 24861
intro 24862
gen 24863
mp 24677 24721 24864
gen 24865
mp 922 24664 24866
intro 24867
+ 11829 1
= 24869 69
imp 24870 89
all 24871
imp 24872 89
= 25 11829
imp 24874 89
all 24875
imp 24876 89
= 113 11831
imp 24878 89
all 24879
imp 24880 89
= 12305 5
imp 24882 89
all 24883
imp 24884 89
imp 24885 121
imp 24881 24886
spec 12986 20733 12987
spec 24887 59 24888
= 5 20733
imp 1446 121
spec 110 5 2738
spec 24891 20733 24892
= 1 11829
refl 20733
law 24895
subst 24894 20733 5 15147 24896
mp 24890 24893 24897
mp 24877 24889 24898
= 12305 148
imp 24900 89
all 24901
imp 24902 89
imp 308 24903
imp 13253 24904
all 13259
= 8249 148
imp 24907 89
all 24908
imp 24909 89
imp 108 24910
imp 16436 24911
all 24912
all 24913
spec 157 5 2738
spec 24914 5 24915
spec 24906 51 24916
spec 24905 1 24917
mp 19427 24918 19429
mp 308 24919 2738
mp 24873 24899 24920
intro 24921
gen 24922
gen 24923
mp 904 24868 24924
intro 24925
+ 10028 1
= 24927 10024
imp 24928 89
all 24929
imp 24930 89
= 15494 18
imp 24932 89
all 24933
imp 24934 89
imp 24935 12983
all 24936
spec 166 5 2738
spec 24937 1 24938
spec 164 51 24939
= 169 10024
imp 24941 89
all 24942
imp 24943 89
= 24927 168
imp 24945 89
all 24946
imp 24947 89
+ 4968 1
= 24949 329
imp 24950 89
all 24951
imp 24952 89
= 24949 5
imp 24954 89
all 24955
imp 24956 89
imp 4651 24957
imp 24953 24958
+ 4973 1
= 24960 17
imp 24961 89
all 24962
imp 24963 89
= 24960 5
imp 24965 89
all 24966
imp 24967 89
imp 108 24968
imp 24964 24969
all 24970
spec 125 10024 2738
spec 24971 6 24972
spec 24959 10261 24973
= 10024 6
imp 10030 24957
spec 110 10024 2738
spec 24976 6 24977
refl 6
law 24979
subst 24762 6 10005 10047 24980
subst 10030 10005 6 24981 10027
mp 24975 24978 24982
mp 24948 24974 24983
= 7 10024
imp 24985 89
all 24986
imp 24987 89
imp 186 4651
imp 16444 24989
spec 19486 193 19487
spec 24990 10261 24991
mp 173 24992 2738
= 193 10261
imp 10260 186
spec 110 193 2738
spec 24995 10261 24996
subst 10264 10261 304 10263 10277
subst 10260 304 10261 24998 10279
mp 24994 24997 24999
mp 24988 24993 25000
mp 24944 24984 25001
mp 24931 24940 25002
intro 25003
gen 25004
gen 25005
mp 897 24926 25006
intro 25007
= 6561 934
imp 25009 89
all 25010
imp 25011 89
* 112 64
= 25013 69
spec 25010 64 2738
* 127 1307
= 25016 1
* 882 5
* 1439 17
= 25019 10680
refl 25018
law 25021
subst 25020 882 17 2738 25022
= 1 25019
spec 10421 5 15376
subst 25024 25018 25013 25025 25022
subst 25017 25018 69 25023 25026
mp 25014 25015 25027
intro 25028
mp 25012 2738 25029
intro 25030
gen 25031
mp 885 2738 25032
intro 25033
dne 25034
intro 25035
gen 25036
gen 25037
gen 25038
mp 894 25008 25039
intro 25040
= 7 355
imp 25042 89
all 25043
imp 25044 89
imp 503 505
= 330 253
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 451 25051
imp 25052 89
imp 25053 89
imp 15800 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 387 25059
imp 495 25060
imp 25061 89
imp 9125 25062
imp 25063 89
imp 25064 89
imp 25046 25065
imp 25066 89
imp 859 25067
imp 204 25068
imp 797 25069
imp 387 25070
imp 495 25071
imp 1665 393
= 563 691
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
imp 562 25078
imp 25079 89
imp 25080 89
imp 12541 25081
imp 25082 89
imp 25083 89
all 25084
imp 25085 89
imp 499 25086
imp 1660 25087
imp 25088 89
imp 506 25089
imp 25090 89
imp 25091 89
imp 25073 25092
imp 25093 89
imp 25050 25094
imp 451 25095
imp 1554 25096
imp 499 25097
imp 1660 25098
all 25099
= 563 310
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
imp 562 25105
imp 25106 89
imp 25107 89
imp 15878 25108
imp 25109 89
imp 25110 89
all 25111
imp 25112 89
imp 499 25113
imp 12467 25114
imp 25115 89
imp 506 25116
imp 25117 89
imp 25118 89
imp 17537 25119
imp 25120 89
imp 17050 25121
imp 451 25122
imp 17046 25123
imp 499 25124
imp 12467 25125
all 25126
all 25127
spec 592 17 2738
spec 25128 1 25129
spec 25100 5 25130
spec 25072 1 25131
mp 383 25132 2738
imp 797 308
imp 1554 308
all 25135
spec 835 17 2738
spec 13148 17 13153
mp 1483 25138 13155
mp 383 25139 2738
mp 499 25137 25140
spec 25136 5 25141
spec 25134 1 25142
mp 831 25143 2738
mp 308 25133 25144
mp 831 25145 2738
mp 92 25146 22212
+ 219 1
= 25148 355
imp 25149 89
all 25150
imp 25151 89
= 7 219
imp 25153 89
all 25154
imp 25155 89
= 169 5047
imp 25157 89
all 25158
imp 25159 89
= 5048 5
imp 25161 89
all 25162
imp 25163 89
imp 25164 186
imp 25160 25165
s 55
spec 4654 25167 4655
spec 25166 10680 25168
= 193 25167
spec 24995 25167 24996
= 1 219
= 219 1
= 219 193
refl 25167
law 25175
subst 25174 55 1 6643 25176
subst 25173 193 10261 10278 25177
subst 25173 10261 304 10263 25178
subst 25172 25167 304 25179 25176
subst 10260 304 25167 25180 10279
mp 25170 25171 25181
mp 25156 25169 25182
= 1813 355
imp 25184 89
all 25185
imp 25186 89
= 25148 148
imp 25188 89
all 25189
imp 25190 89
= 5048 146
imp 25192 89
all 25193
imp 25194 89
imp 13233 25164
imp 25195 25196
+ 4957 1
= 25198 17
imp 25199 89
all 25200
imp 25201 89
= 25198 5
imp 25203 89
all 25204
imp 25205 89
imp 108 25206
imp 25202 25207
all 25208
spec 125 25167 2738
spec 25209 70 25210
spec 25197 10680 25211
= 5048 1439
imp 25213 89
all 25214
imp 25215 89
imp 108 25216
imp 387 25217
imp 495 25218
= 5048 9566
imp 25220 89
all 25221
imp 25222 89
imp 108 25223
imp 387 25224
imp 1660 25225
all 25226
spec 5065 17 5066
spec 25227 1 25228
spec 25219 1 25229
mp 383 25230 2738
mp 308 25231 25144
mp 92 25232 22212
mp 25191 25212 25233
spec 16088 10680 16089
mp 22650 25235 22682
mp 25187 25234 25236
mp 25152 25183 25237
mp 25045 25147 25238
intro 25239
intro 25240
gen 25241
gen 25242
gen 25243
mp 881 25041 25244
intro 25245
+ 23225 1
= 25247 148
imp 25248 89
all 25249
imp 25250 89
= 842 23225
imp 25252 89
all 25253
imp 25254 89
= 1565 19099
imp 25256 89
all 25257
imp 25258 89
+ 19099 1
= 25260 5
imp 25261 89
all 25262
imp 25263 89
= 1565 5
imp 25265 89
all 25266
imp 25267 89
imp 25264 25268
imp 25259 25269
= 15276 17
imp 25271 89
all 25272
imp 25273 89
= 15276 5
imp 25275 89
all 25276
imp 25277 89
imp 108 25278
imp 25274 25279
all 25280
spec 125 22557 2738
spec 25281 12845 25282
spec 25270 70 25283
+ 146 51
+ 25285 1
= 25286 23225
imp 25287 89
all 25288
imp 25289 89
= 842 25285
imp 25291 89
all 25292
imp 25293 89
+ 1563 51
= 1565 25295
imp 25296 89
all 25297
imp 25298 89
+ 25295 1
= 25300 5
imp 25301 89
all 25302
imp 25303 89
imp 25304 25268
imp 25299 25305
+ 148 51
spec 25281 25307 25282
spec 25306 12845 25308
= 22557 25307
= 841 1
imp 25311 25268
spec 110 22557 2738
spec 25312 25307 25313
= 1 25285
= 25285 1
spec 23414 51 23415
= 25285 10261
refl 25307
law 25319
subst 25318 148 355 22009 25320
subst 25316 22777 22577 25317 25321
subst 25315 25307 22577 25322 25320
s 355
+ 10391 51
= 1 25325
= 25325 1
+ 10391 0
s 25328
= 25329 193
add0 355
law 25331
refl 22783
law 25333
subst 25330 22782 355 25332 25334
addS 355 0
law 25336
subst 25327 22783 25324 25335 25337
refl 22777
law 25339
subst 25326 22777 25324 25338 25340
= 841 193
refl 22557
law 25343
subst 25342 148 355 22009 25344
subst 25311 25324 22777 25341 25345
subst 25311 22777 22577 25317 25346
subst 25311 22577 25307 25323 25347
mp 25310 25314 25348
mp 25294 25309 25349
+ 146 17
+ 25351 1
= 25352 23225
imp 25353 89
all 25354
imp 25355 89
= 25286 25351
imp 25357 89
all 25358
imp 25359 89
+ 1563 112
= 25300 25361
imp 25362 89
all 25363
imp 25364 89
+ 25361 1
= 25366 5
imp 25367 89
all 25368
imp 25369 89
imp 25370 25304
imp 25365 25371
+ 9579 51
+ 25373 1
= 25374 17
imp 25375 89
all 25376
imp 25377 89
= 25374 5
imp 25379 89
all 25380
imp 25381 89
imp 108 25382
imp 25378 25383
all 25384
+ 148 5
spec 125 25307 2738
spec 25385 25386 25387
spec 25372 12845 25388
= 147 146
imp 25390 89
all 25391
imp 25392 89
= 11369 1563
imp 25394 89
all 25395
imp 25396 89
= 25300 10348
imp 25398 89
all 25399
imp 25400 89
imp 308 25401
imp 25397 25402
+ 9579 1
= 25404 9579
imp 25405 89
all 25406
imp 25407 89
+ 9579 17
+ 25409 1
+ 9579 5
= 25410 25411
imp 25412 89
all 25413
imp 25414 89
imp 108 25415
imp 25408 25416
all 25417
= 2077 112
imp 25419 89
all 25420
imp 25421 89
+ 2076 17
+ 25423 1
= 25424 135
imp 25425 89
all 25426
imp 25427 89
imp 108 25428
imp 25422 25429
all 25430
all 25431
spec 144 148 2738
spec 25432 148 25433
spec 25418 51 25434
spec 25403 5 25435
spec 92 148 2738
mp 25393 25436 25437
mp 387 25438 2738
mp 25360 25389 25439
= 25386 12845
= 25351 1
imp 25442 25370
spec 110 25386 2738
spec 25443 12845 25444
= 1 23225
subst 25446 12845 23546 23695 23693
+ 355 5
spec 23414 5 23415
= 25351 42
refl 25386
law 25451
subst 25450 148 355 22009 25452
subst 25442 25448 23546 25449 25453
subst 25442 23546 12845 25447 25454
mp 25441 25445 25455
mp 25356 25440 25456
mp 25290 25350 25457
mp 25255 25284 25458
= 25260 1439
imp 25460 89
all 25461
imp 25462 89
imp 121 25463
imp 13685 25464
* 748 17
+ 25466 1
= 25467 9566
imp 25468 89
all 25469
imp 25470 89
imp 108 25471
imp 13695 25472
all 25473
* 4379 17
+ 25475 1
= 25476 148
imp 25477 89
all 25478
imp 25479 89
imp 108 25480
imp 13708 25481
all 25482
all 25483
spec 157 329 2738
spec 25484 17 25485
spec 25474 5 25486
spec 25465 1 25487
mp 840 25488 2738
mp 108 25489 2738
mp 25251 25459 25490
intro 25491
intro 25492
intro 25493
gen 25494
gen 25495
gen 25496
gen 25497
mp 853 25246 25498
intro 25499
imp 783 308
all 25501
imp 833 25502
all 25503
imp 720 308
all 25505
ind 833
imp 354 721
spec 723 5 2738
spec 25508 1 25509
mp 720 25510 2738
subst 1950 1 51 25511 6486
subst 308 51 1 25512 16217
intro 25513
gen 25514
mp 25506 25507 25515
= 5 15363
imp 25517 89
imp 15800 25518
imp 25519 89
imp 25520 89
all 25521
imp 25522 89
imp 15741 25523
imp 15195 89
imp 15006 25525
all 25526
spec 808 17 2738
spec 25527 5 25528
spec 25524 1 25529
mp 783 25530 2738
mp 799 2738 2738
intro 25532
intro 25533
mp 801 2738 25534
intro 25535
dne 25536
subst 1406 5 798 25537 5937
spec 815 112 24757
imp 15800 308
spec 25540 1 2738
mp 797 2738 2738
intro 25542
intro 25543
mp 801 2738 25544
intro 25545
dne 25546
mp 797 25541 25547
mp 308 25539 25548
mp 945 25549 2738
subst 308 798 5 25538 25550
mp 387 2738 25551
intro 25552
gen 25553
mp 804 25531 25554
intro 25555
dne 25556
intro 25557
gen 25558
intro 25559
gen 25560
mp 25504 25516 25561
intro 25562
gen 25563
mp 836 25500 25564
intro 25565
+ 22730 1
= 25567 69
imp 25568 89
all 25569
imp 25570 89
= 304 22730
imp 25572 89
all 25573
imp 25574 89
= 25567 5
imp 25576 89
all 25577
imp 25578 89
imp 25579 308
imp 25575 25580
spec 13151 22730 13152
spec 25581 59 25582
= 51 22730
= 51 1
imp 25585 308
spec 110 51 2738
spec 25586 22730 25587
= 1 22730
refl 22730
law 25590
subst 25589 22730 51 22745 25591
mp 25584 25588 25592
mp 25575 25583 25593
= 25567 148
imp 25595 89
all 25596
imp 25597 89
imp 308 25598
imp 499 25599
= 5666 1439
imp 25601 89
all 25602
imp 25603 89
imp 108 25604
imp 945 25605
all 25606
spec 20296 5 20297
spec 25607 51 25608
spec 25600 1 25609
mp 387 25610 2738
mp 308 25611 2738
mp 25571 25594 25612
intro 25613
intro 25614
gen 25615
gen 25616
mp 817 25566 25617
intro 25618
imp 15806 89
= 112 10000
imp 25621 89
imp 15844 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
s 23754
= 7 25628
imp 25629 89
all 25630
imp 25631 89
* 1 25628
+ 25633 5
= 112 25634
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
imp 25632 25639
imp 25640 89
imp 25641 89
all 25642
imp 18007 89
all 25644
imp 25645 89
all 25646
spec 746 5 2738
spec 25647 1 25648
spec 744 112 25649
= 127 10054
imp 25651 89
imp 15944 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
spec 25655 1 2738
= 127 225
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
imp 223 25663
imp 25664 89
= 395 244
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
imp 242 25670
imp 25671 89
= 395 519
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
imp 518 25677
imp 25678 89
imp 25672 25679
imp 1605 25680
all 25681
all 25682
= 169 1610
imp 25684 89
all 25685
imp 25686 89
+ 1615 17
= 127 25688
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
imp 25687 25693
imp 25694 89
imp 25695 89
imp 25683 25696
imp 25697 89
imp 25698 89
imp 25665 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
spec 15842 17 2738
= 217 5047
imp 25706 89
all 25707
imp 25708 89
+ 18075 51
= 112 25710
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
imp 25709 25715
imp 25716 89
* 256 127
s 25718
= 403 25719
imp 25720 89
all 25721
imp 25722 89
* 1 25719
+ 25724 401
= 252 25725
imp 25726 89
all 25727
imp 25728 89
imp 25729 89
imp 25723 25730
imp 25731 89
imp 1208 25732
imp 510 25733
all 25734
all 25735
imp 25736 25642
imp 25737 89
imp 25738 89
imp 25717 25739
imp 25740 89
spec 25702 5 2738
mp 25717 2738 2738
= 330 2277
imp 25744 89
all 25745
imp 25746 89
* 1264 252
s 25748
= 514 25749
imp 25750 89
all 25751
imp 25752 89
* 1 25749
+ 25754 512
= 395 25755
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
imp 25753 25760
imp 25761 89
imp 18803 25762
imp 25747 25763
* 256 395
s 25765
= 1672 25766
imp 25767 89
all 25768
imp 25769 89
* 1 25766
+ 25771 1670
= 309 25772
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
imp 25770 25777
imp 25778 89
imp 1084 25779
imp 12005 25780
all 25781
spec 25782 5 2738
spec 25764 1 25783
= 10298 4379
imp 25785 89
all 25786
imp 25787 89
imp 19031 4651
imp 11401 25789
spec 19486 395 19487
spec 25790 748 25791
mp 510 25792 2738
spec 102 395 2738
mp 25788 25793 25794
mp 15199 25784 25795
mp 1208 25796 2738
intro 25797
intro 25798
gen 25799
gen 25800
mp 25736 2738 25801
mp 25641 25802 2738
intro 25803
mp 25738 25743 25804
intro 25805
mp 25741 25742 25806
intro 25807
mp 25704 25705 25808
intro 25809
mp 15844 2738 25810
* 15203 17
s 25812
= 693 25813
imp 25814 89
all 25815
imp 25816 89
* 1 25813
+ 25818 691
= 112 25819
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
imp 25817 25824
imp 25825 89
= 563 25813
imp 25827 89
all 25828
imp 25829 89
+ 25818 127
= 112 25831
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
imp 25830 25836
imp 25837 89
* 11928 112
s 25839
= 1717 25840
imp 25841 89
all 25842
imp 25843 89
* 1 25840
+ 25845 252
= 127 25846
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
imp 25844 25851
imp 25852 89
= 7 25840
imp 25854 89
all 25855
imp 25856 89
+ 25845 5
= 127 25858
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
imp 25857 25863
imp 25864 89
imp 25865 4888
imp 25853 25866
* 12009 127
s 25868
= 169 25869
imp 25870 89
all 25871
imp 25872 89
* 1 25869
+ 25874 17
= 252 25875
imp 25876 89
all 25877
imp 25878 89
imp 25879 89
imp 25873 25880
imp 25881 89
= 7 25869
imp 25883 89
all 25884
imp 25885 89
+ 25874 5
= 252 25887
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 25886 25892
imp 25893 89
imp 25894 104
imp 25882 25895
all 25896
imp 18803 104
imp 18791 25898
all 25899
all 25900
= 309 664
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
imp 662 25906
imp 25907 89
= 309 676
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
imp 675 25913
imp 25914 89
imp 25915 104
imp 25908 25916
all 25917
all 25918
all 25919
spec 689 17 2738
spec 25920 5 25921
spec 25901 420 25922
spec 25897 112 25923
spec 25867 10000 25924
mp 25838 25925 2738
= 2332 748
imp 25927 89
all 25928
imp 25929 89
* 748 112
s 25931
= 7 25932
imp 25933 89
all 25934
imp 25935 89
* 1 25932
+ 25937 5
= 127 25938
imp 25939 89
all 25940
imp 25941 89
imp 25942 89
imp 25936 25943
imp 25944 89
= 312 25840
imp 25946 89
all 25947
imp 25948 89
+ 25845 310
= 127 25950
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
imp 25949 25955
imp 25956 89
imp 25945 25957
imp 25930 25958
imp 15199 25733
all 25960
spec 25961 127 2738
spec 25959 1 25962
spec 92 420 2738
mp 12001 25963 25964
mp 25641 25965 2738
mp 25826 25926 25966
mp 25621 25811 25967
intro 25968
mp 25624 25658 25969
intro 25970
mp 25657 2738 25971
intro 25972
gen 25973
mp 25643 25650 25974
intro 25975
dne 25976
intro 25977
mp 771 2738 2738
intro 25979
intro 25980
mp 773 2738 25981
intro 25982
dne 25983
mp 771 25978 25984
intro 25985
mp 755 2738 2738
intro 25987
intro 25988
mp 773 2738 25989
intro 25990
dne 25991
mp 755 25986 25992
intro 25993
mp 774 2738 2738
intro 25995
intro 25996
mp 776 2738 25997
intro 25998
dne 25999
mp 774 25994 26000
intro 26001
mp 776 2738 18693
intro 26003
dne 26004
mp 232 26002 26005
intro 26006
mp 777 26007 2738
mp 25627 2738 26008
intro 26009
gen 26010
mp 779 2738 26011
intro 26012
dne 26013
mp 25620 2738 26014
intro 26015
gen 26016
mp 782 2738 26017
intro 26018
dne 26019
intro 26020
gen 26021
gen 26022
gen 26023
mp 809 25619 26024
intro 26025
imp 651 89
all 26027
+ 1032 5
= 26029 17
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
imp 675 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
* 193 5
spec 735 26040 2738
spec 26039 17 26041
imp 683 89
all 26043
imp 26044 89
spec 26043 1 2738
= 26029 252
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 675 26051
imp 26052 89
imp 26053 683
* 958 1
+ 26055 5
= 26056 395
imp 26057 89
all 26058
imp 26059 89
imp 26060 89
imp 17876 26061
imp 26062 89
imp 26063 17885
all 26064
= 644 309
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
imp 242 26070
imp 26071 89
= 309 244
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 242 26077
imp 26078 89
imp 26072 26079
all 26080
all 26081
spec 740 112 2738
spec 26082 17 26083
spec 26065 5 26084
spec 26054 1 26085
mp 651 26086 2738
mp 251 26046 26087
intro 26088
mp 26045 2738 26089
intro 26090
gen 26091
mp 26028 26042 26092
intro 26093
dne 26094
gen 26095
gen 26096
gen 26097
mp 747 26026 26098
intro 26099
mp 242 2738 2738
intro 26101
intro 26102
mp 650 2738 26103
intro 26104
dne 26105
mp 242 2738 26106
mp 648 2738 2738
intro 26108
intro 26109
mp 650 2738 26110
intro 26111
dne 26112
spec 666 1 2738
+ 20174 17
= 26115 42
= 1032 663
spec 66 238 2738
spec 26117 1 26118
refl 644
law 26120
subst 26116 643 243 26119 26121
= 1 26115
subst 26123 644 127 2738 26121
subst 4453 644 244 26122 26124
mp 245 26114 26125
intro 26126
mp 668 2738 26127
intro 26128
gen 26129
mp 647 26113 26130
intro 26131
dne 26132
mp 248 26107 26133
intro 26134
intro 26135
gen 26136
gen 26137
gen 26138
gen 26139
mp 741 26100 26140
intro 26141
= 629 168
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
imp 628 26147
imp 26148 89
imp 26149 89
all 26150
imp 26151 89
imp 734 26152
all 26153
= 16826 0
imp 26155 89
all 26156
imp 26157 89
imp 26158 89
imp 4627 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
ind 734
+ 58 0
= 26166 0
imp 26167 89
all 26168
imp 26169 89
imp 26170 89
imp 483 26171
imp 26172 89
spec 26162 0 2738
* 193 0
+ 26175 0
= 26176 0
spec 26168 0 2738
* 6 0
+ 26179 0
= 26180 1
mul0 193
law 26182
add0 26175
law 26184
subst 26181 26175 0 26183 26185
mp 26177 26178 26186
intro 26187
mp 26170 24704 26188
intro 26189
mp 26173 26174 26190
intro 26191
mp 26164 26165 26192
+ 600 5
= 26194 329
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 16841 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
mp 728 2738 2738
intro 26205
intro 26206
mp 730 2738 26207
intro 26208
dne 26209
+ 23298 5
= 26211 420
imp 26212 89
all 26213
imp 26214 89
imp 26215 89
imp 16856 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
= 6 329
imp 26222 89
= 18108 420
imp 26224 89
all 26225
imp 26226 89
+ 600 168
= 26228 329
imp 26229 89
all 26230
imp 26231 89
imp 26232 89
imp 26227 26233
imp 26234 89
spec 26219 6 2738
imp 10023 89
= 1265 5
imp 26238 89
all 26239
imp 26240 89
imp 26237 26241
imp 4651 26242
spec 210 6 2738
spec 26243 329 26244
mp 19435 26245 2738
mp 26223 26246 2738
mp 26227 2738 26247
+ 616 6
= 26249 168
spec 26230 1 2738
+ 421 168
= 26252 1
s 629
+ 421 17
s 26255
= 26256 193
refl 26254
law 26258
subst 26257 629 17 2738 26259
addS 616 5
law 26261
subst 26253 26254 168 26260 26262
mp 26250 26251 26263
intro 26264
mp 26232 26248 26265
intro 26266
mp 26235 26236 26267
intro 26268
mp 26221 2738 26269
intro 26270
+ 600 0
= 26272 329
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
imp 16396 26277
imp 26278 89
spec 26219 0 2738
spec 483 112 2738
mp 16396 2738 26281
* 329 193
+ 26283 0
= 26284 168
spec 26274 193 2738
* 420 6
+ 26287 0
= 26288 1
+ 616 329
+ 421 420
= 26291 1
+ 64 1
+ 64 168
= 26293 26294
= 1 420
subst 24762 6 329 2738 24980
subst 26296 329 6 26297 13473
+ 58 6
refl 26299
law 26300
subst 26295 6 329 26298 26301
subst 26292 26249 168 26263 26302
mulS 329 1
law 26304
add0 26283
law 26306
subst 26289 26283 26290 26305 26307
subst 26289 26290 168 26303 26308
mp 26285 26286 26309
intro 26310
mp 26276 26282 26311
intro 26312
mp 26279 26280 26313
intro 26314
mp 26221 2738 26315
intro 26316
mp 26223 26271 26317
intro 26318
dne 26319
mp 26221 2738 26320
intro 26321
gen 26322
mp 727 26210 26323
intro 26324
dne 26325
intro 26326
mp 628 2738 2738
intro 26328
intro 26329
mp 730 2738 26330
intro 26331
dne 26332
mp 628 26327 26333
mp 26204 2738 26334
intro 26335
gen 26336
mp 733 2738 26337
intro 26338
dne 26339
intro 26340
gen 26341
mp 26154 26193 26342
gen 26343
mp 736 26142 26344
intro 26345
= 563 5047
imp 26347 89
all 26348
imp 26349 89
+ 18075 127
= 112 26351
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
imp 26350 26356
imp 26357 89
imp 18083 2559
imp 26358 26359
= 169 4957
imp 26361 89
all 26362
imp 26363 89
+ 18041 17
= 127 26365
imp 26366 89
all 26367
imp 26368 89
imp 26369 89
imp 26364 26370
imp 26371 89
= 7 4957
imp 26373 89
all 26374
imp 26375 89
+ 18041 5
= 127 26377
imp 26378 89
all 26379
imp 26380 89
imp 26381 89
imp 26376 26382
imp 26383 89
imp 26384 104
imp 26372 26385
all 26386
= 395 664
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
imp 662 26392
imp 26393 89
= 395 676
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 675 26399
imp 26400 89
imp 26401 104
imp 26394 26402
all 26403
all 26404
all 26405
spec 689 5 2738
spec 26406 1 26407
spec 687 0 26408
spec 26387 17 26409
spec 26360 51 26410
mp 342 26411 2738
mp 232 26412 2738
intro 26413
mp 342 2738 2738
intro 26415
intro 26416
mp 710 2738 26417
intro 26418
dne 26419
mp 342 26414 26420
intro 26421
mp 709 2738 2738
intro 26423
intro 26424
mp 710 2738 26425
intro 26426
dne 26427
mp 709 26422 26428
intro 26429
mp 711 2738 2738
intro 26431
intro 26432
mp 713 2738 26433
intro 26434
dne 26435
mp 711 26430 26436
intro 26437
mp 713 2738 18693
intro 26439
dne 26440
mp 232 26438 26441
intro 26442
mp 714 26443 2738
mp 2172 2738 26444
intro 26445
gen 26446
mp 716 2738 26447
intro 26448
dne 26449
mp 2166 2738 26450
intro 26451
gen 26452
mp 719 2738 26453
intro 26454
dne 26455
intro 26456
gen 26457
gen 26458
mp 724 26346 26459
intro 26460
+ 1032 17
= 26462 252
imp 26463 89
all 26464
imp 26465 89
imp 26466 89
imp 662 26467
imp 26468 89
+ 20322 112
= 26470 395
imp 26471 89
all 26472
imp 26473 89
imp 26474 89
imp 20155 26475
imp 26476 89
= 7 19543
imp 26478 89
all 26479
imp 26480 89
+ 20322 5
= 26482 395
imp 26483 89
all 26484
imp 26485 89
imp 26486 89
imp 26481 26487
imp 26488 89
imp 26489 1446
imp 26477 26490
+ 20334 17
= 26492 309
imp 26493 89
all 26494
imp 26495 89
imp 26496 89
imp 19578 26497
imp 26498 89
= 7 19574
imp 26500 89
all 26501
imp 26502 89
+ 20334 5
= 26504 309
imp 26505 89
all 26506
imp 26507 89
imp 26508 89
imp 26503 26509
imp 26510 89
imp 26511 104
imp 26499 26512
all 26513
= 617 400
imp 26515 89
all 26516
imp 26517 89
imp 26518 89
imp 615 26519
imp 26520 89
= 629 400
imp 26522 89
all 26523
imp 26524 89
imp 26525 89
imp 628 26526
imp 26527 89
imp 26528 104
imp 26521 26529
all 26530
all 26531
spec 641 127 2738
spec 26532 237 26533
spec 26514 5 26534
spec 26491 1 26535
+ 19548 5
= 395 26537
imp 26538 89
all 26539
imp 26540 89
imp 26541 89
imp 26481 26542
imp 26543 89
imp 26544 26489
+ 20356 5
= 26546 309
imp 26547 89
all 26548
imp 26549 89
imp 26550 89
imp 1075 26551
imp 26552 89
imp 1084 26553
all 26554
= 400 244
imp 26556 89
all 26557
imp 26558 89
imp 26559 89
imp 242 26560
imp 26561 89
= 644 400
imp 26563 89
all 26564
imp 26565 89
imp 26566 89
imp 242 26567
imp 26568 89
imp 26562 26569
all 26570
all 26571
spec 655 127 2738
spec 26572 112 26573
spec 26555 17 26574
spec 26545 5 26575
mp 671 26576 2738
mp 26469 26536 26577
spec 26545 1 26575
mp 683 26579 2738
mp 26053 26578 26580
intro 26581
intro 26582
gen 26583
gen 26584
gen 26585
gen 26586
gen 26587
mp 690 26461 26588
intro 26589
mp 250 2738 26103
intro 26591
dne 26592
mp 242 2738 26593
spec 26464 1 2738
= 26115 1
subst 26596 244 127 20099 26122
mp 645 26595 26597
intro 26598
mp 26466 2738 26599
intro 26600
gen 26601
mp 247 20092 26602
intro 26603
dne 26604
mp 648 26594 26605
intro 26606
intro 26607
gen 26608
gen 26609
gen 26610
gen 26611
mp 656 26590 26612
intro 26613
imp 602 89
all 26615
= 598 26255
= 4969 13559
imp 26618 4732
spec 16555 17 16556
spec 26619 421 26620
+ 23754 127
= 26622 1
+ 23298 112
+ 23754 112
= 26624 26625
spec 11771 1 11772
= 330 531
imp 26628 89
all 26629
imp 26630 89
= 563 748
imp 26632 89
all 26633
imp 26634 89
+ 532 112
= 26636 395
+ 23298 127
= 26638 395
imp 26639 204
imp 26637 26640
imp 26635 26641
= 1717 4379
imp 26643 89
all 26644
imp 26645 89
+ 1609 127
= 26647 309
* 748 1
+ 26649 252
= 26650 309
imp 26651 204
imp 26648 26652
imp 26646 26653
all 26654
= 2332 2277
imp 26656 89
all 26657
imp 26658 89
+ 6050 252
= 26660 400
* 4379 1
+ 26662 17
= 26663 400
imp 26664 204
imp 26661 26665
imp 26659 26666
all 26667
all 26668
= 563 2020
imp 26670 89
all 26671
imp 26672 89
+ 11601 112
= 26674 511
* 2277 1
+ 26676 17
= 26677 511
imp 26678 204
imp 26675 26679
imp 26673 26680
all 26681
all 26682
all 26683
all 16486
spec 610 252 2738
spec 26685 127 26686
spec 26684 17 26687
spec 26669 112 26688
spec 26655 1 26689
spec 26642 5 26690
mp 26631 26691 2738
mp 602 26692 2738
mp 599 26693 2738
mp 108 26627 26694
= 1717 748
imp 26696 89
all 26697
imp 26698 89
= 26622 395
= 26624 395
imp 26701 451
imp 26700 26702
imp 26699 26703
= 2332 4379
imp 26705 89
all 26706
imp 26707 89
+ 1609 252
= 26709 309
+ 26649 127
= 26711 309
imp 26712 204
imp 26710 26713
imp 26708 26714
all 26715
= 4380 2277
imp 26717 89
all 26718
imp 26719 89
+ 6050 395
= 26721 400
imp 26722 26665
imp 26720 26723
all 26724
all 26725
spec 26684 112 26687
spec 26726 17 26727
spec 26716 5 26728
spec 26704 1 26729
mp 597 26730 2738
mp 599 26731 2738
mp 602 26732 2738
mp 204 26695 26733
subst 1406 5 1 26734 5937
subst 1950 1 5 26735 6486
refl 26255
law 26737
subst 26626 5 1 26736 26738
= 1 26636
refl 601
law 26741
subst 26740 601 252 2738 26742
subst 3101 601 26255 26739 26743
subst 26623 252 26255 26744 2738
mp 26617 26621 26745
mp 4698 2738 26746
intro 26747
gen 26748
mp 26616 2738 26749
intro 26750
dne 26751
mp 37 2738 26752
intro 26753
gen 26754
mp 620 2738 26755
intro 26756
dne 26757
intro 26758
mp 633 2738 2738
intro 26760
intro 26761
mp 635 2738 26762
intro 26763
dne 26764
mp 633 26759 26765
intro 26766
mp 635 2738 26330
intro 26768
dne 26769
mp 628 26767 26770
intro 26771
mp 636 26772 2738
intro 26773
mp 621 2738 2738
intro 26775
intro 26776
mp 623 2738 26777
intro 26778
dne 26779
mp 621 26774 26780
intro 26781
intro 16872
intro 26783
mp 623 2738 26784
intro 26785
dne 26786
mp 615 26782 26787
intro 26788
mp 624 26789 2738
intro 26790
intro 26791
gen 26792
gen 26793
gen 26794
gen 26795
mp 642 26614 26796
intro 26797
s 26622
+ 26799 1
= 26800 26622
imp 26801 89
all 26802
imp 26803 89
spec 181 598 2738
+ 26636 1
= 26806 26622
imp 26807 89
all 26808
imp 26809 89
= 26800 26636
imp 26811 89
all 26812
imp 26813 89
+ 25931 252
s 26815
+ 26816 1
+ 25466 127
= 26817 26818
imp 26819 89
all 26820
imp 26821 89
+ 26818 1
= 26823 5
imp 26824 89
all 26825
imp 26826 89
= 26817 5
imp 26828 89
all 26829
imp 26830 89
imp 26827 26831
imp 26822 26832
* 4379 127
+ 26834 395
s 26835
+ 26836 1
= 26837 17
imp 26838 89
all 26839
imp 26840 89
= 26837 5
imp 26842 89
all 26843
imp 26844 89
imp 108 26845
imp 26841 26846
all 26847
s 598
spec 125 26849 2738
spec 26848 601 26850
spec 26833 598 26851
+ 23754 531
+ 26853 1
= 26854 26636
imp 26855 89
all 26856
imp 26857 89
= 26800 26853
imp 26859 89
all 26860
imp 26861 89
+ 25931 748
= 26817 26863
imp 26864 89
all 26865
imp 26866 89
+ 26863 1
= 26868 5
imp 26869 89
all 26870
imp 26871 89
imp 26872 26831
imp 26867 26873
spec 26848 26291 26850
spec 26874 601 26875
+ 23754 420
+ 26877 1
= 26878 26853
imp 26879 89
all 26880
imp 26881 89
= 26800 26877
imp 26883 89
all 26884
imp 26885 89
+ 25931 531
= 26817 26887
imp 26888 89
all 26889
imp 26890 89
+ 26887 1
= 26892 5
imp 26893 89
all 26894
imp 26895 89
imp 26896 26831
imp 26891 26897
+ 421 329
spec 26848 26899 26850
spec 26898 26291 26900
= 26849 26899
= 26799 1
imp 26903 26831
spec 110 26849 2738
spec 26904 26899 26905
= 1 26877
addS 421 112
law 26908
refl 26899
law 26910
subst 26907 26899 26849 26909 26911
mp 26902 26906 26912
mp 26886 26901 26913
+ 23754 1
= 26915 23754
imp 26916 89
all 26917
imp 26918 89
+ 25931 1
= 26920 25931
imp 26921 89
all 26922
imp 26923 89
+ 25931 5
= 26892 26925
imp 26926 89
all 26927
imp 26928 89
imp 4915 26929
imp 26924 26930
+ 26834 1
= 26932 26834
imp 26933 89
all 26934
imp 26935 89
+ 26834 17
+ 26937 1
+ 26834 5
= 26938 26939
imp 26940 89
all 26941
imp 26942 89
imp 108 26943
imp 26936 26944
all 26945
+ 18555 1
= 26947 112
imp 26948 89
all 26949
imp 26950 89
+ 18555 17
+ 26952 1
= 26953 135
imp 26954 89
all 26955
imp 26956 89
imp 108 26957
imp 26951 26958
all 26959
all 26960
spec 144 421 2738
spec 26961 421 26962
spec 26946 329 26963
spec 26931 420 26964
spec 92 421 2738
mp 26919 26965 26966
mp 597 26967 2738
mp 26882 26914 26968
mp 26862 26876 26969
+ 532 1
= 26971 26636
imp 26972 89
all 26973
imp 26974 89
= 26854 532
imp 26976 89
all 26977
imp 26978 89
= 26868 25466
imp 26980 89
all 26981
imp 26982 89
= 25467 5
imp 26984 89
all 26985
imp 26986 89
imp 26987 26872
imp 26983 26988
+ 26834 4379
+ 26990 1
= 26991 17
imp 26992 89
all 26993
imp 26994 89
= 26991 5
imp 26996 89
all 26997
imp 26998 89
imp 108 26999
imp 26995 27000
all 27001
spec 125 26291 2738
spec 27002 600 27003
spec 26989 601 27004
* 531 168
+ 27006 1
= 27007 532
imp 27008 89
all 27009
imp 27010 89
= 26854 27006
imp 27012 89
all 27013
imp 27014 89
* 748 329
= 26868 27016
imp 27017 89
all 27018
imp 27019 89
+ 27016 1
= 27021 5
imp 27022 89
all 27023
imp 27024 89
imp 27025 26872
imp 27020 27026
spec 27002 26287 27003
spec 27027 600 27028
= 26291 26287
= 26853 1
imp 27031 26872
spec 110 26291 2738
spec 27032 26287 27033
= 1 27006
mulS 420 5
law 27036
refl 26287
law 27038
subst 27035 26287 26291 27037 27039
mp 27030 27034 27040
mp 27015 27029 27041
= 27021 1609
imp 27043 89
all 27044
imp 27045 89
imp 4651 27046
imp 25930 27047
= 4380 4379
imp 27049 89
all 27050
imp 27051 89
= 25476 6050
imp 27053 89
all 27054
imp 27055 89
imp 108 27056
imp 27052 27057
all 27058
= 2278 112
imp 27060 89
all 27061
imp 27062 89
* 2277 17
+ 27064 1
= 27065 148
imp 27066 89
all 27067
imp 27068 89
imp 108 27069
imp 27063 27070
all 27071
all 27072
spec 157 420 2738
spec 27073 420 27074
spec 27059 6 27075
spec 27048 1 27076
mp 12001 27077 25964
mp 186 27078 2738
mp 27011 27042 27079
mp 26979 27005 27080
= 601 601
spec 26973 17 2738
mp 27082 27083 26742
intro 27084
mp 26975 27081 27085
mp 26858 26970 27086
mp 26814 26852 27087
= 601 598
= 26636 1
imp 27090 26827
spec 110 601 2738
spec 27091 598 27092
= 1 26622
refl 598
law 27095
subst 27094 598 252 2738 27096
subst 27090 252 598 27097 2738
mp 27089 27093 27098
mp 26810 27088 27099
mp 26804 26805 27100
intro 27101
mp 186 27102 13390
intro 27103
dne 27104
intro 27105
intro 27106
intro 27107
gen 27108
gen 27109
gen 27110
gen 27111
gen 27112
gen 27113
mp 611 26798 27114
intro 27115
imp 5038 1253
imp 1660 27117
spec 17160 112 17161
spec 27118 51 27119
mp 495 27120 2738
mp 503 27121 2738
mp 1855 17155 27122
intro 27123
dne 27124
intro 27125
mp 504 2738 27126
= 113 0
imp 27128 89
all 27129
imp 27130 89
imp 1117 308
imp 945 27132
spec 13151 17 13152
spec 27133 0 27134
mp 499 27135 2738
imp 2559 1117
spec 110 17 2738
spec 27137 0 27138
mp 505 27139 2738
mp 27131 27136 27140
mp 1302 17182 27141
intro 27142
dne 27143
intro 27144
mp 506 2738 27145
spec 574 1 2738
mp 456 19504 2738
intro 27148
mp 459 17791 27149
intro 27150
mp 462 27147 27151
intro 27152
intro 27153
intro 27154
mp 578 27146 27155
intro 27156
mp 581 27127 27157
intro 27158
intro 27159
intro 27160
intro 27161
intro 27162
intro 27163
gen 27164
gen 27165
gen 27166
gen 27167
mp 593 27116 27168
intro 27169
mp 186 2738 13390
intro 27171
dne 27172
intro 27173
gen 27174
gen 27175
mp 491 27170 27176
intro 27177
imp 1950 89
spec 209 5 22443
imp 912 451
spec 206 5 2738
spec 27181 1 27182
mp 200 27183 2738
mp 204 27180 27184
spec 24891 1 24892
subst 1950 1 5 2738 6486
mp 104 27186 27187
mp 108 2738 27188
intro 27189
mp 27179 27185 27190
intro 27191
gen 27192
gen 27193
mp 487 27178 27194
intro 27195
gen 16716
mp 484 27196 27197
intro 27198
mp 470 2738 2738
intro 27200
intro 27201
mp 472 2738 27202
intro 27203
dne 27204
mp 467 2738 2738
intro 27206
intro 27207
mp 469 27205 27208
intro 27209
dne 27210
mp 383 27211 2738
mp 387 27212 2738
intro 27213
intro 27214
intro 27215
gen 27216
gen 27217
gen 27218
mp 479 27199 27219
intro 27220
imp 709 276
imp 27222 89
imp 27223 89
imp 232 27224
imp 27225 89
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
all 27230
imp 27231 89
= 7 5046
imp 27233 89
all 27234
imp 27235 89
imp 27236 89
imp 308 27237
imp 27238 89
imp 27239 89
imp 27232 27240
imp 27241 89
spec 366 51 2738
spec 287 5 2738
mp 27232 2738 27244
= 1 5046
refl 218
law 27247
subst 27246 218 5 22068 27248
subst 186 5 218 27249 2738
mp 27236 19394 27250
intro 27251
mp 27239 27245 27252
intro 27253
mp 27242 27243 27254
intro 27255
intro 27256
intro 27257
mp 370 16789 27258
intro 27259
mp 373 17154 27260
intro 27261
intro 27262
gen 27263
gen 27264
mp 379 27221 27265
intro 27266
= 51 225
imp 27268 89
all 27269
imp 27270 89
imp 27271 89
imp 223 27272
imp 27273 89
= 51 244
imp 27275 89
all 27276
imp 27277 89
imp 27278 89
imp 242 27279
imp 27280 89
s 452
+ 27282 1
= 27283 258
imp 27284 89
all 27285
imp 27286 89
+ 263 452
= 51 27288
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
imp 27287 27293
imp 27294 89
imp 27281 27295
imp 236 27296
all 27297
all 27298
imp 27274 89
imp 27299 27300
imp 27301 89
imp 27302 89
imp 27274 27303
imp 27304 89
imp 27305 89
all 27306
imp 27307 89
spec 285 51 2738
s 22730
= 217 27310
imp 27311 89
all 27312
imp 27313 89
* 1 27310
+ 27315 51
= 51 27316
imp 27317 89
all 27318
imp 27319 89
imp 27320 89
imp 27314 27321
imp 27322 89
* 168 51
s 27324
= 7 27325
imp 27326 89
all 27327
imp 27328 89
* 1 27325
+ 27330 5
= 51 27331
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
imp 27329 27336
imp 27337 89
+ 25324 1
* 256 51
s 27340
= 27339 27341
imp 27342 89
all 27343
imp 27344 89
* 1 27341
+ 27346 355
= 51 27347
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
imp 27345 27352
imp 27353 89
imp 27338 27354
imp 236 27355
all 27356
all 27357
imp 27323 89
imp 27358 27359
imp 27360 89
imp 27361 89
imp 27323 27362
imp 27363 89
spec 27306 51 2738
+ 216 0
= 27366 27310
spec 27312 0 2738
= 27366 1
= 1 27310
= 27310 1
= 27310 193
refl 27310
law 27373
subst 27372 22730 51 22745 27374
subst 27371 216 11825 11874 27375
subst 27370 27310 11825 27376 27374
+ 11825 0
add0 11825
law 27379
= 27366 5887
refl 27366
law 27382
subst 27381 216 11825 11874 27383
subst 27369 27378 11825 27380 27384
subst 27369 11825 27310 27377 27385
mp 27367 27368 27386
intro 27387
mp 27314 2738 27388
* 0 27310
+ 27390 51
= 51 27391
spec 27318 0 2738
= 1 27391
= 27391 1
= 27391 10261
= 27390 1
* 0 11825
spec 49 11825 2738
= 27390 48
refl 27390
law 27401
subst 27400 27310 11825 27376 27402
subst 27397 27398 0 27399 27403
refl 27391
law 27405
subst 27396 27390 0 27404 27406
subst 27395 16221 51 16222 27407
subst 27394 27391 51 27408 27406
mp 27392 27393 27409
intro 27410
mp 27320 27389 27411
intro 27412
mp 27323 2738 27413
mp 27358 2738 19499
mp 27323 27415 27413
intro 27416
mp 27361 27414 27417
intro 27418
mp 27364 27365 27419
intro 27420
mp 27308 27309 27421
intro 27422
gen 27423
mp 288 27267 27424
intro 27425
spec 19486 1 19487
spec 4653 5 27427
spec 18385 1 18386
mp 108 27429 2738
mp 187 27430 2738
mp 186 27428 27431
mp 204 27432 2738
mp 19472 19473 27433
intro 27434
dne 27435
intro 27436
intro 27437
gen 27438
gen 27439
mp 215 27426 27440
intro 27441
spec 838 1 2738
+ 420 5
= 27444 1
= 1 133
refl 135
law 27447
subst 27446 135 17 2738 27448
subst 1387 17 135 27449 15963
= 27444 128
+ 51 13559
+ 112 193
+ 127 6
= 1 27454
= 27454 1
+ 127 10005
= 27457 1
+ 51 13521
= 27459 304
spec 4970 1 4971
refl 15474
law 27462
subst 27460 113 13559 27461 27463
+ 127 304
+ 51 128
= 27465 27466
spec 21120 51 21121
spec 27467 1 27468
subst 27458 15474 27452 27464 27469
= 27454 128
refl 27453
law 27472
subst 27471 193 304 10279 27473
subst 27456 15473 27452 27470 27474
subst 27455 27453 27452 27475 27473
+ 4965 1
+ 15471 5
= 27478 1
+ 15471 1
= 27480 27466
spec 22611 112 22612
spec 27481 1 27482
subst 27479 15474 27452 27464 27483
= 27444 13
refl 330
law 27486
subst 27485 329 4965 5000 27487
subst 27445 27477 27452 27484 27488
subst 27445 27452 27453 27476 27489
subst 27451 193 5 16825 27490
subst 27445 135 17 27450 27491
mp 1739 27443 27492
intro 27493
mp 840 2738 27494
intro 27495
gen 27496
mp 196 17014 27497
intro 27498
dne 27499
mp 1742 2738 27500
intro 27501
= 112 113
subst 27503 0 1 14562 15184
subst 2559 25 5 2738 27504
mp 37 2738 27505
intro 27506
dne 27507
mp 1742 2738 27508
intro 27509
mp 192 27502 27510
intro 27511
dne 27512
mp 1742 2738 27513
intro 27514
gen 27515
mp 107 2738 27516
intro 27517
dne 27518
intro 27519
intro 27520
gen 27521
gen 27522
mp 211 27442 27523
intro 27524
= 8 168
imp 27526 89
all 27527
imp 27528 89
imp 488 27529
all 27530
imp 206 27531
all 27532
imp 97 89
imp 27534 1306
all 27535
ind 206
mp 97 2738 4659
intro 27538
dne 27539
intro 27540
gen 27541
mp 27536 27537 27542
= 25 329
imp 27544 89
all 27545
imp 27546 89
spec 175 1 2738
spec 174 17 27548
imp 17097 562
spec 27550 1 2738
imp 1117 16420
spec 175 17 2738
spec 27552 1 27553
mp 121 27554 2738
subst 1746 193 5 16825 27555
mp 1742 2738 27556
intro 27557
mp 912 27551 27558
mp 451 27549 27559
subst 17342 193 5 16825 27560
mp 27547 2738 27561
intro 27562
gen 27563
mp 196 17014 27564
intro 27565
dne 27566
mp 27529 2738 27567
intro 27568
spec 97 6 2738
subst 1263 0 1 14562 27570
mp 27529 2738 27571
intro 27572
mp 192 27569 27573
intro 27574
dne 27575
intro 27576
gen 27577
intro 27578
gen 27579
mp 27533 27543 27580
mp 207 27525 27581
intro 27582
= 193 0
imp 27584 89
= 6 193
imp 27586 89
all 27587
imp 27588 89
imp 27585 27589
imp 198 27590
all 27591
imp 297 89
= 0 193
imp 27594 89
all 27595
imp 27596 89
imp 27593 27597
ind 198
mp 297 2738 5086
intro 27600
dne 27601
intro 27602
mp 27598 27599 27603
= 193 193
spec 27587 1 2738
refl 193
law 27607
mp 27605 27606 27608
intro 27609
intro 27610
intro 27611
gen 27612
mp 27592 27604 27613
mp 199 27583 27614
intro 27615
mp 186 27428 2738
spec 110 1 2738
spec 109 5 27618
subst 1406 5 1 2738 5937
mp 1950 27619 27620
mp 204 27617 27621
mp 19472 19473 27622
intro 27623
intro 27624
gen 27625
gen 27626
mp 190 27616 27627
intro 27628
nz 1
law 27630
+ 5 193
= 27632 10031
+ 1 6
= 27634 5887
imp 27635 1254
= 10051 13
= 168 5
imp 27637 27638
all 27639
spec 46 193 2738
spec 27640 0 27641
spec 27636 5 27642
+ 17 6
= 27644 1
= 1 10033
refl 10031
law 27647
subst 27646 10031 5 10037 27648
subst 23147 5 10031 27649 2738
+ 17 10005
= 27651 1
+ 17 304
= 27653 23156
spec 20964 51 20965
spec 27654 1 27655
subst 27652 22110 23144 23154 27656
= 27644 25
refl 27632
law 27659
subst 27658 193 304 10279 27660
subst 27645 22109 23144 27657 27661
subst 27645 23144 7 23166 27662
subst 27645 7 10031 27650 27663
mp 27633 27643 27664
mp 27584 27631 27665
mp 89 2738 27666
intro 27667
gen 27668
mp 179 2738 27669
intro 27670
dne 27671
intro 27672
gen 27673
mp 182 27629 27674
intro 27675
spec 16442 1 2738
= 13662 193
= 1 135
refl 25
law 27680
subst 27679 25 5 2738 27681
subst 1406 5 25 27682 5937
= 13662 1
+ 51 42
s 25
= 1 13663
= 13663 1
+ 42 51
+ 5 112
+ 27690 51
= 27691 1
+ 1 13555
spec 22111 17 22113
+ 1 10028
+ 5 4968
= 27696 8
refl 27695
law 27698
subst 27697 10028 13555 15448 27699
+ 27690 1
= 27701 20962
spec 22 17 20682
spec 27702 51 27703
subst 27692 27695 27693 27700 27704
subst 27692 27693 27685 27694 27705
s 42
= 1 27691
+ 42 0
s 27709
+ 27690 0
s 27711
= 27712 193
add0 42
law 27714
refl 27710
law 27716
subst 27713 27709 42 27715 27717
addS 42 0
law 27719
subst 27692 27710 27707 27718 27720
refl 27689
law 27722
subst 27708 27689 27707 27721 27723
= 13663 193
spec 13560 1 13561
refl 27686
law 27727
subst 27725 25 42 27726 27728
subst 27688 27707 27689 27724 27729
subst 27688 27689 27685 27706 27730
subst 27687 27686 27685 27731 27728
+ 4965 5
= 27733 1
+ 51 135
= 27735 304
refl 23156
law 27737
subst 27736 25 42 27726 27738
= 27477 15474
spec 22611 17 22612
spec 27740 1 27741
subst 27734 23156 27685 27739 27742
= 13662 13
refl 169
law 27745
subst 27744 168 13555 15461 27746
subst 27684 23155 27685 27743 27747
subst 27684 27685 27686 27732 27748
subst 27678 25 5 27683 27749
mp 170 27677 27750
intro 27751
mp 16444 2738 27752
intro 27753
gen 27754
mp 107 2738 27755
intro 27756
dne 27757
intro 27758
gen 27759
gen 27760
mp 176 27676 27761
intro 27762
spec 130 1 2738
+ 113 5
= 27765 18
= 15494 113
= 13521 112
imp 27767 27768
= 18951 8
= 18950 5
imp 27770 27771
all 27772
spec 40 113 2738
spec 27773 17 27774
spec 27769 5 27775
+ 13521 17
= 27777 1
+ 1 27690
+ 133 5
= 1 27780
= 27780 1
+ 15417 5
= 27783 1
+ 5 13559
spec 32 112 20980
+ 17 13521
= 27787 25
refl 20962
law 27789
subst 27788 113 13559 27461 27790
+ 15417 1
+ 17 128
= 27792 27793
spec 20646 112 20647
spec 27794 1 27795
subst 27784 20962 27785 27791 27796
subst 27784 27785 27779 27786 27797
= 27780 13
spec 4970 5 4971
refl 159
law 27801
subst 27799 135 27690 27800 27802
subst 27782 27701 27779 27798 27803
subst 27781 159 27779 27804 27802
+ 13559 5
+ 5 127
+ 27807 17
= 27808 1
+ 1 135
+ 5 133
= 27811 8
refl 27810
law 27813
subst 27812 135 27690 27800 27814
+ 27807 1
= 27816 15477
spec 22 112 20682
spec 27817 5 27818
subst 27809 27810 27779 27815 27819
= 27777 42
refl 27765
law 27822
subst 27821 113 13559 27461 27823
subst 27778 27806 27779 27820 27824
subst 27778 27779 159 27805 27825
subst 27778 159 18 2738 27826
mp 27766 27776 27827
mp 114 27764 27828
intro 27829
mp 132 2738 27830
intro 27831
gen 27832
mp 162 2738 27833
intro 27834
dne 27835
intro 27836
gen 27837
gen 27838
gen 27839
mp 167 27763 27840
intro 27841
= 11369 146
imp 27843 89
all 27844
imp 27845 89
= 25404 1563
imp 27847 89
all 27848
imp 27849 89
+ 355 6561
+ 1563 27851
= 27852 146
spec 27848 27851 2738
+ 10391 64
+ 9579 27855
= 27856 798
= 1 20540
refl 1037
law 27859
subst 27858 1037 127 2738 27860
subst 4714 127 1037 27861 12443
* 20540 5
+ 10391 27863
+ 9579 27864
* 20540 1
= 27865 27866
= 1 13521
refl 113
law 27869
subst 27868 113 17 2738 27870
subst 1387 17 113 27871 15963
= 27865 1
+ 355 1219
+ 10000 27874
+ 64 27875
* 1037 113
* 20540 13521
= 1 27878
= 27878 1
+ 5 252
* 27881 13559
+ 17 395
* 27883 27807
= 27884 1
+ 64 355
+ 10000 1219
+ 27886 27887
+ 1307 10391
+ 691 17819
+ 27889 27890
= 27891 1
+ 355 27887
+ 64 27893
+ 10391 27890
+ 1307 27895
= 27896 13458
+ 10391 10008
+ 691 10466
= 27898 27899
spec 23575 10000 23576
spec 27900 1219 27901
refl 27894
law 27903
subst 27897 27893 27875 27902 27904
+ 27889 1
+ 1307 10466
= 27906 27907
spec 21458 355 21459
spec 27908 27887 27909
subst 27892 27894 27876 27905 27910
* 5 13559
* 252 13559
+ 27912 27913
* 17 27807
* 395 27807
+ 27915 27916
= 27917 1
+ 27886 27913
+ 27889 27916
= 27920 27906
= 27916 1
+ 9851 1563
+ 9618 9579
= 27924 1
+ 10000 1563
+ 691 9579
= 27927 10008
spec 10055 112 10056
refl 27926
law 27930
subst 27928 1563 1219 27929 27931
+ 1 9579
= 27924 27933
refl 27923
law 27935
subst 27934 9851 10000 10057 27936
subst 27925 27926 27887 27932 27937
spec 10460 112 10461
subst 27922 27923 27887 27938 27939
refl 27919
law 27941
subst 27921 27913 27887 27940 27942
+ 1 27916
= 27917 27944
= 27915 1
+ 59 355
+ 69 10391
= 27948 10392
refl 27947
law 27950
subst 27949 59 64 22652 27951
spec 20749 1 20750
spec 72 112 27953
subst 27946 27947 27886 27952 27954
refl 27914
law 27956
subst 27945 27912 27886 27955 27957
subst 27918 27919 27888 27943 27958
* 27883 1
+ 70 10053
= 27960 27961
* 135 1
+ 882 59
= 27963 27964
all 27965
spec 80 5 2738
spec 27966 252 27967
spec 27962 13559 27968
subst 27885 27914 27888 27959 27969
subst 27885 27888 27876 27911 27970
* 27881 113
* 27883 13521
= 27973 27960
refl 27972
law 27975
subst 27974 113 13559 27461 27976
* 1 13521
= 27878 27978
spec 10225 5 10226
refl 27877
law 27981
subst 27979 1037 27881 27980 27982
subst 27880 27972 27882 27977 27983
subst 27880 27882 27876 27971 27984
subst 27879 27877 27876 27985 27982
+ 10000 355
+ 64 27987
+ 1219 27988
+ 691 10391
+ 1307 27990
+ 17819 27991
= 27992 1
+ 1219 27987
+ 64 27994
+ 17819 27990
+ 1307 27996
= 27997 13458
= 27996 1
+ 1219 355
+ 10000 28000
+ 17819 10391
+ 691 28002
= 28003 10008
+ 17819 1
+ 1 17819
= 28005 28006
spec 15 1219 2738
spec 28007 355 28008
refl 28001
law 28010
subst 28004 28000 27874 28009 28011
+ 17819 10008
+ 691 28005
= 28013 28014
+ 17846 8
+ 17846 1
+ 5 28017
= 28016 28018
all 28019
spec 34 1219 2738
spec 28020 10000 28021
spec 28015 355 28022
subst 27999 28001 27875 28012 28023
refl 27995
law 28025
subst 27998 27994 27875 28024 28026
+ 17819 13458
+ 1307 28005
= 28028 28029
spec 28020 64 28021
spec 28030 27987 28031
subst 27993 27995 27876 28027 28032
* 1037 1
+ 355 28034
+ 1219 28035
+ 17819 27864
= 28037 28005
= 27864 1
+ 64 10000
+ 355 28040
+ 1307 691
+ 10391 28042
= 28043 1
+ 355 10000
+ 64 28045
+ 10391 691
+ 1307 28047
= 28048 13458
spec 23414 10000 23415
refl 28046
law 28051
subst 28049 28045 27987 28050 28052
+ 10391 13458
= 28054 27907
spec 23575 64 23576
spec 28055 10000 28056
subst 28044 28046 27988 28053 28057
= 27864 10466
= 27863 1
* 27881 1
* 27883 5
= 28062 1
+ 59 9851
+ 69 9618
= 28065 1
+ 64 9851
+ 1307 9618
= 28068 13458
refl 28067
law 28070
subst 28069 9851 10000 10057 28071
= 28065 10239
refl 28064
law 28074
subst 28073 59 64 22652 28075
subst 28066 28067 28040 28072 28076
spec 27962 1 27968
subst 28063 28064 28040 28077 28078
= 27863 64
refl 28034
law 28081
subst 28080 1037 27881 27980 28082
subst 28060 28061 28040 28079 28083
refl 28035
law 28085
subst 28059 28034 28040 28084 28086
subst 28039 28041 27988 28058 28087
refl 28036
law 28089
subst 28038 28035 27988 28088 28090
+ 1 27864
= 27865 28092
+ 1563 28035
refl 28094
law 28095
subst 28093 1563 1219 27929 28096
subst 27873 28036 27989 28091 28097
subst 27873 27989 27876 28033 28098
subst 27873 27876 27877 27986 28099
subst 27867 113 17 27872 28100
subst 27857 1037 127 27862 28101
mp 27853 27854 28102
intro 28103
mp 27850 2738 28104
intro 28105
gen 28106
mp 116 2738 28107
intro 28108
dne 28109
mp 27846 2738 28110
intro 28111
gen 28112
mp 131 2738 28113
intro 28114
dne 28115
intro 28116
intro 28117
gen 28118
gen 28119
gen 28120
gen 28121
mp 158 27842 28122
intro 28123
+ 13631 1
= 28125 133
imp 28126 89
all 28127
imp 28128 89
+ 1566 1
= 28130 13631
imp 28131 89
all 28132
imp 28133 89
+ 13631 8
= 28135 133
spec 28132 8 2738
+ 1566 18
= 28138 13559
+ 20540 1
= 28138 28140
= 28138 1
+ 5 15468
+ 1 28143
+ 1037 113
+ 20540 13521
= 1 28146
= 28146 1
+ 27881 13559
+ 27883 27807
= 28150 1
+ 1 15468
+ 5 28152
spec 32 15468 20980
+ 252 13559
+ 5 28155
+ 395 27807
+ 17 28157
= 28158 25
= 28157 1
+ 1 13631
+ 5 1566
= 28162 8
spec 10225 112 10226
refl 28161
law 28165
subst 28163 13631 15468 28164 28166
+ 309 8
+ 5 10298
= 28168 28169
all 28170
spec 34 252 2738
spec 28171 1 28172
spec 15440 112 28173
subst 28160 28161 28152 28167 28174
refl 28156
law 28176
subst 28159 28155 28152 28175 28177
+ 27883 1
+ 17 10223
= 28179 28180
spec 20646 252 20647
spec 28181 13559 28182
subst 28151 28156 28153 28178 28183
subst 28151 28153 28144 28154 28184
+ 27881 113
+ 27883 13521
= 28187 28179
refl 28186
law 28189
subst 28188 113 13559 27461 28190
+ 1 13521
= 28146 28192
refl 28145
law 28194
subst 28193 1037 27881 27980 28195
subst 28148 28186 28149 28191 28196
subst 28148 28149 28144 28185 28197
subst 28147 28145 28144 28198 28195
+ 15468 13
+ 127 395
+ 28201 20691
= 28202 1
+ 1 27881
+ 112 28204
+ 5 27883
+ 127 28206
= 28207 1
+ 112 27881
+ 1 28209
+ 127 27883
+ 5 28211
= 28212 8
+ 127 25
= 28214 27793
spec 21120 5 21121
spec 28215 252 28216
refl 28210
law 28218
subst 28213 28209 28143 28217 28219
spec 15478 27881 21128
subst 28208 28210 28144 28220 28221
+ 252 13
+ 112 28223
+ 395 20691
+ 127 28225
= 28226 128
= 28225 1
+ 1 1037
+ 5 20540
= 28230 8
refl 28229
law 28232
subst 28231 1037 27881 27980 28233
spec 15440 5 28173
subst 28228 28229 28204 28234 28235
refl 28224
law 28237
subst 28227 28223 28204 28236 28238
+ 28201 1
+ 127 10223
= 28240 28241
+ 1037 1
= 28243 21117
all 28244
spec 23 112 2738
spec 28245 252 28246
spec 28242 13 28247
subst 28203 28224 28205 28239 28248
subst 28203 28205 28144 28222 28249
+ 15468 8
+ 28201 18
= 28252 28240
refl 28251
law 28254
subst 28253 8 13 20923 28255
+ 1 18
= 28138 28257
refl 28135
law 28259
subst 28258 13631 15468 28164 28260
subst 28142 28251 28200 28256 28261
subst 28142 28200 28144 28250 28262
subst 28142 28144 28145 28199 28263
subst 28141 113 17 27872 28264
subst 28139 1037 127 27862 28265
mp 28136 28137 28266
intro 28267
mp 28134 2738 28268
intro 28269
gen 28270
mp 116 2738 28271
intro 28272
dne 28273
mp 28129 2738 28274
intro 28275
gen 28276
mp 131 2738 28277
intro 28278
dne 28279
intro 28280
intro 28281
gen 28282
gen 28283
gen 28284
gen 28285
mp 145 28124 28286
intro 28287
= 15476 17
spec 16434 8 2738
+ 252 18
= 28291 1
= 28291 13
= 1 18950
subst 28294 13521 112 2738 19080
subst 4699 112 13521 28295 5143
+ 1 27807
+ 18950 5
= 1 28298
= 28298 1
+ 19244 5
= 28301 1
+ 5 4969
spec 32 127 20980
+ 17 1037
= 28305 25
spec 15429 1 15430
refl 15477
law 28308
subst 28306 128 4969 28307 28309
+ 19244 1
+ 17 1661
= 28311 28312
spec 20646 127 20647
spec 28313 1 28314
subst 28302 15477 28303 28310 28315
subst 28302 28303 28297 28304 28316
= 28298 13
spec 15429 5 15430
refl 15494
law 28320
subst 28318 13521 27807 28319 28321
subst 28300 27816 28297 28317 28322
subst 28299 15494 28297 28323 28321
+ 127 13
+ 252 20691
= 28326 1
+ 5 18950
= 28328 8
refl 28192
law 28330
subst 28329 13521 27807 28319 28331
spec 15441 1 15442
spec 21119 5 28333
subst 28327 28192 28297 28332 28334
= 28291 1661
refl 15476
law 28337
subst 28336 8 13 20923 28338
subst 28292 28325 28297 28335 28339
subst 28292 28297 15494 28324 28340
subst 28293 13521 112 28296 28341
subst 28292 113 17 27872 28342
mp 28289 28290 28343
intro 28344
mp 16436 2738 28345
intro 28346
gen 28347
mp 116 2738 28348
intro 28349
dne 28350
mp 12983 2738 28351
intro 28352
gen 28353
mp 116 2738 28354
intro 28355
dne 28356
intro 28357
intro 28358
gen 28359
gen 28360
gen 28361
mp 126 28288 28362
intro 28363
= 10031 1
spec 106 0 2738
= 10033 1
subst 28367 5 1 2738 10037
mp 28365 28366 28368
intro 28369
intro 28370
gen 28371
gen 28372
mp 111 28364 28373
intro 28374
= 10261 193
spec 100 51 2738
= 1 6
subst 28378 193 304 10279 27608
subst 10265 304 193 28379 10263
mp 28376 28377 28380
intro 28381
gen 28382
mp 103 28375 28383
intro 28384
spec 95 1 2738
mp 3 28386 13872
intro 28387
gen 28388
mp 98 28385 28389
intro 28390
= 5887 1
spec 90 0 2738
mp 28392 28393 10269
intro 28394
gen 28395
mp 93 28391 28396
intro 28397
* 69 193
* 5 193
* 17 28400
= 28399 28401
imp 84 28402
all 28403
* 59 0
* 5 16228
= 28405 28406
ind 84
* 69 0
= 28409 1
= 6603 70
= 1 6599
mul0 1
law 28413
refl 16228
law 28415
subst 28412 16228 0 28414 28416
refl 6599
law 28418
subst 28411 0 16228 28417 28419
= 1 6603
subst 28421 6599 0 6611 28419
subst 2723 6599 28406 28420 28422
mul0 59
law 28424
subst 28410 0 28406 28423 28425
mp 28407 28408 28426
* 934 6
= 28428 1
+ 82 69
* 934 5
+ 28431 934
= 28432 1
+ 83 69
+ 23825 934
= 28435 1
+ 59 5
* 17 28437
+ 69 17
* 112 28439
= 28440 882
= 1 1803
mulS 5 1
law 28443
refl 28400
law 28445
subst 28442 28400 28437 28444 28446
refl 28438
law 28448
subst 28441 28437 28400 28447 28449
= 1 28440
* 112 1343
+ 23825 882
= 28452 28453
spec 11853 59 11854
spec 28454 5 28455
subst 28451 28438 28434 28456 28449
subst 28436 28438 28401 28450 28457
= 28432 13570
refl 28430
law 28460
subst 28459 82 83 2738 28461
subst 28433 28434 28401 28458 28462
mulS 69 1
law 28464
subst 28429 28430 28401 28463 28465
intro 28466
gen 28467
mp 28404 28427 28468
gen 28469
gen 28470
mp 87 28398 28471
intro 28472
* 13528 5
= 28474 1
* 1 18
* 5 13528
= 28477 1
+ 10680 64
+ 355 1307
= 28480 1
+ 70 64
+ 148 1307
= 28483 1813
spec 66 1 2738
spec 65 5 28485
refl 28482
law 28487
subst 28484 64 59 28486 28488
= 28480 13448
spec 65 17 28485
refl 28479
law 28492
subst 28490 10680 70 28491 28493
subst 28481 28482 77 28489 28494
* 5 113
+ 355 59
= 28496 28497
spec 73 17 20785
spec 28498 5 28499
subst 28478 28479 77 28495 28500
* 13528 1
* 1 13528
= 28502 28503
spec 66 18 2738
spec 28504 1 28505
subst 28475 28476 77 28501 28506
gen 28507
gen 28508
gen 28509
mp 81 28473 28510
intro 28511
* 17 27632
* 17 193
+ 69 28514
= 28513 28515
imp 72 28516
all 28517
* 5 5887
+ 59 6599
= 28519 28520
ind 72
* 17 10031
= 28523 1
= 69 1
+ 59 0
+ 69 0
= 28527 1343
refl 28526
law 28529
subst 28528 0 6599 28422 28530
= 1 28527
add0 59
law 28533
subst 28532 28526 59 28534 28530
subst 28525 28526 28520 28531 28535
= 28523 70
refl 28519
law 28538
subst 28537 5887 1 10269 28539
subst 28524 59 28520 28536 28540
mp 28521 28522 28541
* 112 27644
= 28543 1
* 17 9
s 18
* 112 28546
= 28547 1
+ 68 17
* 112 18
+ 28550 112
= 28551 1
+ 71 17
+ 934 148
+ 28554 112
= 28555 1
+ 70 17
+ 69 28557
+ 148 112
+ 934 28559
= 28560 1361
* 112 6
= 1 28562
mulS 17 1
law 28564
refl 28514
law 28566
subst 28563 28514 28557 28565 28567
refl 28558
law 28569
subst 28561 28557 28514 28568 28570
+ 28554 1
+ 934 1813
= 28572 28573
+ 11355 1
+ 1429 8
= 28575 28576
all 28577
spec 23 69 2738
spec 28578 70 28579
spec 28574 17 28580
subst 28556 28558 28515 28571 28581
= 28551 13559
refl 28549
law 28584
subst 28583 68 71 2738 28585
subst 28552 28553 28515 28582 28586
mulS 17 8
law 28588
subst 28548 28549 28515 28587 28589
= 28543 882
addS 5 1
law 28592
refl 28513
law 28594
subst 28591 27632 9 28593 28595
subst 28544 28545 28515 28590 28596
intro 28597
gen 28598
mp 28518 28542 28599
gen 28600
gen 28601
mp 75 28512 28602
intro 28603
= 28400 26040
imp 65 28605
all 28606
= 16228 48
ind 65
= 6599 1
= 1 13874
spec 49 1 2738
refl 48
law 28613
subst 28611 48 0 28612 28614
subst 28610 0 48 28615 28414
mp 28608 28609 28616
= 1803 1
= 28439 1
+ 64 5
* 6 17
= 1 28621
spec 62 1 2738
spec 61 5 28623
refl 26040
law 28625
subst 28622 26040 28620 28624 28626
= 28439 42
refl 28437
law 28629
subst 28628 59 64 2738 28630
subst 28619 28620 26040 28627 28631
subst 28618 28437 26040 28632 28444
intro 28633
gen 28634
mp 28607 28617 28635
gen 28636
mp 67 28604 28637
intro 28638
* 6 193
+ 28400 193
= 28640 28641
imp 61 28642
all 28643
+ 16228 0
= 26175 28645
ind 61
= 26179 1
= 1 6600
add0 16228
law 28650
refl 28645
law 28652
subst 28649 28645 16228 28651 28653
subst 2723 16228 28645 28654 28417
subst 28648 0 28645 28655 26183
mp 28646 28647 28656
* 168 6
= 28658 1
+ 16457 168
= 28660 1
+ 60 6
+ 69 5
+ 28663 168
= 28664 1
+ 60 5
s 28666
+ 28663 17
s 28668
= 28669 1
+ 28437 1
s 28671
+ 28439 5
s 28673
= 28674 1
+ 28437 193
+ 28439 6
= 28677 27634
refl 28676
law 28679
subst 28678 28437 28400 28447 28680
= 1 28677
addS 28437 1
law 28683
subst 28682 28676 28672 28684 28680
subst 28675 28676 28641 28681 28685
= 28669 193
+ 28663 1
+ 1343 5
= 28688 28689
+ 1020 1
+ 1361 5
= 28691 28692
all 28693
spec 29 59 2738
spec 28694 1 28695
spec 28690 5 28696
refl 28667
law 28698
subst 28687 28666 28671 28697 28699
subst 28670 28672 28641 28686 28700
addS 60 5
law 28702
subst 28665 28667 28641 28701 28703
= 28660 10051
subst 28705 58 60 2738 26301
subst 28661 28662 28641 28704 28706
mulS 6 1
law 28708
subst 28659 26299 28641 28707 28709
intro 28710
gen 28711
mp 28644 28657 28712
gen 28713
mp 63 28639 28714
intro 28715
* 51 193
= 28717 193
imp 56 28718
all 28719
* 51 0
= 28721 0
ind 56
mul0 51
law 28724
mp 28722 28723 28725
* 51 6
= 28727 1
+ 55 51
+ 218 51
= 28730 1
+ 55 0
s 28732
+ 218 0
s 28734
= 28735 1
subst 25174 55 1 2738 25176
= 28735 193
add0 55
law 28739
refl 28733
law 28741
subst 28738 28732 55 28740 28742
subst 28736 25167 193 28737 28743
addS 55 0
law 28745
subst 28731 28733 193 28744 28746
mulS 51 1
law 28748
subst 28728 28729 193 28747 28749
intro 28750
gen 28751
mp 28720 28726 28752
mp 57 28716 28753
intro 28754
= 20733 1
+ 16228 1
+ 6599 5
= 28758 1
= 28758 13
refl 28757
law 28761
subst 28760 16228 0 28414 28762
subst 28759 2 1 13872 28763
mulS 1 0
law 28765
subst 28756 28757 1 28764 28766
gen 28767
mp 54 28755 28768
intro 28769
* 0 193
= 28771 0
imp 49 28772
all 28773
* 0 0
= 28775 0
ind 49
mul0 0
law 28778
mp 28776 28777 28779
* 0 6
= 28781 1
+ 48 0
+ 13874 0
= 28784 1
add0 48
law 28786
subst 28785 48 0 2738 28787
mulS 0 1
law 28789
subst 28782 28783 0 28788 28790
intro 28791
gen 28792
mp 28774 28780 28793
mp 50 28770 28794
intro 28795
= 113 25
imp 28797 4698
= 128 8
imp 28799 3095
all 28800
spec 40 17 2738
spec 28801 5 28802
spec 28798 1 28803
= 135 1
= 27690 1
spec 14 5 10262
subst 28806 13 8 28807 2738
subst 28805 42 8 28808 27726
mp 36 28804 28809
intro 28810
gen 28811
gen 28812
gen 28813
mp 47 28796 28814
intro 28815
+ 17 193
= 28817 27632
imp 28818 37
imp 38 28819
all 28820
= 10031 5887
imp 28822 104
ind 38
subst 28367 5887 1 10269 2738
subst 1446 10031 1 28825 27649
intro 28826
mp 28823 28824 28827
= 27686 9
inj 25 8
law 28830
+ 112 6
= 28832 1
subst 28833 27632 9 28593 2738
= 1 28832
addS 17 1
law 28836
refl 28817
law 28838
subst 28835 28817 27686 28837 28839
subst 27688 28817 9 28834 28840
mp 28829 28831 28841
mp 36 2738 28842
intro 28843
intro 28844
gen 28845
mp 28821 28828 28846
gen 28847
gen 28848
mp 41 28816 28849
intro 28850
+ 112 18
= 28852 1
+ 13528 5
= 28854 1
+ 20691 1
+ 17 112
+ 28857 1
= 28858 21378
spec 20646 17 20647
spec 28859 1 28860
= 28854 13
spec 13560 5 13561
refl 19
law 28864
subst 28862 18 20691 28863 28865
subst 28855 28856 31 28861 28866
= 1 28854
+ 13528 1
= 28869 21377
spec 15496 5 15497
spec 28870 1 28871
subst 28868 19 20 28872 28865
subst 28853 19 31 28867 28873
gen 28874
gen 28875
gen 28876
mp 35 28851 28877
intro 28878
+ 17 13
+ 135 17
= 1 28881
spec 15496 1 15497
spec 20645 5 28883
refl 26
law 28885
subst 28882 26 28880 28884 28886
= 28852 113
refl 20
law 28889
subst 28888 8 13 20923 28890
subst 28853 28880 26 28887 28891
subst 28855 20 26 28892 28872
gen 28893
gen 28894
gen 28895
mp 30 28879 28896
intro 28897
+ 18 193
+ 17 27632
= 28899 28900
imp 21 28901
all 28902
+ 8 0
+ 5 5887
= 28904 28905
ind 21
+ 18 0
= 28908 1
= 18 25
= 1 10031
refl 5887
law 28912
subst 28911 5887 1 10269 28913
refl 8
law 28915
subst 28910 1 5887 28914 28916
add0 8
law 28918
subst 28909 8 28905 28917 28919
mp 28906 28907 28920
+ 13528 6
= 28922 1
s 19
s 28854
= 28925 1
s 20
s 28852
= 28928 1
+ 17 9
+ 112 28546
= 28931 113
= 1 27644
subst 28933 27632 9 28593 27660
refl 28930
law 28935
subst 28932 9 27632 28934 28936
= 1 28931
addS 17 8
law 28939
subst 28938 28930 28927 28940 28936
subst 28929 28930 28900 28937 28941
= 28925 193
refl 28924
law 28944
subst 28943 19 20 2738 28945
subst 28926 28927 28900 28942 28946
addS 18 1
law 28948
subst 28923 28924 28900 28947 28949
intro 28950
gen 28951
mp 28903 28921 28952
gen 28953
gen 28954
mp 24 28898 28955
intro 28956
= 27632 23139
imp 14 28958
all 28959
= 5887 2
ind 14
+ 0 5
= 1 28963
refl 2
law 28965
subst 28964 2 1 13872 28966
subst 28365 1 2 28967 10269
mp 28961 28962 28968
= 28546 1
s 13
= 1 23142
spec 11 1 2738
spec 10 5 28973
subst 28972 23139 28971 28974 23172
= 28546 193
refl 9
law 28977
subst 28976 8 13 2738 28978
subst 28970 28971 23139 28975 28979
subst 27645 9 23139 28980 28593
intro 28981
gen 28982
mp 28960 28969 28983
gen 28984
mp 16 28957 28985
intro 28986
+ 6 193
s 27632
= 28988 28989
imp 10 28990
all 28991
+ 193 0
= 28993 10266
ind 10
+ 6 0
= 28996 1
subst 27586 1 5887 28914 27608
add0 193
law 28999
subst 28997 193 10266 28998 29000
mp 28994 28995 29001
+ 168 6
= 29003 1
s 7
s 23145
= 29006 1
s 9
s 28546
= 29009 193
refl 29008
law 29011
subst 29010 9 27632 28934 29012
= 29006 193
refl 29005
law 29015
subst 29014 7 9 2738 29016
subst 29007 29008 28989 29013 29017
addS 6 1
law 29019
subst 29004 29005 28989 29018 29020
intro 29021
gen 29022
mp 28992 29002 29023
gen 29024
mp 12 28987 29025
intro 29026
+ 0 193
= 29028 193
imp 3 29029
all 29030
= 6606 0
ind 3
mp 29032 29033 6608
+ 0 6
= 29035 1
s 2
s 28963
= 29038 193
refl 29037
law 29040
subst 29039 2 1 2738 29041
addS 0 1
law 29043
subst 29036 29037 193 29042 29044
intro 29045
gen 29046
mp 29031 29034 29047
mp 4 29027 29048"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n8) + n14) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n9 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n9) + n14) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n10 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n10) + n14) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((n8 = 0) → (n13 = (n1 * n12))) → (((((n9 = 0) → (n13 = (n2 * n11))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = n0))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = n1))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = n2))))) → ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((((n2 = 0) → (n5 = 0)) → (((n2 = (Nat.succ 0)) → (n5 = n4)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n8) + n14) = n4))))) → ((((n7 = 0) → (n9 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n9) + n14) = 0))))) → ((((n7 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n10) + n14) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10))))) → (((n8 = 0) → (n13 = (n1 * n12))) ∧ (((n9 = 0) → (n13 = (n2 * n11))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = n0))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = n1))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = n2))))) ∧ (((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = n3))))))))))))))))))))))))) → (((n2 = 0) → (n5 = 0)) ∧ ((n2 = (Nat.succ 0)) → (n5 = n4)))))))))) :=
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
