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
z
s 1
s 2
= 0 3
bot
imp 4 5
v n3
v n0
+ 7 8
v n1
= 9 10
imp 11 5
all 12
imp 13 5
+ 0 8
= 15 7
imp 16 5
all 17
imp 18 5
+ 10 8
= 20 0
imp 19 21
= 9 0
imp 23 5
all 24
imp 25 5
= 8 1
imp 26 27
imp 28 5
imp 22 29
imp 30 5
v n4
+ 32 8
= 33 10
imp 34 5
all 35
imp 36 5
imp 31 37
all 38
s 0
+ 40 8
s 3
* 42 7
= 41 43
imp 44 5
all 45
imp 46 5
s 32
+ 48 8
= 49 7
imp 50 5
all 51
imp 52 5
= 10 1
imp 53 54
= 9 32
imp 56 5
all 57
imp 58 5
v n6
+ 60 7
v n7
= 61 62
+ 3 8
* 2 10
s 65
= 64 66
imp 67 5
all 68
imp 69 5
* 8 66
+ 71 2
= 0 72
imp 73 5
all 74
imp 75 5
imp 76 5
imp 70 77
imp 78 5
v n12
= 41 80
imp 81 5
all 82
imp 83 5
s 10
+ 85 8
* 40 7
s 87
= 86 88
imp 89 5
all 90
imp 91 5
* 8 88
+ 93 10
= 32 94
imp 95 5
all 96
imp 97 5
imp 98 5
imp 92 99
imp 100 5
* 40 10
s 102
+ 103 8
s 40
* 105 7
s 106
= 104 107
imp 108 5
all 109
imp 110 5
* 8 107
+ 112 102
= 32 113
imp 114 5
all 115
imp 116 5
imp 117 5
imp 111 118
imp 119 5
imp 101 120
imp 84 121
all 122
all 123
v n5
s 125
+ 126 8
v n10
s 128
* 129 10
s 130
= 127 131
imp 132 5
all 133
imp 134 5
* 8 131
+ 136 125
= 0 137
imp 138 5
all 139
imp 140 5
imp 141 5
imp 135 142
imp 143 5
imp 144 5
imp 124 145
imp 146 5
imp 147 5
imp 79 148
imp 149 5
imp 150 5
all 151
imp 152 5
imp 153 5
all 154
imp 155 5
v n11
= 41 157
imp 158 5
all 159
imp 160 5
imp 161 121
all 162
all 163
v n9
s 165
* 166 10
s 167
= 49 168
imp 169 5
all 170
imp 171 5
* 8 168
+ 173 32
= 0 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 164 182
imp 183 5
imp 184 5
imp 79 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
v n8
= 41 194
imp 195 5
all 196
imp 197 5
imp 198 121
all 199
all 200
s 7
+ 202 8
s 60
* 204 10
s 205
= 203 206
imp 207 5
all 208
imp 209 5
* 8 206
+ 211 7
= 0 212
imp 213 5
all 214
imp 215 5
imp 216 5
imp 210 217
imp 218 5
imp 219 5
imp 201 220
imp 221 5
imp 222 5
imp 79 223
imp 224 5
imp 225 5
all 226
imp 227 5
imp 228 5
all 229
imp 230 5
* 10 8
* 232 125
= 233 0
imp 234 5
imp 231 235
imp 236 5
imp 237 5
imp 193 238
imp 239 5
imp 240 5
imp 156 241
imp 242 5
imp 243 5
imp 63 244
imp 245 5
imp 246 5
all 247
imp 248 5
imp 249 5
all 250
imp 251 5
imp 252 5
all 253
imp 254 5
imp 255 5
all 256
imp 257 5
imp 59 258
imp 259 5
imp 55 260
imp 261 5
= 64 125
imp 263 5
all 264
imp 265 5
= 232 60
imp 267 5
all 268
imp 269 5
= 8 2
imp 271 5
= 8 125
imp 272 273
imp 270 274
all 275
imp 276 5
imp 266 277
imp 278 5
+ 60 8
= 280 2
imp 281 5
all 282
imp 283 5
imp 284 54
= 0 1
imp 286 54
= 41 62
imp 288 5
all 289
imp 290 5
* 10 157
s 292
+ 293 8
= 294 107
imp 295 5
all 296
imp 297 5
+ 112 292
= 32 299
imp 300 5
all 301
imp 302 5
imp 303 5
imp 298 304
imp 305 5
imp 101 306
imp 291 307
all 308
all 309
* 126 10
s 311
= 203 312
imp 313 5
all 314
imp 315 5
* 8 312
+ 317 7
= 0 318
imp 319 5
all 320
imp 321 5
imp 322 5
imp 316 323
imp 324 5
imp 325 5
imp 310 326
imp 327 5
imp 328 5
imp 79 329
imp 330 5
imp 331 5
all 332
imp 333 5
imp 334 5
all 335
imp 336 5
* 8 10
= 338 7
imp 339 5
imp 337 340
imp 341 5
imp 342 5
all 343
imp 344 5
= 64 60
imp 346 5
all 347
imp 348 5
imp 286 5
* 60 8
= 351 10
imp 352 5
all 353
imp 354 5
imp 355 5
imp 350 356
imp 349 357
imp 358 5
imp 345 359
imp 360 5
imp 361 5
imp 287 362
imp 363 5
imp 364 5
imp 285 365
imp 366 5
imp 367 5
all 368
imp 369 5
imp 279 370
imp 279 5
imp 372 27
imp 373 5
imp 371 374
imp 375 5
imp 376 27
imp 262 377
all 378
all 379
imp 47 380
imp 39 381
imp 14 382
imp 6 383
all 384
all 385
all 386"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
= 247 5
imp 248 89
all 249
imp 250 89
= 59 17
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 5
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
imp 264 89
= 247 17
imp 266 89
all 267
imp 268 89
= 59 127
imp 270 89
all 271
imp 272 89
= 1 17
imp 257 274
imp 273 275
all 276
imp 277 89
imp 269 278
imp 279 89
= 128 51
imp 281 89
all 282
imp 283 89
= 5 0
imp 284 285
= 127 0
imp 287 285
* 51 5
s 289
= 247 290
imp 291 89
all 292
imp 293 89
* 1 290
+ 295 51
= 17 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 294 301
imp 302 89
v n7
= 184 304
imp 305 89
all 306
imp 307 89
* 183 127
s 309
= 7 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 5
= 142 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
v n8
* 5 324
s 325
+ 326 1
s 183
* 328 127
s 329
= 327 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 325
= 142 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 323 343
imp 308 344
all 345
all 346
s 127
+ 348 1
v n5
s 350
* 351 5
s 352
= 349 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 127
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
imp 347 367
imp 368 89
imp 369 89
imp 303 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
= 64 142
imp 379 89
imp 378 380
imp 381 89
imp 382 89
all 383
imp 384 89
= 247 127
imp 386 89
all 387
imp 388 89
imp 287 89
* 127 1
= 391 5
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 389 397
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 288 402
imp 403 89
imp 404 89
imp 286 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 280 410
imp 280 89
imp 412 206
imp 413 89
imp 411 414
imp 415 89
imp 416 206
all 417
imp 265 418
all 419
all 420
= 7 17
imp 422 89
all 423
imp 424 89
imp 215 425
all 426
all 427
= 0 0
imp 429 285
= 64 0
imp 431 89
imp 378 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 429 89
imp 438 396
imp 389 439
imp 440 89
imp 437 441
imp 442 89
imp 443 89
imp 430 444
imp 445 89
imp 446 89
imp 286 447
imp 448 89
imp 449 285
all 450
all 451
all 452
imp 449 89
all 454
imp 455 89
imp 456 206
all 457
all 458
imp 280 456
imp 460 414
imp 461 89
imp 462 206
all 463
all 464
= 349 17
imp 466 89
all 467
imp 468 89
imp 469 206
= 25 127
imp 471 89
all 472
imp 473 89
+ 350 127
v n6
= 475 476
v n11
= 184 478
imp 479 89
all 480
imp 481 89
* 183 5
s 483
+ 484 1
= 485 330
imp 486 89
all 487
imp 488 89
+ 335 483
= 142 490
imp 491 89
all 492
imp 493 89
imp 494 89
imp 489 495
imp 496 89
imp 323 497
imp 482 498
all 499
all 500
+ 351 1
v n9
s 503
* 504 5
s 505
= 502 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 350
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 501 520
imp 521 89
imp 522 89
imp 303 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
v n10
= 184 532
imp 533 89
all 534
imp 535 89
imp 536 498
all 537
all 538
s 142
+ 540 1
s 324
* 542 5
s 543
= 541 544
imp 545 89
all 546
imp 547 89
* 1 544
+ 549 142
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 548 555
imp 556 89
imp 557 89
imp 539 558
imp 559 89
imp 560 89
imp 303 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
= 184 324
imp 570 89
all 571
imp 572 89
imp 573 498
all 574
all 575
s 476
* 577 5
s 578
= 349 579
imp 580 89
all 581
imp 582 89
* 1 579
+ 584 127
= 17 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
imp 576 593
imp 594 89
imp 595 89
imp 303 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
* 59 142
= 605 17
imp 606 89
imp 604 607
imp 608 89
imp 609 89
imp 569 610
imp 611 89
imp 612 89
imp 531 613
imp 614 89
imp 615 89
imp 477 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 474 630
imp 631 89
imp 470 632
imp 633 89
imp 634 206
imp 469 635
all 636
all 637
all 638
all 635
imp 201 640
all 641
all 642
imp 474 216
imp 132 206
imp 645 89
imp 644 646
imp 647 89
imp 648 89
all 649
imp 650 89
all 651
all 652
= 184 0
imp 654 89
all 655
imp 656 89
imp 657 498
all 658
all 659
imp 303 89
imp 660 661
imp 662 89
imp 663 89
imp 303 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
+ 51 1
= 673 6
imp 674 89
all 675
imp 676 89
all 677
= 673 17
imp 679 89
all 680
imp 681 89
= 673 5
imp 683 89
all 684
imp 685 89
= 673 69
imp 687 89
all 688
imp 689 89
imp 686 690
imp 682 691
all 692
all 693
= 391 17
imp 695 89
all 696
imp 697 89
= 391 69
imp 699 89
all 700
imp 701 89
imp 698 702
all 703
all 704
all 705
imp 188 123
all 707
all 708
= 25 69
imp 710 89
all 711
imp 712 89
imp 686 713
all 714
all 715
= 8 127
imp 717 89
all 718
imp 719 89
imp 720 255
imp 686 721
all 722
imp 136 89
imp 723 724
imp 725 89
imp 726 89
imp 686 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
= 7 348
imp 735 89
all 736
imp 737 89
* 348 1
+ 739 5
= 740 17
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
imp 747 89
all 748
imp 749 89
all 750
all 751
* 310 1
+ 753 5
= 754 142
imp 755 89
all 756
imp 757 89
imp 758 89
imp 314 759
imp 760 89
imp 761 323
all 762
all 763
all 764
all 765
imp 323 89
all 767
imp 768 89
all 769
all 770
all 771
imp 686 212
all 773
* 5 5
* 5 775
s 776
= 58 777
imp 778 89
all 779
imp 780 89
imp 686 781
all 782
* 127 17
* 784 59
* 163 70
= 785 786
all 787
all 788
all 789
all 790
= 673 142
imp 792 89
all 793
imp 794 89
= 8 142
imp 796 89
all 797
imp 798 89
= 59 350
imp 800 89
all 801
imp 802 89
imp 799 803
imp 686 804
all 805
* 183 350
s 807
* 808 5
* 348 350
s 810
* 811 1
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 425 820
imp 474 821
imp 806 822
imp 795 823
all 824
all 825
all 826
all 827
s 70
* 5 829
+ 830 1
* 17 831
s 832
s 69
* 834 829
= 833 835
all 836
all 837
all 838
imp 219 273
imp 686 840
all 841
= 7 127
imp 843 89
all 844
imp 845 89
* 6 142
s 847
* 848 1
* 348 142
s 850
* 851 17
s 852
= 849 853
imp 854 89
all 855
imp 856 89
imp 846 857
all 858
imp 859 89
all 860
imp 861 89
imp 842 862
imp 682 863
all 864
all 865
s 739
+ 784 5
* 867 868
+ 17 869
* 1 868
+ 871 17
* 872 348
+ 873 5
= 870 874
all 875
all 876
all 877
all 878
= 184 851
imp 880 89
all 881
imp 882 89
* 1 851
+ 884 17
= 350 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
* 851 1
= 893 5
imp 894 89
all 895
imp 896 89
+ 350 5
= 898 885
imp 899 89
all 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 897 905
imp 892 906
all 907
all 908
all 909
all 910
all 911
= 673 127
imp 913 89
all 914
imp 915 89
= 59 142
imp 917 89
all 918
imp 919 89
imp 720 920
imp 686 921
all 922
= 5 885
imp 924 89
all 925
imp 926 89
imp 927 89
imp 883 928
imp 929 89
= 184 350
imp 931 89
all 932
imp 933 89
* 183 476
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 304 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 127 942
imp 950 89
all 951
imp 952 89
imp 953 89
imp 940 954
imp 955 89
imp 949 956
imp 934 957
all 958
all 959
imp 960 89
imp 930 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 720 966
imp 923 967
imp 916 968
all 969
all 970
all 971
all 972
imp 323 799
all 974
all 975
all 976
all 977
= 541 351
imp 979 89
all 980
imp 981 89
* 540 5
+ 983 127
= 984 350
* 540 1
+ 986 17
= 987 350
imp 988 219
imp 985 989
imp 982 990
all 991
all 992
all 993
all 994
all 995
all 996
= 184 348
imp 998 89
all 999
imp 1000 89
+ 739 17
= 1002 142
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
= 740 142
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 738 1014
imp 1015 89
imp 1016 119
imp 1009 1017
all 1018
all 1019
all 1020
all 1021
imp 323 761
all 1023
all 1024
all 1025
all 1026
= 7 851
imp 1028 89
all 1029
imp 1030 89
+ 884 5
= 350 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 119
imp 892 1040
all 1041
all 1042
all 1043
all 1044
all 1045
= 143 5
imp 1047 89
all 1048
imp 1049 89
* 183 142
s 1051
= 7 1052
imp 1053 89
all 1054
imp 1055 89
* 1 1052
+ 1057 5
= 127 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
imp 949 1065
imp 934 1066
all 1067
all 1068
imp 1069 89
all 1070
imp 1071 89
imp 1050 1072
imp 723 1073
imp 686 1074
all 1075
all 1076
all 1077
all 1078
s 983
= 349 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 127
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
= 184 476
imp 1094 89
all 1095
imp 1096 89
* 183 304
s 1098
= 7 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 5
= 324 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 323
imp 1097 1113
all 1114
all 1115
imp 1116 89
imp 1093 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
all 1125
all 1126
all 1127
all 1128
* 183 324
s 1130
= 7 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 5
= 503 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 949
imp 934 1145
all 1146
all 1147
= 184 127
imp 1149 89
all 1150
imp 1151 89
= 350 1058
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1056 1157
imp 1158 89
imp 1159 949
imp 1152 1160
imp 1148 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
imp 1097 498
all 1170
all 1171
imp 1093 89
imp 1172 1173
imp 1174 89
imp 1175 89
imp 303 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 184 577
imp 1185 89
all 1186
imp 1187 89
imp 1188 498
all 1189
all 1190
* 540 127
s 1192
+ 1193 1
s 540
* 1195 5
s 1196
= 1194 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 1192
= 17 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 89
imp 1191 1211
imp 1212 89
imp 1213 89
imp 303 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1184 1222
all 1223
all 1224
imp 1184 89
all 1226
imp 1227 89
all 1228
* 5 350
s 1230
+ 1231 1
= 1232 330
imp 1233 89
all 1234
imp 1235 89
+ 335 1230
= 142 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 323 1244
imp 657 1245
all 1246
all 1247
imp 1248 661
imp 1249 89
imp 1250 89
imp 303 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
all 1259
= 541 127
imp 1261 89
all 1262
imp 1263 89
s 161
+ 1265 1
= 1266 163
imp 1267 89
all 1268
imp 1269 89
imp 123 1270
imp 682 1271
imp 1264 1272
all 1273
all 1274
all 1275
all 1276
* 5 304
s 1278
+ 1279 1
= 1280 330
imp 1281 89
all 1282
imp 1283 89
+ 335 1278
= 142 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 323 1292
imp 1097 1293
all 1294
all 1295
imp 1296 1173
imp 1297 89
imp 1298 89
imp 303 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1188 1293
all 1308
all 1309
* 127 350
s 1311
+ 1312 1
= 1313 1197
imp 1314 89
all 1315
imp 1316 89
+ 1202 1311
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
imp 1325 89
imp 1310 1326
imp 1327 89
imp 1328 89
imp 303 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1307 1337
all 1338
all 1339
all 1340
= 143 51
imp 1342 89
all 1343
imp 1344 89
imp 1345 285
= 17 0
imp 1347 285
* 5 503
s 1349
+ 1350 1
= 1351 330
imp 1352 89
all 1353
imp 1354 89
+ 335 1349
= 142 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 323 1363
imp 308 1364
all 1365
all 1366
imp 1367 367
imp 1368 89
imp 1369 89
imp 303 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 64 127
imp 1379 89
imp 1378 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
= 247 142
imp 1386 89
all 1387
imp 1388 89
imp 1347 89
* 142 1
= 1391 5
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1389 1397
imp 1398 89
imp 1385 1399
imp 1400 89
imp 1401 89
imp 1348 1402
imp 1403 89
imp 1404 89
imp 1346 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
all 1414
imp 416 89
all 1416
imp 1417 89
all 1418
all 1419
imp 231 89
all 1421
imp 1422 89
imp 1423 206
all 1424
+ 69 1
= 1426 127
imp 1427 89
imp 846 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 686 1436
all 1437
all 1438
= 7 142
imp 1440 89
all 1441
imp 1442 89
+ 784 1
= 1444 142
imp 1445 89
imp 1443 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 916 1451
imp 1452 89
imp 1348 1453
imp 1454 89
imp 1430 1455
all 1456
all 1457
all 1458
all 1459
imp 285 206
imp 682 1433
imp 1462 89
imp 1461 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 1 127
imp 257 1471
imp 920 1472
all 1473
imp 1474 89
imp 389 1475
imp 1476 89
imp 1345 1347
imp 285 1347
imp 573 1364
all 1480
all 1481
imp 1482 593
imp 1483 89
imp 1484 89
imp 303 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 64 17
imp 1494 89
imp 1493 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 285 89
imp 1501 1396
imp 1389 1502
imp 1503 89
imp 1500 1504
imp 1505 89
imp 1506 89
imp 1479 1507
imp 1508 89
imp 1509 89
imp 1478 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1477 1515
imp 1477 89
imp 1517 285
imp 1518 89
imp 1516 1519
imp 1520 89
imp 1521 89
imp 604 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
all 1530
all 1531
imp 1347 1471
+ 391 5
= 1534 142
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 846 1539
imp 1540 89
imp 916 1541
imp 1542 89
imp 1533 1543
imp 1544 89
imp 1430 1545
all 1546
all 1547
all 1548
all 1549
imp 285 274
+ 70 5
= 1552 127
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 425 1557
imp 1558 89
imp 682 1559
imp 1560 89
imp 1551 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
all 1566
all 1567
imp 1307 89
all 1569
imp 1570 89
all 1571
all 1572
= 70 5
imp 1574 89
all 1575
imp 1576 89
imp 1577 395
imp 698 1578
all 1579
all 1580
all 1581
* 5 476
s 1583
+ 1584 1
= 1585 330
imp 1586 89
all 1587
imp 1588 89
+ 335 1583
= 142 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 323 1597
imp 657 1598
all 1599
all 1600
= 349 290
imp 1602 89
all 1603
imp 1604 89
+ 295 127
= 17 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1612 89
imp 1613 89
imp 1601 1614
imp 1615 89
imp 1616 89
imp 303 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 256
all 1626
all 1627
= 349 1197
imp 1629 89
all 1630
imp 1631 89
+ 1202 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1310 1641
imp 1642 89
imp 1643 89
imp 303 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
* 1 127
= 5 1653
imp 1654 89
imp 378 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1652 1660
all 1661
all 1662
all 1663
= 541 353
imp 1665 89
all 1666
imp 1667 89
+ 358 142
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 1676 89
imp 347 1677
imp 1678 89
imp 1679 89
imp 303 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 378 119
imp 1688 1689
all 1690
all 1691
all 1692
all 1693
imp 1097 1364
all 1695
all 1696
imp 1697 1173
imp 1698 89
imp 1699 89
imp 303 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
+ 324 476
= 184 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 1364
all 1714
all 1715
* 350 127
s 1717
+ 1718 1
+ 476 142
s 1720
* 1721 5
s 1722
= 1719 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 1717
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1716 1737
imp 1738 89
imp 1739 89
imp 303 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1708 1748
all 1749
all 1750
imp 1307 1751
all 1752
all 1753
all 1754
= 541 579
imp 1756 89
all 1757
imp 1758 89
+ 584 142
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
imp 1767 89
imp 1482 1768
imp 1769 89
imp 1770 89
imp 303 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1378 1577
imp 1779 1780
imp 147 1781
all 1782
all 1783
all 1784
all 1785
all 1786
* 784 1
= 1788 163
imp 1789 89
all 1790
imp 1791 89
imp 1792 1577
imp 1390 1793
all 1794
all 1795
all 1796
= 247 350
imp 1798 89
all 1799
imp 1800 89
* 5 532
s 1802
+ 1803 1
= 1804 330
imp 1805 89
all 1806
imp 1807 89
+ 335 1802
= 142 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 323 1816
imp 308 1817
all 1818
all 1819
imp 1820 367
imp 1821 89
imp 1822 89
imp 303 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 1379
all 1832
* 350 1
= 1834 5
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
= 184 503
imp 1840 89
all 1841
imp 1842 89
imp 1843 1817
all 1844
all 1845
s 304
* 1847 5
s 1848
= 349 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1846 1863
imp 1864 89
imp 1865 89
imp 303 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 920
all 1875
= 143 17
imp 1877 89
all 1878
imp 1879 89
imp 1876 1880
imp 1880 1876
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1839 1885
imp 1833 1886
imp 1390 1887
imp 1801 1888
all 1889
all 1890
all 1891
all 1892
all 1893
+ 350 1
= 1895 51
imp 1896 89
all 1897
imp 1898 89
imp 1899 1347
imp 287 1347
imp 573 1817
all 1902
all 1903
imp 1904 593
imp 1905 89
imp 1906 89
imp 303 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
* 1 17
= 1916 142
imp 1917 89
imp 1915 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
= 1834 17
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 390 1928
imp 1801 1929
imp 1930 89
imp 1923 1931
imp 1932 89
imp 1933 89
imp 1901 1934
imp 1935 89
imp 1936 89
imp 1900 1937
imp 1938 89
imp 1378 1379
imp 1939 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1940
imp 1407 1947
all 1948
all 1949
all 1950
all 1951
imp 1407 1398
all 1953
all 1954
all 1955
all 1956
imp 1378 920
all 1958
imp 1407 1959
all 1960
all 1961
all 1962
all 1963
imp 1407 1346
all 1965
all 1966
all 1967
all 1968
+ 476 1
= 1970 51
imp 1971 89
all 1972
imp 1973 89
imp 1974 287
= 142 0
imp 1976 287
* 5 478
s 1978
+ 1979 1
= 1980 330
imp 1981 89
all 1982
imp 1983 89
+ 335 1978
= 142 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 323 1992
imp 1843 1993
all 1994
all 1995
imp 1996 1863
imp 1997 89
imp 1998 89
imp 303 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1653 350
imp 2008 89
imp 2007 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 247 476
imp 2015 89
all 2016
imp 2017 89
imp 1976 89
* 476 1
= 2020 127
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2018 2026
imp 2027 89
imp 2014 2028
imp 2029 89
imp 2030 89
imp 1977 2031
imp 2032 89
imp 2033 89
imp 1975 2034
imp 2035 89
imp 1974 285
imp 1976 285
imp 308 1993
all 2039
all 2040
imp 2041 367
imp 2042 89
imp 2043 89
imp 303 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
= 64 350
imp 2053 89
imp 2052 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 2020 5
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2019 2064
imp 2018 2065
imp 2066 89
imp 2059 2067
imp 2068 89
imp 2069 89
imp 2038 2070
imp 2071 89
imp 2072 89
imp 2037 2073
imp 2074 89
= 127 5
imp 2075 2076
imp 2036 2077
all 2078
all 2079
all 2080
all 2081
all 2082
all 2083
imp 1915 380
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 390 1839
imp 1801 2090
imp 2091 89
imp 2089 2092
imp 2093 89
imp 2094 89
imp 1901 2095
imp 2096 89
imp 2097 89
imp 1900 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 1899 285
imp 1831 380
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 2092
imp 2110 89
imp 2111 89
imp 288 2112
imp 2113 89
imp 2114 89
imp 2104 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 119
imp 2103 2121
all 2122
all 2123
all 2124
all 2125
imp 1976 1347
imp 1493 2054
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2019 1396
imp 1389 2133
imp 2134 89
imp 2132 2135
imp 2136 89
imp 2137 89
imp 2127 2138
imp 2139 89
imp 2140 89
imp 1478 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 1477 2146
imp 2147 1519
imp 2148 89
imp 1378 2054
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 2135
imp 2155 89
imp 2156 89
imp 2038 2157
imp 2158 89
imp 2159 89
imp 1346 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 1477 2165
imp 1517 206
imp 2167 89
imp 2166 2168
imp 2169 89
imp 2170 119
imp 2149 2171
all 2172
all 2173
all 2174
all 2175
imp 660 1614
imp 2177 89
imp 2178 89
imp 303 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 256
all 2188
imp 1191 1641
imp 2190 89
imp 2191 89
imp 303 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 308 498
all 2201
all 2202
imp 2203 367
imp 2204 89
imp 2205 89
imp 303 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
* 183 1
= 5 2215
imp 2216 89
imp 2214 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2200 2222
all 2223
all 2224
imp 2203 1677
imp 2226 89
imp 2227 89
imp 303 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2214 119
imp 2236 2237
all 2238
all 2239
all 2240
imp 1843 498
all 2242
all 2243
imp 2244 1863
imp 2245 89
imp 2246 89
imp 303 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
= 1 142
imp 257 2256
imp 803 2257
all 2258
imp 2259 89
imp 1389 2260
imp 2261 89
imp 1899 287
imp 285 287
imp 1874 1495
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1501 1839
imp 1801 2270
imp 2271 89
imp 2269 2272
imp 2273 89
imp 2274 89
imp 2264 2275
imp 2276 89
imp 2277 89
imp 2263 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2262 2283
imp 2262 89
imp 2285 1347
imp 2286 89
imp 2284 2287
imp 2288 89
imp 2289 89
imp 2255 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 1915 1495
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 2272
imp 2301 89
imp 2302 89
imp 1479 2303
imp 2304 89
imp 2305 89
imp 1900 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2262 2311
imp 2285 285
imp 2313 89
imp 2312 2314
imp 2315 89
imp 2316 89
imp 2255 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 119
imp 2295 2323
all 2324
all 2325
all 2326
all 2327
imp 2075 89
all 2329
imp 2330 89
imp 2331 274
all 2332
imp 1407 2333
all 2334
all 2335
all 2336
all 2337
imp 255 255
imp 102 2339
all 2340
imp 2341 89
imp 92 2342
imp 2343 89
imp 2344 89
imp 102 2345
imp 2346 89
all 2347
imp 273 255
imp 920 2349
all 2350
imp 2351 89
imp 255 2352
imp 2353 89
imp 2354 89
imp 273 2355
imp 2356 89
imp 920 255
imp 273 2358
all 2359
imp 2360 89
imp 273 2361
imp 2362 89
imp 2363 89
imp 255 2364
imp 2365 89
imp 2357 2366
all 2367
all 2368
all 2369
= 391 18
imp 2371 89
all 2372
imp 2373 89
imp 2374 395
imp 698 2375
all 2376
all 2377
all 2378
imp 2374 698
imp 395 2380
all 2381
all 2382
all 2383
+ 17 163
+ 0 391
= 2385 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 1577
all 2394
all 2395
* 350 5
+ 142 2397
+ 127 1834
= 2398 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
+ 127 2397
+ 17 1834
= 2407 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
= 2398 2408
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2415 2422
imp 2406 2423
all 2424
all 2425
all 2426
all 2427
* 142 5
+ 127 2429
+ 17 1391
= 2430 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
+ 17 2429
+ 127 1391
= 2439 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2438 2447
all 2448
all 2449
all 2450
= 1391 127
imp 2452 89
all 2453
imp 2454 89
imp 2438 2415
imp 2455 2456
all 2457
all 2458
all 2459
all 2460
imp 1577 2393
all 2462
all 2463
imp 803 255
imp 920 2465
all 2466
imp 2467 89
imp 920 2468
imp 2469 89
imp 2470 89
imp 273 2471
imp 2472 89
imp 273 2465
all 2474
imp 2475 89
imp 920 2476
imp 2477 89
imp 2478 89
imp 255 2479
imp 2480 89
imp 2473 2481
imp 2406 2482
all 2483
all 2484
all 2485
all 2486
= 349 350
imp 2488 89
all 2489
imp 2490 89
* 142 127
+ 2492 17
= 2493 350
imp 2494 89
imp 2491 2495
imp 2496 89
= 7 350
imp 2498 89
all 2499
imp 2500 89
+ 2429 1
= 2502 350
imp 2503 89
imp 2501 2504
imp 2505 89
= 17 1
imp 2507 89
imp 2076 2508
imp 2509 89
imp 2506 2510
imp 2497 2511
all 2512
all 2513
all 2514
all 2515
all 2516
all 2517
imp 1545 1430
imp 1455 2519
imp 916 2520
all 2521
all 2522
all 2523
all 2524
imp 1545 1427
imp 1455 2526
all 2527
all 2528
all 2529
all 2530
+ 142 391
= 2385 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1563 2539
all 2540
all 2541
all 2542
= 5 17
imp 287 2544
= 184 142
imp 2546 89
all 2547
imp 2548 89
+ 1391 17
= 2550 127
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 795 2557
imp 2558 89
imp 2545 2559
imp 2560 89
imp 803 2358
all 2562
imp 2563 89
imp 273 2564
imp 2565 89
imp 2566 89
imp 920 2567
imp 2568 89
imp 2481 2569
imp 2561 2570
all 2571
all 2572
all 2573
all 2574
imp 2357 89
all 2576
imp 2577 89
imp 474 2578
all 2579
all 2580
all 2581
all 2578
all 2583
imp 1577 1792
all 2585
all 2586
all 2587
= 391 350
imp 2589 89
all 2590
imp 2591 89
= 391 142
imp 2593 89
all 2594
imp 2595 89
= 59 476
imp 2597 89
all 2598
imp 2599 89
imp 803 920
imp 2600 2601
all 2602
imp 2603 89
imp 2596 2604
imp 2605 89
imp 2606 89
imp 2592 2607
imp 2608 89
* 17 350
= 59 2610
imp 2611 89
all 2612
imp 2613 89
* 17 142
= 59 2615
imp 2616 89
all 2617
imp 2618 89
* 17 127
= 59 2620
imp 2621 89
all 2622
imp 2623 89
imp 2619 2624
imp 2614 2625
imp 2609 2626
all 2627
all 2628
all 2629
all 2630
all 2631
imp 119 1577
all 2633
all 2634
imp 255 256
imp 273 2636
all 2637
= 55 17
imp 2639 89
all 2640
imp 2641 89
= 59 51
imp 2643 89
all 2644
imp 2645 89
imp 255 2646
imp 273 2647
all 2648
imp 2649 89
imp 97 2650
imp 2651 89
imp 2652 89
imp 2642 2653
imp 2654 89
imp 2638 2655
all 2656
all 2657
imp 273 256
imp 255 2659
all 2660
= 59 784
imp 2662 89
all 2663
imp 2664 89
imp 2665 273
imp 273 2665
imp 2667 89
imp 2666 2668
imp 2669 89
imp 2661 2670
all 2671
all 2672
all 2673
imp 920 256
imp 255 2675
all 2676
imp 2665 255
imp 255 2665
imp 2679 89
imp 2678 2680
imp 2681 89
imp 2677 2682
all 2683
all 2684
all 2685
imp 698 89
imp 702 89
imp 396 2688
imp 2687 2689
imp 1477 2690
all 2691
all 2692
all 2693
= 247 304
imp 2695 89
all 2696
imp 2697 89
= 59 324
imp 2699 89
all 2700
imp 2701 89
= 1 304
imp 257 2703
imp 2702 2704
all 2705
imp 2706 89
imp 2698 2707
imp 2708 89
= 350 0
imp 2710 89
+ 304 1
= 2712 51
imp 2713 89
all 2714
imp 2715 89
imp 2716 287
imp 2710 287
v n12
* 5 2719
s 2720
+ 2721 1
= 2722 330
imp 2723 89
all 2724
imp 2725 89
+ 335 2720
= 142 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 323 2734
imp 1843 2735
all 2736
all 2737
imp 2738 1863
imp 2739 89
imp 2740 89
imp 303 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
= 1916 476
imp 2750 89
imp 2749 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
* 304 1
= 2757 17
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2711 2762
imp 2698 2763
imp 2764 89
imp 2756 2765
imp 2766 89
imp 2767 89
imp 2718 2768
imp 2769 89
imp 2770 89
imp 2717 2771
imp 2772 89
imp 2716 1347
imp 573 2735
all 2775
all 2776
imp 2777 593
imp 2778 89
imp 2779 89
imp 303 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 2054
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 2757 5
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2019 2798
imp 2698 2799
imp 2800 89
imp 2793 2801
imp 2802 89
imp 2803 89
imp 2127 2804
imp 2805 89
imp 2806 89
imp 2774 2807
imp 2808 89
+ 127 17
= 2810 0
imp 2716 2811
* 350 142
= 2813 0
imp 2814 2811
+ 503 324
= 184 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 2735
all 2821
all 2822
+ 304 476
s 2824
* 2825 5
s 2826
= 349 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 127
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 89
imp 2823 2841
imp 2842 89
imp 2843 89
imp 303 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
* 1 69
* 476 350
= 2853 2854
imp 2855 89
imp 2852 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2814 89
= 2757 69
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2862 2867
imp 2698 2868
imp 2869 89
imp 2861 2870
imp 2871 89
imp 2872 89
imp 2815 2873
imp 2874 89
imp 2875 89
imp 2812 2876
imp 2877 89
imp 2809 2878
imp 2773 2879
imp 2019 2880
imp 2711 2881
imp 2709 2882
all 2883
all 2884
all 2885
all 2886
all 2887
all 2888
all 2889
imp 2814 287
= 64 2854
imp 2892 89
imp 2749 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2862 2798
imp 2698 2899
imp 2900 89
imp 2898 2901
imp 2902 89
imp 2903 89
imp 2891 2904
imp 2905 89
imp 2906 89
imp 2717 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2710 1347
= 64 476
imp 2914 89
imp 2788 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2711 2798
imp 2698 2921
imp 2922 89
imp 2920 2923
imp 2924 89
imp 2925 89
imp 2913 2926
imp 2927 89
imp 2928 89
imp 2774 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2716 285
imp 308 2735
all 2936
all 2937
imp 2938 367
imp 2939 89
imp 2940 89
imp 303 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 2054
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 2801
imp 2955 89
imp 2956 89
imp 2038 2957
imp 2958 89
imp 2959 89
imp 2935 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
= 17 8
imp 2965 2966
imp 2934 2967
imp 2912 2968
all 2969
all 2970
all 2971
imp 207 2972
imp 1501 2973
imp 1477 2974
all 2975
all 2976
all 2977
= 59 304
imp 2979 89
all 2980
imp 2981 89
= 1 476
imp 257 2983
imp 2982 2984
all 2985
imp 2986 89
imp 2018 2987
imp 2988 89
imp 2989 2912
imp 2989 89
imp 2991 1347
imp 2992 89
imp 2990 2993
imp 2994 89
imp 2989 2934
imp 2991 285
imp 2997 89
imp 2996 2998
imp 2999 89
imp 2989 2965
imp 2991 206
imp 3002 89
imp 3001 3003
imp 3004 89
imp 3005 2966
imp 3000 3006
imp 2995 3007
all 3008
all 3009
all 3010
imp 207 3011
imp 1501 3012
all 3013
all 3014
all 3015
imp 1184 686
all 3017
all 3018
= 349 544
imp 3020 89
all 3021
imp 3022 89
+ 549 127
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 539 3032
imp 3033 89
imp 3034 89
imp 303 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
= 1 350
imp 257 3044
imp 2600 3045
all 3046
imp 3047 89
imp 1801 3048
imp 3049 89
imp 1974 1976
imp 285 1976
imp 536 1993
all 3053
all 3054
imp 3055 3032
imp 3056 89
imp 3057 89
imp 303 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 1495
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 1501 2064
imp 2018 3072
imp 3073 89
imp 3071 3074
imp 3075 89
imp 3076 89
imp 3052 3077
imp 3078 89
imp 3079 89
imp 3051 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3050 3085
imp 3050 89
imp 3087 287
imp 3088 89
imp 3086 3089
imp 3090 89
imp 3091 89
imp 3043 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
s 532
= 184 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 498
all 3103
all 3104
s 542
* 3106 5
s 3107
= 349 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 127
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
imp 3121 89
imp 3105 3122
imp 3123 89
imp 3124 89
imp 303 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 2007 1495
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 3074
imp 3139 89
imp 3140 89
imp 2264 3141
imp 3142 89
imp 3143 89
imp 1975 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3050 3149
imp 3087 1347
imp 3151 89
imp 3150 3152
imp 3153 89
imp 3154 89
imp 3133 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 351 0
imp 3161 285
= 64 577
imp 3163 89
imp 1831 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3161 89
imp 3170 1839
imp 1801 3171
imp 3172 89
imp 3169 3173
imp 3174 89
imp 3175 89
imp 3162 3176
imp 3177 89
imp 3178 89
imp 2104 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2262 3184
imp 2285 206
imp 3186 89
imp 3185 3187
imp 3188 89
= 5 25
imp 3189 3190
imp 3160 3191
imp 3097 3192
all 3193
all 3194
all 3195
all 3196
all 3197
imp 1577 89
imp 1410 206
all 3200
imp 3199 3201
all 3202
all 3203
imp 255 89
imp 3205 418
all 3206
all 3207
imp 207 123
imp 1577 3209
all 3210
all 3211
= 2493 0
imp 3213 285
+ 2813 127
= 64 3215
imp 3216 89
imp 1831 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3213 89
imp 3223 1839
imp 1801 3224
imp 3225 89
imp 3222 3226
imp 3227 89
imp 3228 89
imp 3214 3229
imp 3230 89
imp 3231 89
imp 2104 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 2262 3237
imp 3238 3187
imp 3239 89
imp 3240 206
all 3241
imp 846 3242
imp 686 3243
all 3244
all 3245
all 3246
* 532 503
+ 3248 324
= 184 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 498
all 3254
all 3255
* 324 304
+ 3257 476
s 3258
* 3259 5
s 3260
= 349 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 127
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3256 3275
imp 3276 89
imp 3277 89
imp 303 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 2749 1495
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 1501 2798
imp 2698 3292
imp 3293 89
imp 3291 3294
imp 3295 89
imp 3296 89
imp 2264 3297
imp 3298 89
imp 3299 89
imp 2717 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 2989 3305
imp 3306 2993
imp 3307 89
imp 3308 89
imp 3286 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
= 184 3248
imp 3315 89
all 3316
imp 3317 89
imp 3318 498
all 3319
all 3320
s 3257
* 3322 5
s 3323
= 349 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 127
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3337 89
imp 3321 3338
imp 3339 89
imp 3340 89
imp 303 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 2788 1495
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 3294
imp 3355 89
imp 3356 89
imp 1479 3357
imp 3358 89
imp 3359 89
imp 2774 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 2989 3365
imp 3366 2998
imp 3367 89
imp 3368 89
imp 3349 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 119
imp 3314 3375
all 3376
all 3377
imp 846 3378
all 3379
all 3380
all 3381
imp 1307 686
all 3383
all 3384
imp 686 3385
all 3386
imp 1097 1817
all 3388
all 3389
imp 3390 1173
imp 3391 89
imp 3392 89
imp 303 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 150 0
imp 1974 3402
* 1 142
= 3404 0
imp 3405 3402
+ 503 304
= 184 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 1993
all 3412
all 3413
+ 304 350
s 3415
* 3416 5
s 3417
= 349 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3414 3432
imp 3433 89
imp 3434 89
imp 303 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
= 1653 1230
imp 3444 89
imp 3443 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3405 89
imp 3451 2025
imp 2018 3452
imp 3453 89
imp 3450 3454
imp 3455 89
imp 3456 89
imp 3406 3457
imp 3458 89
imp 3459 89
imp 3403 3460
imp 3461 89
imp 3401 3462
imp 2036 3463
imp 2019 3464
imp 2018 3465
all 3466
all 3467
all 3468
all 3469
all 3470
all 3471
= 502 579
imp 3473 89
all 3474
imp 3475 89
+ 584 350
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
imp 1904 3485
imp 3486 89
imp 3487 89
imp 303 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 1311 0
imp 3497 1347
* 142 476
= 64 3499
imp 3500 89
imp 2788 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3497 89
imp 3507 2798
imp 2698 3508
imp 3509 89
imp 3506 3510
imp 3511 89
imp 3512 89
imp 3498 3513
imp 3514 89
imp 3515 89
imp 2774 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 2710 285
imp 2949 2915
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 2923
imp 3528 89
imp 3529 89
imp 3522 3530
imp 3531 89
imp 3532 89
imp 2935 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
+ 1 127
= 5 3539
imp 3538 3540
imp 3521 3541
imp 3496 3542
all 3543
all 3544
all 3545
imp 1501 3546
imp 389 3547
all 3548
all 3549
all 3550
= 184 51
imp 3552 89
all 3553
imp 3554 89
imp 3555 1245
all 3556
all 3557
* 246 5
s 3559
= 349 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 127
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
imp 3573 89
imp 3558 3574
imp 3575 89
imp 3576 89
imp 303 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
all 3585
= 2492 0
imp 3587 1347
= 64 2813
imp 3589 89
imp 1915 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3587 89
imp 3596 1839
imp 1801 3597
imp 3598 89
imp 3595 3599
imp 3600 89
imp 3601 89
imp 3588 3602
imp 3603 89
imp 3604 89
imp 1900 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
+ 1 51
= 5 3611
imp 2120 3612
imp 3610 3613
all 3614
all 3615
imp 207 3616
imp 269 3617
all 3618
all 3619
* 532 504
= 184 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 498
all 3626
all 3627
* 324 1847
s 3629
* 3630 5
s 3631
= 349 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 127
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
imp 3645 89
imp 3628 3646
imp 3647 89
imp 3648 89
imp 303 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 2716 1976
imp 536 2735
all 3659
all 3660
imp 3661 3032
imp 3662 89
imp 3663 89
imp 303 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 1495
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 3294
imp 3678 89
imp 3679 89
imp 3052 3680
imp 3681 89
imp 3682 89
imp 3658 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 2989 3688
imp 2991 287
imp 3690 89
imp 3689 3691
imp 3692 89
imp 3693 89
imp 3657 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3349 3309
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 540 0
imp 3705 285
= 64 351
imp 3707 89
imp 2052 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3705 89
imp 3714 2064
imp 2018 3715
imp 3716 89
imp 3713 3717
imp 3718 89
imp 3719 89
imp 3706 3720
imp 3721 89
imp 3722 89
imp 2037 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3050 3728
imp 3087 206
imp 3730 89
imp 3729 3731
imp 3732 89
+ 8 51
= 17 3734
imp 3733 3735
imp 3704 3736
imp 3699 3737
all 3738
all 3739
all 3740
imp 280 3741
all 3742
all 3743
* 503 324
= 184 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 498
all 3750
all 3751
* 304 476
s 3753
* 3754 5
s 3755
= 349 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 127
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 3769 89
imp 3752 3770
imp 3771 89
imp 3772 89
imp 303 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 3155
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 1974 1347
imp 573 1993
all 3788
all 3789
imp 3790 593
imp 3791 89
imp 3792 89
imp 303 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 1495
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 3074
imp 3807 89
imp 3808 89
imp 1479 3809
imp 3810 89
imp 3811 89
imp 3787 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3050 3817
imp 3087 285
imp 3819 89
imp 3818 3820
imp 3821 89
imp 3822 89
imp 604 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
= 5 42
imp 3828 3829
imp 3786 3830
all 3831
all 3832
all 3833
imp 264 3834
all 3835
imp 1347 206
+ 163 1
= 3838 17
imp 3839 89
imp 1443 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 916 3845
imp 3846 89
imp 3837 3847
imp 3848 89
imp 2255 3309
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 604 3369
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 3829
imp 3854 3860
all 3861
all 3862
imp 3849 3863
imp 1477 3864
all 3865
all 3866
all 3867
= 48 5
imp 3869 89
all 3870
imp 3871 89
imp 3872 206
all 3873
imp 255 119
imp 1577 3875
all 3876
all 3877
imp 2646 256
all 3879
imp 2646 89
imp 264 3881
all 3882
imp 395 132
imp 1184 3884
all 3885
all 3886
imp 264 3887
all 3888
imp 1184 1577
imp 682 3890
all 3891
all 3892
imp 1713 498
all 3894
all 3895
= 349 1723
imp 3897 89
all 3898
imp 3899 89
+ 1728 127
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3908 89
imp 3896 3909
imp 3910 89
imp 3911 89
imp 303 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 395
all 3921
all 3922
imp 1184 3923
all 3924
all 3925
imp 576 1768
imp 3927 89
imp 3928 89
imp 303 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 2214 1577
imp 3937 3938
all 3939
all 3940
imp 123 3941
all 3942
all 3943
imp 1184 395
all 3945
imp 123 3946
imp 682 3947
all 3948
all 3949
all 3938
imp 3951 219
imp 219 3951
imp 3953 89
imp 3952 3954
imp 3955 89
imp 264 3956
all 3957
all 3958
imp 1831 1380
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 1390 1839
imp 1801 3965
imp 3966 89
imp 3964 3967
imp 3968 89
imp 3969 89
imp 1348 3970
imp 3971 89
imp 3972 89
imp 2104 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 2262 3978
imp 3979 3187
imp 3980 89
imp 3981 206
imp 2236 3982
all 3983
all 3984
imp 425 3985
all 3986
all 3987
imp 2214 2317
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 206
imp 1152 3994
all 3995
all 3996
all 3997
imp 201 89
imp 3999 219
all 4000
all 4001
all 1428
imp 4003 89
imp 1465 4004
all 4005
all 4006
all 4007
s 148
+ 4009 1
= 4010 150
imp 4011 89
all 4012
imp 4013 89
imp 123 4014
imp 1264 4015
all 4016
all 4017
all 4018
all 4019
* 17 6
= 349 4021
imp 4022 89
all 4023
imp 4024 89
imp 1465 4025
imp 682 4026
all 4027
all 4028
all 4029
= 3838 142
imp 4031 89
all 4032
imp 4033 89
imp 219 4034
imp 4034 219
imp 4036 89
imp 4035 4037
imp 4038 89
imp 1455 4039
imp 916 4040
all 4041
all 4042
all 4043
all 4044
= 162 127
imp 4046 89
all 4047
imp 4048 89
* 142 183
= 349 4050
imp 4051 89
all 4052
imp 4053 89
imp 287 206
= 2502 127
imp 4056 89
imp 2501 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 795 4062
imp 4063 89
imp 4055 4064
imp 4065 89
imp 4066 258
imp 4054 4067
imp 4049 4068
imp 795 4069
all 4070
all 4071
all 4072
all 4073
imp 3828 258
imp 4054 4075
imp 4049 4076
imp 2549 4077
imp 2262 4078
all 4079
all 4080
all 4081
all 4082
+ 1847 1
= 4084 476
imp 4085 89
all 4086
imp 4087 89
imp 4088 1976
= 1970 304
imp 4090 89
all 4091
imp 4092 89
+ 503 127
= 4094 532
v n15
= 184 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 498
all 4101
all 4102
v n13
s 4104
* 4105 5
s 4106
= 502 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 350
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 4120 89
imp 4103 4121
imp 4122 89
imp 4123 89
imp 303 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
v n14
= 184 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 498
all 4138
all 4139
s 2719
* 4141 5
s 4142
= 541 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 142
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 4156 89
imp 4140 4157
imp 4158 89
imp 4159 89
imp 303 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
* 59 324
= 4169 17
imp 4170 89
imp 604 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 4132 4177
imp 4178 89
imp 4179 89
imp 4095 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4093 4194
imp 4195 89
imp 4089 4196
imp 4197 89
imp 604 606
imp 569 4199
imp 531 4200
imp 477 4201
imp 4198 4202
all 4203
all 4204
all 4205
all 4206
all 4207
all 4208
all 4209
imp 634 686
imp 474 4211
all 4212
all 4213
all 4214
+ 476 350
s 4216
+ 4217 1
= 4218 350
imp 4219 89
all 4220
imp 4221 89
imp 4222 287
= 1895 4216
imp 4224 89
all 4225
imp 4226 89
+ 324 127
= 4228 2816
+ 4133 4104
= 184 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 498
all 4235
all 4236
+ 2719 478
s 4238
* 4239 5
s 4240
= 502 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 350
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4237 4255
imp 4256 89
imp 4257 89
imp 303 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 184 4104
imp 4267 89
all 4268
imp 4269 89
imp 4270 498
all 4271
all 4272
s 478
* 4274 5
s 4275
= 541 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 142
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
imp 4289 89
imp 4273 4290
imp 4291 89
imp 4292 89
imp 303 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
* 59 304
= 4302 17
imp 4303 89
imp 604 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 4266 4310
imp 4311 89
imp 4312 89
imp 4229 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4227 4327
imp 4328 89
imp 4223 4329
imp 4330 89
= 502 544
imp 4332 89
all 4333
imp 4334 89
+ 549 350
= 17 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4335 4341
imp 4342 89
imp 4343 89
imp 539 4344
imp 4345 89
imp 4346 89
imp 303 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
= 541 1849
imp 4356 89
all 4357
imp 4358 89
+ 1854 142
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 4367 89
imp 2244 4368
imp 4369 89
imp 4370 89
imp 303 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
+ 532 503
= 184 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 498
all 4385
all 4386
+ 324 304
s 4388
* 4389 5
s 4390
= 349 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 127
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4404 89
imp 4387 4405
imp 4406 89
imp 4407 89
imp 303 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
* 784 5
= 4417 1
imp 4416 4418
imp 4379 4419
imp 4355 4420
imp 4331 4421
all 4422
all 4423
all 4424
all 4425
all 4426
all 4427
= 127 246
imp 4429 89
s 246
* 4431 142
= 349 4432
imp 4433 89
all 4434
imp 4435 89
= 502 142
imp 4437 89
all 4438
imp 4439 89
imp 4440 285
= 143 350
imp 4442 89
all 4443
imp 4444 89
+ 304 127
= 4446 324
= 502 4276
imp 4448 89
all 4449
imp 4450 89
+ 4281 350
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4273 4460
imp 4461 89
imp 4462 89
imp 303 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 184 2719
imp 4472 89
all 4473
imp 4474 89
imp 4475 498
all 4476
all 4477
* 3098 5
s 4479
= 541 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 142
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 89
imp 4478 4494
imp 4495 89
imp 4496 89
imp 303 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
* 59 350
= 4506 17
imp 4507 89
imp 604 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 4471 4514
imp 4515 89
imp 4516 89
imp 4447 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4445 4531
imp 4532 89
imp 4441 4533
imp 4534 89
imp 2949 1380
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 1390 2798
imp 2698 4541
imp 4542 89
imp 4540 4543
imp 4544 89
imp 4545 89
imp 1348 4546
imp 4547 89
imp 4548 89
imp 2935 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 2989 4554
imp 4555 3003
imp 4556 89
imp 4557 206
imp 4535 4558
all 4559
all 4560
imp 4436 4561
imp 216 4562
imp 1050 4563
imp 1880 4564
imp 4430 4565
imp 2262 4566
all 4567
all 4568
all 4569
all 4570
imp 648 644
all 4572
all 4573
all 4574
hyp
imp 2052 1380
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 1390 2064
imp 2018 4582
imp 4583 89
imp 4581 4584
imp 4585 89
imp 4586 89
imp 1348 4587
imp 4588 89
imp 4589 89
imp 2037 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 3050 4595
imp 4596 3731
imp 4597 89
imp 2949 380
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 390 2798
imp 2698 4604
imp 4605 89
imp 4603 4606
imp 4607 89
imp 4608 89
imp 288 4609
imp 4610 89
imp 4611 89
imp 2935 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 2989 4617
imp 4618 3003
imp 4619 89
imp 4620 206
imp 378 2054
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 2019 396
imp 389 4627
imp 4628 89
imp 4626 4629
imp 4630 89
imp 4631 89
imp 2038 4632
imp 4633 89
imp 4634 89
imp 286 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 280 4640
imp 4641 414
imp 4642 89
imp 4643 206
all 4644
imp 265 4645
spec 420 5 4576
spec 4646 142 4647
mp 3087 4648 4576
spec 4621 1 4649
mp 4598 4650 4576
mp 206 4576 4651
intro 4652
= 128 142
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 2052 432
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 438 2064
imp 2018 4664
imp 4665 89
imp 4663 4666
imp 4667 89
imp 4668 89
imp 430 4669
imp 4670 89
imp 4671 89
imp 2037 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 3050 4677
imp 4678 3731
imp 4679 89
imp 2949 432
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 438 2798
imp 2698 4686
imp 4687 89
imp 4685 4688
imp 4689 89
imp 4690 89
imp 430 4691
imp 4692 89
imp 4693 89
imp 2935 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 2989 4699
imp 4700 3003
imp 4701 89
imp 4702 206
spec 464 142 4576
spec 4703 1 4704
imp 1264 285
+ 476 127
= 4707 304
= 502 4480
imp 4709 89
all 4710
imp 4711 89
+ 4485 350
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 4478 4721
imp 4722 89
imp 4723 89
imp 303 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 541 506
imp 4733 89
all 4734
imp 4735 89
+ 511 142
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 501 4745
imp 4746 89
imp 4747 89
imp 303 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 4511
imp 4757 89
imp 4758 89
imp 4732 4759
imp 4760 89
imp 4761 89
imp 4708 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4657 4776
imp 4777 89
imp 4706 4778
imp 4779 89
imp 4440 206
imp 4505 610
imp 4782 89
imp 4783 89
imp 4471 4784
imp 4785 89
imp 4786 89
imp 4447 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4445 4801
imp 4802 89
imp 4781 4803
imp 4804 89
imp 4805 206
= 502 5
imp 4807 89
all 4808
imp 4809 89
+ 577 1
= 4811 17
imp 4812 89
all 4813
imp 4814 89
imp 4815 206
= 25 476
imp 4817 89
all 4818
imp 4819 89
= 475 503
= 502 4143
imp 4822 89
all 4823
imp 4824 89
+ 4148 350
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 4140 4834
imp 4835 89
imp 4836 89
imp 303 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 613
imp 4846 89
imp 4847 89
imp 4821 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4820 4862
imp 4863 89
imp 4816 4864
imp 4865 89
imp 4866 206
all 4867
imp 4810 4868
spec 642 127 4576
spec 4869 17 4870
mp 1264 4871 4576
spec 4806 5 4872
mp 4780 4873 4576
subst 3368 5 0 4874 4576
mp 4680 4705 4875
intro 4876
imp 1050 89
imp 4878 1443
spec 427 17 4576
spec 4879 127 4880
mp 4658 4881 4576
mp 1264 4877 4882
mp 206 4576 4883
intro 4884
imp 4445 4654
= 1895 142
imp 4887 89
all 4888
imp 4889 89
imp 4890 206
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 89
all 4895
= 8 350
imp 4820 4897
= 1970 17
imp 4899 89
all 4900
imp 4901 89
imp 4902 206
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
spec 652 127 4576
spec 4909 17 4910
imp 2788 380
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 4606
imp 4917 89
imp 4918 89
imp 1901 4919
imp 4920 89
imp 4921 89
imp 2774 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 2989 4927
imp 4928 2998
imp 4929 89
imp 4440 1347
* 59 476
= 4932 17
imp 4933 89
imp 604 4934
imp 4935 89
imp 4936 89
imp 4505 4937
imp 4938 89
imp 4939 89
imp 4471 4940
imp 4941 89
imp 4942 89
imp 4447 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4445 4957
imp 4958 89
imp 4931 4959
imp 4960 89
= 4811 350
imp 4962 89
all 4963
imp 4964 89
imp 4965 287
= 1895 476
imp 4967 89
all 4968
imp 4969 89
= 4228 503
imp 4845 4310
imp 4972 89
imp 4973 89
imp 4971 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4970 4988
imp 4989 89
imp 4966 4990
imp 4991 89
+ 324 1
= 4993 51
imp 4994 89
all 4995
imp 4996 89
imp 4997 285
* 5 4104
s 4999
+ 5000 1
= 5001 330
imp 5002 89
all 5003
imp 5004 89
+ 335 4999
= 142 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
imp 323 5013
imp 308 5014
all 5015
all 5016
imp 5017 367
imp 5018 89
imp 5019 89
imp 303 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 2054
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
= 247 324
imp 5034 89
all 5035
imp 5036 89
* 324 1
= 5038 5
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 2019 5043
imp 5037 5044
imp 5045 89
imp 5033 5046
imp 5047 89
imp 5048 89
imp 2038 5049
imp 5050 89
imp 5051 89
imp 4998 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 2709 5057
imp 2709 89
imp 5059 206
imp 5060 89
imp 5058 5061
imp 5062 89
imp 5063 206
imp 4992 5064
imp 4088 285
imp 4168 4511
imp 5067 89
imp 5068 89
imp 4132 5069
imp 5070 89
imp 5071 89
imp 4095 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 4093 5086
imp 5087 89
imp 5066 5088
imp 5089 89
= 59 503
imp 5091 89
all 5092
imp 5093 89
= 1 324
imp 257 5095
imp 5094 5096
all 5097
imp 5098 89
imp 5037 5099
imp 5100 89
+ 503 1
= 5102 51
imp 5103 89
all 5104
imp 5105 89
imp 5106 285
* 5 4133
s 5108
+ 5109 1
= 5110 330
imp 5111 89
all 5112
imp 5113 89
+ 335 5108
= 142 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 323 5122
imp 308 5123
all 5124
all 5125
imp 5126 367
imp 5127 89
imp 5128 89
imp 303 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 1380
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
= 247 503
imp 5143 89
all 5144
imp 5145 89
* 503 1
= 5147 5
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 1390 5152
imp 5146 5153
imp 5154 89
imp 5142 5155
imp 5156 89
imp 5157 89
imp 1348 5158
imp 5159 89
imp 5160 89
imp 5107 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5101 5166
imp 5101 89
imp 5168 206
imp 5169 89
imp 5167 5170
imp 5171 89
imp 5172 206
imp 5090 5173
all 5174
* 4431 476
= 502 5176
imp 5177 89
all 5178
imp 5179 89
= 1970 5
imp 5181 89
all 5182
imp 5183 89
= 1970 142
imp 5185 89
all 5186
imp 5187 89
= 350 246
imp 5189 89
= 476 246
imp 5191 89
= 2712 350
imp 5193 89
all 5194
imp 5195 89
= 2712 5
imp 5197 89
all 5198
imp 5199 89
* 4431 304
= 4811 5201
imp 5202 89
all 5203
imp 5204 89
+ 542 1
= 5206 304
imp 5207 89
all 5208
imp 5209 89
imp 5210 285
= 2712 324
imp 5212 89
all 5213
imp 5214 89
+ 532 127
= 5216 478
v n16
= 184 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 498
all 5223
all 5224
s 4133
* 5226 5
s 5227
= 502 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 350
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 89
imp 5225 5242
imp 5243 89
imp 5244 89
imp 303 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
= 541 4107
imp 5254 89
all 5255
imp 5256 89
+ 4112 142
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 4103 5266
imp 5267 89
imp 5268 89
imp 303 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 4511
imp 5278 89
imp 5279 89
imp 5253 5280
imp 5281 89
imp 5282 89
imp 5217 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5215 5297
imp 5298 89
imp 5211 5299
imp 5300 89
= 59 532
imp 5302 89
all 5303
imp 5304 89
= 1 503
imp 257 5306
imp 5305 5307
all 5308
imp 5309 89
imp 5146 5310
imp 5311 89
+ 532 1
= 5313 51
imp 5314 89
all 5315
imp 5316 89
imp 5317 285
* 5 4096
s 5319
+ 5320 1
= 5321 330
imp 5322 89
all 5323
imp 5324 89
+ 335 5319
= 142 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 323 5333
imp 308 5334
all 5335
all 5336
imp 5337 367
imp 5338 89
imp 5339 89
imp 303 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 1380
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
= 247 532
imp 5354 89
all 5355
imp 5356 89
* 532 1
= 5358 5
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 1390 5363
imp 5357 5364
imp 5365 89
imp 5353 5366
imp 5367 89
imp 5368 89
imp 1348 5369
imp 5370 89
imp 5371 89
imp 5318 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5312 5377
imp 5312 89
imp 5379 206
imp 5380 89
imp 5378 5381
imp 5382 89
imp 5383 206
imp 5301 5384
all 5385
all 5386
imp 5205 5387
imp 4442 5388
imp 5200 5389
imp 5196 5390
imp 5192 5391
imp 2709 5392
= 304 246
imp 5394 89
= 4993 17
imp 5396 89
all 5397
imp 5398 89
= 4993 5
imp 5400 89
all 5401
imp 5402 89
= 8 476
* 4431 324
= 4084 5405
imp 5406 89
all 5407
imp 5408 89
+ 504 1
= 5410 142
imp 5411 89
all 5412
imp 5413 89
imp 5414 285
= 143 503
imp 5416 89
all 5417
imp 5418 89
= 4446 2719
v n17
= 184 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 498
all 5426
all 5427
s 4096
* 5429 5
s 5430
= 502 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 350
= 17 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 89
imp 5428 5445
imp 5446 89
imp 5447 89
imp 303 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 4514
imp 5457 89
imp 5458 89
imp 5420 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5419 5473
imp 5474 89
imp 5415 5475
imp 5476 89
= 59 478
imp 5478 89
all 5479
imp 5480 89
= 1 532
imp 257 5482
imp 5481 5483
all 5484
imp 5485 89
imp 5357 5486
imp 5487 89
+ 478 1
= 5489 51
imp 5490 89
all 5491
imp 5492 89
imp 5493 285
* 5 5218
s 5495
+ 5496 1
= 5497 330
imp 5498 89
all 5499
imp 5500 89
+ 335 5495
= 142 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 323 5509
imp 308 5510
all 5511
all 5512
imp 5513 367
imp 5514 89
imp 5515 89
imp 303 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 1380
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 247 478
imp 5530 89
all 5531
imp 5532 89
* 478 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 1390 5539
imp 5533 5540
imp 5541 89
imp 5529 5542
imp 5543 89
imp 5544 89
imp 1348 5545
imp 5546 89
imp 5547 89
imp 5494 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5488 5553
imp 5488 89
imp 5555 206
imp 5556 89
imp 5554 5557
imp 5558 89
imp 5559 206
imp 5477 5560
all 5561
all 5562
imp 5409 5563
imp 5404 5564
imp 5403 5565
imp 5399 5566
imp 5395 5567
imp 5101 5568
all 5569
= 324 246
imp 5571 89
= 5102 17
imp 5573 89
all 5574
imp 5575 89
= 5102 5
imp 5577 89
all 5578
imp 5579 89
* 4431 503
= 349 5581
imp 5582 89
all 5583
imp 5584 89
= 59 2719
imp 5586 89
all 5587
imp 5588 89
= 1 478
imp 257 5590
imp 5589 5591
all 5592
imp 5593 89
imp 5533 5594
imp 5595 89
+ 2719 1
= 5597 51
imp 5598 89
all 5599
imp 5600 89
imp 5601 285
* 5 5421
s 5603
+ 5604 1
= 5605 330
imp 5606 89
all 5607
imp 5608 89
+ 335 5603
= 142 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 323 5617
imp 308 5618
all 5619
all 5620
imp 5621 367
imp 5622 89
imp 5623 89
imp 303 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 1380
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
= 247 2719
imp 5638 89
all 5639
imp 5640 89
* 2719 1
= 5642 5
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 1390 5647
imp 5641 5648
imp 5649 89
imp 5637 5650
imp 5651 89
imp 5652 89
imp 1348 5653
imp 5654 89
imp 5655 89
imp 5602 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5596 5661
imp 5596 89
imp 5663 206
imp 5664 89
imp 5662 5665
imp 5666 89
imp 5667 206
imp 4535 5668
all 5669
all 5670
imp 5585 5671
imp 216 5672
imp 5580 5673
imp 5576 5674
imp 5572 5675
imp 5312 5676
all 5677
all 5678
spec 4570 350 4576
spec 5679 142 5680
spec 5570 127 5681
spec 5393 1 5682
mp 2989 5683 4576
mp 5190 5684 4576
mp 5188 5685 4576
imp 4970 4442
= 1970 350
imp 5688 89
all 5689
imp 5690 89
imp 5691 206
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 5200
spec 5696 1 4576
mp 4894 5697 4576
mp 5184 5686 5698
imp 5695 5687
= 25 304
imp 5701 89
all 5702
imp 5703 89
imp 5704 5404
= 2712 17
imp 5706 89
all 5707
imp 5708 89
imp 5709 206
imp 5710 89
imp 5705 5711
imp 5712 89
imp 5713 5705
all 5714
spec 4574 142 4576
spec 5715 127 5716
spec 5700 1 5717
mp 4894 5718 4576
mp 4445 5719 4576
mp 4654 5699 5720
mp 5180 5721 4576
spec 5175 17 5722
spec 5065 5 5723
mp 4961 5724 4576
mp 4930 5725 4576
mp 285 4576 5726
intro 5727
gen 5728
mp 4896 4911 5729
intro 5730
dne 5731
mp 206 4576 5732
intro 5733
mp 4658 4885 5734
intro 5735
dne 5736
mp 206 4576 5737
intro 5738
mp 3087 4653 5739
intro 5740
dne 5741
intro 5742
intro 5743
gen 5744
gen 5745
intro 5746
intro 5747
intro 5748
intro 5749
gen 5750
gen 5751
gen 5752
intro 5753
mp 644 4576 4576
intro 5755
intro 5756
mp 647 4576 5757
intro 5758
dne 5759
mp 474 5760 4576
intro 5761
intro 5762
gen 5763
gen 5764
gen 5765
mp 4575 5754 5766
intro 5767
imp 3043 89
all 5769
spec 1228 142 4576
imp 5524 2054
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 2019 5539
imp 5533 5777
imp 5778 89
imp 5776 5779
imp 5780 89
imp 5781 89
imp 2038 5782
imp 5783 89
imp 5784 89
imp 5494 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5488 5790
imp 5791 5557
imp 5792 89
imp 5793 89
all 5794
imp 378 2915
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 2711 396
imp 389 5801
imp 5802 89
imp 5800 5803
imp 5804 89
imp 5805 89
imp 3522 5806
imp 5807 89
imp 5808 89
imp 286 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 280 5814
imp 5815 414
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
spec 1419 17 4576
spec 5820 324 5821
imp 5632 2054
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 2019 5647
imp 5641 5828
imp 5829 89
imp 5827 5830
imp 5831 89
imp 5832 89
imp 2038 5833
imp 5834 89
imp 5835 89
imp 5602 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5596 5841
imp 5842 5665
imp 5843 89
imp 5844 89
all 5845
spec 5820 503 5821
= 59 4104
imp 5848 89
all 5849
imp 5850 89
= 1 2719
imp 257 5852
imp 5851 5853
all 5854
imp 5855 89
imp 5641 5856
imp 5857 89
+ 4104 1
= 5859 51
imp 5860 89
all 5861
imp 5862 89
imp 5863 285
v n18
* 5 5865
s 5866
+ 5867 1
= 5868 330
imp 5869 89
all 5870
imp 5871 89
+ 335 5866
= 142 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 323 5880
imp 308 5881
all 5882
all 5883
imp 5884 367
imp 5885 89
imp 5886 89
imp 303 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 2054
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
= 247 4104
imp 5901 89
all 5902
imp 5903 89
* 4104 1
= 5905 5
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 2019 5910
imp 5904 5911
imp 5912 89
imp 5900 5913
imp 5914 89
imp 5915 89
imp 2038 5916
imp 5917 89
imp 5918 89
imp 5864 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5858 5924
imp 5858 89
imp 5926 206
imp 5927 89
imp 5925 5928
imp 5929 89
imp 5930 89
all 5931
spec 5820 532 5821
= 476 0
= 59 4133
imp 5935 89
all 5936
imp 5937 89
= 1 4104
imp 257 5939
imp 5938 5940
all 5941
imp 5942 89
imp 5904 5943
imp 5944 89
+ 4133 1
= 5946 51
imp 5947 89
all 5948
imp 5949 89
imp 5950 285
* 503 350
= 5952 0
imp 5953 285
v n19
* 5 5955
s 5956
+ 5957 1
= 5958 330
imp 5959 89
all 5960
imp 5961 89
+ 335 5956
= 142 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5962 5968
imp 5969 89
imp 323 5970
imp 308 5971
all 5972
all 5973
imp 5974 367
imp 5975 89
imp 5976 89
imp 303 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
* 532 476
= 64 5986
imp 5987 89
imp 5985 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
= 247 4133
imp 5994 89
all 5995
imp 5996 89
imp 5953 89
* 4133 1
= 5999 5
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 5997 6005
imp 6006 89
imp 5993 6007
imp 6008 89
imp 6009 89
imp 5954 6010
imp 6011 89
imp 6012 89
imp 5951 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 5945 6018
imp 5945 89
imp 6020 206
imp 6021 89
imp 6019 6022
imp 6023 89
imp 6024 89
all 6025
= 5986 0
imp 6027 285
* 478 304
= 64 6029
imp 6030 89
imp 378 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6027 89
imp 6037 396
imp 389 6038
imp 6039 89
imp 6036 6040
imp 6041 89
imp 6042 89
imp 6028 6043
imp 6044 89
imp 6045 89
imp 286 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 280 6051
imp 6052 414
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
* 304 127
spec 1419 6058 4576
spec 6057 478 6059
= 304 0
= 5489 2719
imp 6062 89
all 6063
imp 6064 89
= 4993 0
imp 6066 89
all 6067
imp 6068 89
spec 1424 304 4576
+ 324 246
+ 6071 1
+ 0 246
= 6072 6073
imp 6074 89
all 6075
imp 6076 89
+ 503 5
+ 6078 1
+ 0 5
= 6079 6080
imp 6081 89
all 6082
imp 6083 89
= 5102 0
imp 6085 89
all 6086
imp 6087 89
imp 6084 6088
+ 532 5
+ 6090 1
= 6091 18
imp 6092 89
all 6093
imp 6094 89
= 5313 17
imp 6096 89
all 6097
imp 6098 89
imp 6095 6099
all 6100
spec 181 304 4576
spec 6101 0 6102
spec 6089 246 6103
= 6072 6071
imp 6105 89
all 6106
imp 6107 89
+ 503 246
+ 6109 1
= 6110 6109
imp 6111 89
all 6112
imp 6113 89
= 6110 5
imp 6115 89
all 6116
imp 6117 89
imp 6118 6118
imp 6114 6119
+ 532 246
+ 6121 1
= 6122 17
imp 6123 89
all 6124
imp 6125 89
= 6122 5
imp 6127 89
all 6128
imp 6129 89
imp 123 6130
imp 6126 6131
all 6132
+ 304 246
spec 140 6134 4576
spec 6133 6134 6135
spec 6120 6073 6136
= 6134 6134
= 6071 1
imp 6139 6118
spec 125 6134 4576
spec 6140 6134 6141
refl 6134
law 6143
mp 6138 6142 6144
mp 6108 6137 6145
= 247 6073
imp 6147 89
all 6148
imp 6149 89
= 6072 246
imp 6151 89
all 6152
imp 6153 89
= 6110 246
imp 6155 89
all 6156
imp 6157 89
imp 251 6118
imp 6158 6159
spec 6133 246 6135
spec 6160 6073 6161
= 6134 246
spec 6140 246 6141
+ 304 18
+ 324 2810
= 6166 1
= 349 5431
imp 6168 89
all 6169
imp 6170 89
+ 5436 127
= 17 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6179 89
imp 5428 6180
imp 6181 89
imp 6182 89
imp 303 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
= 59 4096
imp 6192 89
all 6193
imp 6194 89
= 1 4133
imp 257 6196
imp 6195 6197
all 6198
imp 6199 89
imp 5997 6200
imp 6201 89
+ 4096 1
= 6203 51
imp 6204 89
all 6205
imp 6206 89
imp 6207 2710
imp 285 2710
v n20
* 5 6210
s 6211
+ 6212 1
= 6213 330
imp 6214 89
all 6215
imp 6216 89
+ 335 6211
= 142 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6217 6223
imp 6224 89
imp 323 6225
imp 482 6226
all 6227
all 6228
= 349 506
imp 6230 89
all 6231
imp 6232 89
+ 511 127
= 17 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
imp 6241 89
imp 6229 6242
imp 6243 89
imp 6244 89
imp 303 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 1495
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
= 247 4096
imp 6259 89
all 6260
imp 6261 89
* 4096 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 1501 6268
imp 6262 6269
imp 6270 89
imp 6258 6271
imp 6272 89
imp 6273 89
imp 6209 6274
imp 6275 89
imp 6276 89
imp 6208 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6202 6282
imp 6202 89
imp 6284 1976
imp 6285 89
imp 6283 6286
imp 6287 89
imp 6288 89
imp 6191 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
+ 4141 1
* 4104 4431
= 6295 6296
imp 6297 89
all 6298
imp 6299 89
* 4104 246
+ 6301 1
= 6302 2719
imp 6303 89
all 6304
imp 6305 89
+ 4431 1
= 6307 4104
imp 6308 89
all 6309
imp 6310 89
= 6307 4133
imp 6312 89
all 6313
imp 6314 89
* 4133 246
+ 6316 1
= 6317 4104
imp 6318 89
all 6319
imp 6320 89
+ 4105 1
* 4133 4431
= 6322 6323
imp 6324 89
all 6325
imp 6326 89
= 184 5865
imp 6328 89
all 6329
imp 6330 89
imp 6331 498
all 6332
all 6333
s 5218
* 6335 5
s 6336
= 349 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 127
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
imp 6350 89
imp 6334 6351
imp 6352 89
imp 6353 89
imp 303 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
= 59 5218
imp 6363 89
all 6364
imp 6365 89
= 1 4096
imp 257 6367
imp 6366 6368
all 6369
imp 6370 89
imp 6262 6371
imp 6372 89
+ 5218 1
= 6374 51
imp 6375 89
all 6376
imp 6377 89
imp 6378 1347
v n21
* 5 6380
s 6381
+ 6382 1
= 6383 330
imp 6384 89
all 6385
imp 6386 89
+ 335 6381
= 142 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 323 6395
imp 573 6396
all 6397
all 6398
imp 6399 593
imp 6400 89
imp 6401 89
imp 303 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 1495
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
= 247 5218
imp 6416 89
all 6417
imp 6418 89
* 5218 1
= 6420 5
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 1501 6425
imp 6419 6426
imp 6427 89
imp 6415 6428
imp 6429 89
imp 6430 89
imp 1479 6431
imp 6432 89
imp 6433 89
imp 6379 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6373 6439
imp 6373 89
imp 6441 285
imp 6442 89
imp 6440 6443
imp 6444 89
imp 6445 89
imp 6362 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
= 1 246
imp 6451 6452
imp 6327 6453
imp 6321 6454
imp 6315 6455
imp 6202 6456
* 4096 17
+ 6458 1
= 6459 4133
imp 6460 89
all 6461
imp 6462 89
+ 5226 1
* 4096 183
= 6464 6465
imp 6466 89
all 6467
imp 6468 89
= 184 5955
imp 6470 89
all 6471
imp 6472 89
imp 6473 498
all 6474
all 6475
s 5421
* 6477 5
s 6478
= 349 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 127
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 89
imp 6476 6493
imp 6494 89
imp 6495 89
imp 303 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
= 59 5421
imp 6505 89
all 6506
imp 6507 89
= 1 5218
imp 257 6509
imp 6508 6510
all 6511
imp 6512 89
imp 6419 6513
imp 6514 89
+ 5421 1
= 6516 51
imp 6517 89
all 6518
imp 6519 89
imp 6520 1347
v n22
* 5 6522
s 6523
+ 6524 1
= 6525 330
imp 6526 89
all 6527
imp 6528 89
+ 335 6523
= 142 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 323 6537
imp 573 6538
all 6539
all 6540
imp 6541 593
imp 6542 89
imp 6543 89
imp 303 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 1495
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
= 247 5421
imp 6558 89
all 6559
imp 6560 89
* 5421 1
= 6562 5
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 1501 6567
imp 6561 6568
imp 6569 89
imp 6557 6570
imp 6571 89
imp 6572 89
imp 1479 6573
imp 6574 89
imp 6575 89
imp 6521 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6515 6581
imp 6515 89
imp 6583 285
imp 6584 89
imp 6582 6585
imp 6586 89
imp 6587 89
imp 6504 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 258
imp 6469 6594
imp 6463 6595
imp 4100 6596
imp 6373 6597
all 6598
* 5218 17
+ 6600 1
= 6601 127
imp 6602 89
all 6603
imp 6604 89
* 5218 183
= 349 6606
imp 6607 89
all 6608
imp 6609 89
= 59 5865
imp 6611 89
all 6612
imp 6613 89
= 1 5421
imp 257 6615
imp 6614 6616
all 6617
imp 6618 89
imp 6561 6619
imp 6620 89
+ 5865 1
= 6622 51
imp 6623 89
all 6624
imp 6625 89
imp 6626 1347
v n23
* 5 6628
s 6629
+ 6630 1
= 6631 330
imp 6632 89
all 6633
imp 6634 89
+ 335 6629
= 142 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 323 6643
imp 573 6644
all 6645
all 6646
imp 6647 593
imp 6648 89
imp 6649 89
imp 303 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 1495
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
= 247 5865
imp 6664 89
all 6665
imp 6666 89
* 5865 1
= 6668 5
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 1501 6673
imp 6667 6674
imp 6675 89
imp 6663 6676
imp 6677 89
imp 6678 89
imp 1479 6679
imp 6680 89
imp 6681 89
imp 6627 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6621 6687
imp 6621 89
imp 6689 285
imp 6690 89
imp 6688 6691
imp 6692 89
imp 6693 89
imp 604 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 258
imp 6610 6700
imp 6605 6701
imp 5222 6702
imp 6515 6703
all 6704
all 6705
spec 4082 2719 4576
spec 6706 478 6707
spec 6599 246 6708
spec 6457 127 6709
mp 5945 6710 4576
= 5859 246
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
= 5946 5
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
= 7 4133
imp 6722 89
all 6723
imp 6724 89
imp 6721 6725
spec 427 2719 4576
spec 6726 246 6727
= 2719 246
= 8 4133
imp 6730 89
all 6731
imp 6732 89
= 4104 1
imp 6733 6734
imp 6720 6735
spec 229 2719 4576
spec 6736 246 6737
mp 6715 6738 4576
mp 5904 4576 4576
intro 6740
intro 6741
mp 5944 4576 6742
intro 6743
dne 6744
mp 5904 6739 6745
mp 6729 4576 6746
intro 6747
mp 6716 6728 6748
mp 6311 6711 6749
+ 4104 4104
+ 6751 1
= 6752 2719
imp 6753 89
all 6754
imp 6755 89
= 6302 6751
imp 6757 89
all 6758
imp 6759 89
+ 4133 4133
= 6317 6761
imp 6762 89
all 6763
imp 6764 89
+ 6761 1
= 6766 5
imp 6767 89
all 6768
imp 6769 89
= 6317 5
imp 6771 89
all 6772
imp 6773 89
imp 6770 6774
imp 6765 6775
* 4096 246
+ 6777 1
= 6778 17
imp 6779 89
all 6780
imp 6781 89
= 6778 5
imp 6783 89
all 6784
imp 6785 89
imp 123 6786
imp 6782 6787
all 6788
+ 2719 2719
* 2719 246
spec 140 6791 4576
spec 6789 6790 6792
spec 6776 478 6793
= 6791 6790
= 6301 1
imp 6796 6774
spec 125 6791 4576
spec 6797 6790 6798
+ 51 51
* 2719 6800
* 4104 6800
= 6802 1
* 2719 51
+ 6804 6804
* 4104 51
+ 6806 6806
= 6807 1
+ 2719 6804
+ 4104 6806
= 6810 5859
spec 53 2719 4576
refl 6809
law 6813
subst 6811 6804 2719 6812 6814
+ 1 6806
= 6807 6816
refl 6805
law 6818
subst 6817 6804 2719 6812 6819
subst 6808 6809 6790 6815 6820
* 4104 673
+ 6806 5905
= 6822 6823
* 4133 8
* 4133 5
+ 6826 5999
= 6825 6827
all 6828
spec 74 2719 4576
spec 6829 51 6830
spec 6824 51 6831
subst 6803 6805 6790 6821 6832
= 6301 5905
= 1 6800
= 6800 1
+ 51 0
s 6837
= 6838 208
add0 51
law 6840
refl 6838
law 6842
subst 6839 6837 51 6841 6843
addS 51 0
law 6845
subst 6836 6838 246 6844 6846
refl 6800
law 6848
subst 6835 6800 246 6847 6849
refl 6791
law 6851
subst 6834 246 6800 6850 6852
subst 6796 6801 6790 6833 6853
mp 6795 6799 6854
mp 6760 6794 6855
+ 478 532
+ 6857 1
= 6858 2719
imp 6859 89
all 6860
imp 6861 89
= 6752 6857
imp 6863 89
all 6864
imp 6865 89
= 6766 4238
imp 6867 89
all 6868
imp 6869 89
+ 4238 1
= 6871 5
imp 6872 89
all 6873
imp 6874 89
imp 6875 6770
imp 6870 6876
+ 4096 4096
+ 6878 1
= 6879 17
imp 6880 89
all 6881
imp 6882 89
= 6879 5
imp 6884 89
all 6885
imp 6886 89
imp 123 6887
imp 6883 6888
all 6889
spec 140 6790 4576
spec 6890 4380 6891
spec 6877 478 6892
= 5859 532
imp 6894 89
all 6895
imp 6896 89
= 5859 478
imp 6898 89
all 6899
imp 6900 89
= 5946 2719
imp 6902 89
all 6903
imp 6904 89
+ 2719 5
= 6766 6906
imp 6907 89
all 6908
imp 6909 89
imp 6720 6910
imp 6905 6911
= 6203 4104
imp 6913 89
all 6914
imp 6915 89
+ 4096 17
+ 6917 1
+ 4104 5
= 6918 6919
imp 6920 89
all 6921
imp 6922 89
imp 123 6923
imp 6916 6924
all 6925
= 6374 127
imp 6927 89
all 6928
imp 6929 89
+ 5218 17
+ 6931 1
= 6932 150
imp 6933 89
all 6934
imp 6935 89
imp 123 6936
imp 6930 6937
all 6938
all 6939
spec 159 2719 4576
spec 6940 532 6941
spec 6926 2719 6942
spec 6912 503 6943
mp 6901 6944 4576
mp 6897 6945 4576
mp 6866 6893 6946
= 4380 478
= 6857 1
imp 6949 6875
spec 125 4380 4576
spec 6950 478 6951
mp 6948 6952 4576
mp 6862 6947 6953
mp 6756 6856 6954
mp 6306 6750 6955
= 6322 5
imp 6957 89
all 6958
imp 6959 89
* 4431 2719
* 2719 4431
* 4431 4104
= 6963 1
+ 2719 6790
= 1 6296
= 6296 1
+ 51 6800
* 2719 6968
* 4104 6968
= 6970 1
+ 6804 6801
+ 6806 6802
= 6973 1
+ 2719 6801
+ 4104 6802
= 6976 5859
refl 6975
law 6978
subst 6977 6801 6790 6833 6979
+ 1 6802
= 6973 6981
refl 6972
law 6983
subst 6982 6804 2719 6812 6984
subst 6974 6975 6965 6980 6985
spec 6824 6800 6831
subst 6971 6972 6965 6986 6987
= 6296 5905
= 4431 1
+ 6800 51
+ 6800 1
+ 51 673
= 6992 6993
+ 51 5
+ 6995 1
+ 51 8
= 6996 6997
all 6998
spec 23 51 4576
spec 6999 51 7000
spec 6994 51 7001
s 6800
= 1 6991
= 6991 1
+ 6800 0
s 7006
= 7007 208
add0 6800
law 7009
refl 7007
law 7011
subst 7008 7006 6800 7010 7012
addS 6800 0
law 7014
subst 7005 7007 7003 7013 7015
refl 6991
law 7017
subst 7004 6991 7003 7016 7018
= 4431 208
refl 4431
law 7021
subst 7020 246 6800 6850 7022
subst 6990 7003 6991 7019 7023
subst 6990 6991 6968 7002 7024
refl 6962
law 7026
subst 6989 4431 6968 7025 7027
subst 6967 6969 6965 6988 7028
subst 6966 6962 6965 7029 7027
* 6968 2719
* 6968 4104
= 7032 1
* 51 2719
* 6800 2719
+ 7034 7035
* 51 4104
* 6800 4104
+ 7037 7038
= 7039 1
+ 2719 7035
+ 4104 7038
= 7042 5859
= 7038 1
+ 7034 7034
+ 7037 7037
= 7046 1
+ 2719 7034
+ 4104 7037
= 7049 5859
spec 56 2719 4576
refl 7048
law 7052
subst 7050 7034 2719 7051 7053
+ 1 7037
= 7046 7055
refl 7045
law 7057
subst 7056 7034 2719 7051 7058
subst 7047 7048 6790 7054 7059
* 6800 1
+ 55 55
= 7061 7062
* 6995 1
+ 55 59
= 7064 7065
all 7066
spec 80 51 4576
spec 7067 51 7068
spec 7063 2719 7069
subst 7044 7045 6790 7060 7070
refl 7041
law 7072
subst 7043 7035 6790 7071 7073
+ 1 7038
= 7039 7075
refl 7036
law 7077
subst 7076 7034 2719 7051 7078
subst 7040 7041 6965 7074 7079
* 6968 1
+ 55 7061
= 7081 7082
spec 7067 6800 7068
spec 7083 2719 7084
subst 7033 7036 6965 7080 7085
* 1 4104
= 6963 7087
refl 6961
law 7089
subst 7088 4431 6968 7025 7090
subst 6964 7031 6965 7086 7091
subst 6964 6965 6962 7030 7092
subst 6960 6961 6962 7093 4576
mp 6300 6956 7094
= 5410 5228
imp 7096 89
all 7097
imp 7098 89
+ 5233 503
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
imp 7107 89
imp 5225 7108
imp 7109 89
imp 7110 89
imp 303 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 5950 1976
imp 6061 1976
imp 536 5971
all 7122
all 7123
imp 7124 3032
imp 7125 89
imp 7126 89
imp 303 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
= 64 324
imp 7136 89
imp 7135 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 6061 89
imp 7143 6004
imp 5997 7144
imp 7145 89
imp 7142 7146
imp 7147 89
imp 7148 89
imp 7121 7149
imp 7150 89
imp 7151 89
imp 7120 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 5945 7157
imp 6020 287
imp 7159 89
imp 7158 7160
imp 7161 89
imp 7162 89
imp 7119 7163
imp 7164 89
spec 6292 476 4576
mp 7119 4576 4576
mp 7162 7167 4576
intro 7168
mp 7165 7166 7169
intro 7170
mp 6294 7095 7171
= 142 1
+ 5 127
= 7174 1
+ 304 5
+ 7176 17
+ 324 17
+ 7178 127
= 7179 1
+ 17 304
+ 5 7181
= 1 6166
+ 5 17
+ 304 7184
+ 17 127
+ 324 7186
= 7187 1
+ 304 17
+ 5 7189
+ 17 4228
= 7191 25
+ 1 324
= 4993 7193
spec 15 304 4576
spec 7194 17 7195
refl 7190
law 7197
subst 7192 7189 7181 7196 7198
+ 324 25
+ 17 4993
= 7200 7201
+ 503 8
+ 5 5102
= 7203 7204
all 7205
spec 34 304 4576
spec 7206 5 7207
spec 7202 17 7208
subst 7188 7190 7182 7199 7209
= 6166 4993
= 128 3539
spec 15 17 4576
spec 7212 5 7213
refl 6165
law 7215
subst 7211 18 7184 7214 7216
subst 6167 7185 7182 7210 7217
subst 7183 6165 7182 7218 7216
+ 5 304
+ 7220 17
+ 17 324
+ 7222 127
= 7223 1
+ 7222 1
= 7225 7201
+ 127 8
= 174 7227
all 7228
spec 23 5 4576
spec 7229 304 7230
spec 7226 17 7231
subst 7224 7190 7182 7199 7232
= 7179 3539
spec 7194 5 7195
refl 7177
law 7236
subst 7234 7176 7220 7235 7237
subst 7180 7221 7182 7233 7238
subst 7180 7182 6165 7219 7239
= 7174 3539
imp 5950 1347
imp 573 5971
all 7243
all 7244
imp 7245 593
imp 7246 89
imp 7247 89
imp 303 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 2915
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 2711 6004
imp 5997 7262
imp 7263 89
imp 7261 7264
imp 7265 89
imp 7266 89
imp 2913 7267
imp 7268 89
imp 7269 89
imp 7242 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 5945 7275
imp 6020 285
imp 7277 89
imp 7276 7278
imp 7279 89
= 324 0
imp 5950 7281
= 503 0
imp 7283 7281
imp 4137 5971
all 7285
all 7286
= 349 4143
imp 7288 89
all 7289
imp 7290 89
+ 4148 127
= 17 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 89
imp 7287 7300
imp 7301 89
imp 7302 89
imp 303 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
= 64 532
imp 7312 89
imp 7311 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7283 89
imp 7319 6004
imp 5997 7320
imp 7321 89
imp 7318 7322
imp 7323 89
imp 7324 89
imp 7284 7325
imp 7326 89
imp 7327 89
imp 7282 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 5945 7333
imp 6020 6061
imp 7335 89
imp 7334 7336
imp 7337 89
imp 6207 1347
imp 6027 1347
imp 573 6226
all 7341
all 7342
imp 7343 593
imp 7344 89
imp 7345 89
imp 303 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 6031
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 6037 6268
imp 6262 7360
imp 7361 89
imp 7359 7362
imp 7363 89
imp 7364 89
imp 7340 7365
imp 7366 89
imp 7367 89
imp 7339 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 6202 7373
imp 6284 285
imp 7375 89
imp 7374 7376
imp 7377 89
imp 6207 7283
= 532 0
imp 7380 7283
imp 4100 6226
all 7382
all 7383
= 349 4107
imp 7385 89
all 7386
imp 7387 89
+ 4112 127
= 17 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
imp 7396 89
imp 7384 7397
imp 7398 89
imp 7399 89
imp 303 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
= 64 478
imp 7409 89
imp 7408 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7380 89
imp 7416 6268
imp 6262 7417
imp 7418 89
imp 7415 7419
imp 7420 89
imp 7421 89
imp 7381 7422
imp 7423 89
imp 7424 89
imp 7379 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 6202 7430
imp 6284 7281
imp 7432 89
imp 7431 7433
imp 7434 89
imp 6207 285
imp 5934 285
imp 308 6226
all 7438
all 7439
imp 7440 367
imp 7441 89
imp 7442 89
imp 303 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
= 64 304
imp 7452 89
imp 7451 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 5934 89
imp 7459 6268
imp 6262 7460
imp 7461 89
imp 7458 7462
imp 7463 89
imp 7464 89
imp 7437 7465
imp 7466 89
imp 7467 89
imp 7436 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 6202 7473
imp 6284 206
imp 7475 89
imp 7474 7476
imp 7477 89
= 5 4993
imp 7478 7479
imp 7435 7480
imp 7378 7481
imp 6378 287
= 6029 0
imp 7484 287
imp 1843 6396
all 7486
all 7487
imp 7488 1863
imp 7489 89
imp 7490 89
imp 303 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
* 2719 324
= 64 7500
imp 7501 89
imp 7499 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7484 89
imp 7508 6425
imp 6419 7509
imp 7510 89
imp 7507 7511
imp 7512 89
imp 7513 89
imp 7485 7514
imp 7515 89
imp 7516 89
imp 7483 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 6373 7522
imp 6441 1347
imp 7524 89
imp 7523 7525
imp 7526 89
= 478 0
imp 7528 1347
= 64 2719
imp 7530 89
imp 6410 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7528 89
imp 7537 6425
imp 6419 7538
imp 7539 89
imp 7536 7540
imp 7541 89
imp 7542 89
imp 7529 7543
imp 7544 89
imp 7545 89
imp 6379 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 6373 7551
imp 7552 6443
imp 7553 89
imp 6378 285
imp 6061 285
imp 308 6396
all 7557
all 7558
imp 7559 367
imp 7560 89
imp 7561 89
imp 303 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 7137
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7143 6425
imp 6419 7576
imp 7577 89
imp 7575 7578
imp 7579 89
imp 7580 89
imp 7556 7581
imp 7582 89
imp 7583 89
imp 7555 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 6373 7589
imp 6441 206
imp 7591 89
imp 7590 7592
imp 7593 89
imp 7594 2966
imp 7554 7595
imp 7527 7596
all 7597
imp 6520 287
= 7500 0
imp 7600 287
imp 1843 6538
all 7602
all 7603
imp 7604 1863
imp 7605 89
imp 7606 89
imp 303 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
* 4104 503
= 64 7616
imp 7617 89
imp 7615 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7600 89
imp 7624 6567
imp 6561 7625
imp 7626 89
imp 7623 7627
imp 7628 89
imp 7629 89
imp 7601 7630
imp 7631 89
imp 7632 89
imp 7599 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 6515 7638
imp 6583 1347
imp 7640 89
imp 7639 7641
imp 7642 89
= 2719 0
imp 7644 1347
= 64 4104
imp 7646 89
imp 6552 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7644 89
imp 7653 6567
imp 6561 7654
imp 7655 89
imp 7652 7656
imp 7657 89
imp 7658 89
imp 7645 7659
imp 7660 89
imp 7661 89
imp 6521 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 6515 7667
imp 7668 6585
imp 7669 89
imp 6520 285
imp 7281 285
imp 308 6538
all 7673
all 7674
imp 7675 367
imp 7676 89
imp 7677 89
imp 303 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
= 64 503
imp 7687 89
imp 7686 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7281 89
imp 7694 6567
imp 6561 7695
imp 7696 89
imp 7693 7697
imp 7698 89
imp 7699 89
imp 7672 7700
imp 7701 89
imp 7702 89
imp 7671 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 6515 7708
imp 6583 206
imp 7710 89
imp 7709 7711
imp 7712 89
imp 7713 2966
imp 7670 7714
imp 7643 7715
all 7716
all 7717
imp 6626 287
* 4104 142
= 7720 0
imp 7721 287
imp 1843 6644
all 7723
all 7724
imp 7725 1863
imp 7726 89
imp 7727 89
imp 303 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
* 4133 350
= 64 7737
imp 7738 89
imp 7736 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7721 89
imp 7745 6673
imp 6667 7746
imp 7747 89
imp 7744 7748
imp 7749 89
imp 7750 89
imp 7722 7751
imp 7752 89
imp 7753 89
imp 7719 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 6621 7759
imp 6689 1347
imp 7761 89
imp 7760 7762
imp 7763 89
= 4104 0
imp 7765 1347
= 64 4133
imp 7767 89
imp 6658 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7765 89
imp 7774 6673
imp 6667 7775
imp 7776 89
imp 7773 7777
imp 7778 89
imp 7779 89
imp 7766 7780
imp 7781 89
imp 7782 89
imp 6627 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 6621 7788
imp 7789 6691
imp 7790 89
imp 6626 285
imp 308 6644
all 7793
all 7794
imp 7795 367
imp 7796 89
imp 7797 89
imp 303 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 2054
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 2019 6673
imp 6667 7812
imp 7813 89
imp 7811 7814
imp 7815 89
imp 7816 89
imp 2038 7817
imp 7818 89
imp 7819 89
imp 7792 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 6621 7825
imp 6689 206
imp 7827 89
imp 7826 7828
imp 7829 89
imp 7830 2966
imp 7791 7831
imp 7764 7832
all 7833
all 7834
all 7835
imp 207 7836
imp 7319 7837
= 59 5955
imp 7839 89
all 7840
imp 7841 89
= 1 5865
imp 257 7843
imp 7842 7844
all 7845
imp 7846 89
imp 6667 7847
imp 7848 89
+ 5955 1
= 7850 51
imp 7851 89
all 7852
imp 7853 89
imp 7854 287
v n24
* 5 7856
s 7857
+ 7858 1
= 7859 330
imp 7860 89
all 7861
imp 7862 89
+ 335 7857
= 142 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7863 7869
imp 7870 89
imp 323 7871
imp 1843 7872
all 7873
all 7874
imp 7875 1863
imp 7876 89
imp 7877 89
imp 303 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 2893
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
= 247 5955
imp 7892 89
all 7893
imp 7894 89
* 5955 1
= 7896 5
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 2862 7901
imp 7895 7902
imp 7903 89
imp 7891 7904
imp 7905 89
imp 7906 89
imp 2891 7907
imp 7908 89
imp 7909 89
imp 7855 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7849 7915
imp 7849 89
imp 7917 1347
imp 7918 89
imp 7916 7919
imp 7920 89
imp 7854 1347
imp 573 7872
all 7923
all 7924
imp 7925 593
imp 7926 89
imp 7927 89
imp 303 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 2915
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 2711 7901
imp 7895 7942
imp 7943 89
imp 7941 7944
imp 7945 89
imp 7946 89
imp 2913 7947
imp 7948 89
imp 7949 89
imp 7922 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7849 7955
imp 7917 285
imp 7957 89
imp 7956 7958
imp 7959 89
imp 7854 285
imp 308 7872
all 7962
all 7963
imp 7964 367
imp 7965 89
imp 7966 89
imp 303 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 2054
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 2019 7901
imp 7895 7981
imp 7982 89
imp 7980 7983
imp 7984 89
imp 7985 89
imp 2038 7986
imp 7987 89
imp 7988 89
imp 7961 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7849 7994
imp 7917 206
imp 7996 89
imp 7995 7997
imp 7998 89
imp 7999 2966
imp 7960 8000
imp 7921 8001
all 8002
all 8003
all 8004
imp 207 8005
imp 1501 8006
all 8007
spec 3015 2719 4576
spec 8008 324 8009
spec 7838 142 8010
= 0 324
= 673 503
imp 8013 89
all 8014
imp 8015 89
= 0 1
imp 8017 89
imp 686 8018
spec 204 0 4576
spec 8019 324 8020
= 6295 478
imp 8022 89
all 8023
imp 8024 89
imp 8025 7281
+ 4133 127
= 8027 4096
= 184 6210
imp 8029 89
all 8030
imp 8031 89
imp 8032 498
all 8033
all 8034
s 5865
* 8036 5
s 8037
= 502 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 350
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
imp 8051 89
imp 8035 8052
imp 8053 89
imp 8054 89
imp 303 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
= 541 6479
imp 8064 89
all 8065
imp 8066 89
+ 6484 142
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
imp 6476 8076
imp 8077 89
imp 8078 89
imp 303 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
* 59 2719
= 8088 17
imp 8089 89
imp 604 8090
imp 8091 89
imp 8092 89
imp 8087 8093
imp 8094 89
imp 8095 89
imp 8063 8096
imp 8097 89
imp 8098 89
imp 8028 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 6065 8113
imp 8114 89
imp 8026 8115
imp 8116 89
= 5597 4104
imp 8118 89
all 8119
imp 8120 89
= 6322 2719
imp 8122 89
all 8123
imp 8124 89
imp 8125 206
+ 4096 127
= 8127 5218
= 184 6380
imp 8129 89
all 8130
imp 8131 89
imp 8132 498
all 8133
all 8134
s 5955
* 8136 5
s 8137
= 502 8138
imp 8139 89
all 8140
imp 8141 89
* 1 8138
+ 8143 350
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8142 8149
imp 8150 89
imp 8151 89
imp 8135 8152
imp 8153 89
imp 8154 89
imp 303 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 541 8038
imp 8164 89
all 8165
imp 8166 89
+ 8043 142
= 17 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 8175 89
imp 8035 8176
imp 8177 89
imp 8178 89
imp 303 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 610
imp 8188 89
imp 8189 89
imp 8163 8190
imp 8191 89
imp 8192 89
imp 8128 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8121 8207
imp 8208 89
imp 8126 8209
imp 8210 89
imp 8211 686
imp 8121 8212
= 25 4133
imp 8214 89
all 8215
imp 8216 89
= 6464 17
imp 8218 89
all 8219
imp 8220 89
imp 8221 206
= 475 5421
= 184 6522
imp 8224 89
all 8225
imp 8226 89
imp 8227 498
all 8228
all 8229
s 6210
* 8231 5
s 8232
= 502 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 350
= 17 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
imp 8246 89
imp 8230 8247
imp 8248 89
imp 8249 89
imp 303 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 613
imp 8259 89
imp 8260 89
imp 8223 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8217 8275
imp 8276 89
imp 8222 8277
imp 8278 89
imp 8279 686
imp 8217 8280
all 8281
spec 4214 478 4576
spec 8282 532 8283
spec 8213 324 8284
mp 6065 8285 4576
mp 8117 8286 4576
mp 8016 8021 8287
refl 324
law 8289
subst 5306 324 0 4576 8290
mp 8012 8288 8291
intro 8292
mp 7694 8011 8293
= 0 142
= 673 350
imp 8296 89
all 8297
imp 8298 89
spec 8019 142 8020
= 4084 4143
imp 8301 89
all 8302
imp 8303 89
+ 4148 304
= 17 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8304 8310
imp 8311 89
imp 8312 89
imp 4140 8313
imp 8314 89
imp 8315 89
imp 303 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 4103 7397
imp 8325 89
imp 8326 89
imp 303 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 686
spec 3018 503 4576
spec 8336 142 8337
mp 8324 8338 4576
mp 8299 8300 8339
refl 142
law 8341
subst 3044 142 0 4576 8342
mp 8295 8340 8343
intro 8344
mp 2019 8294 8345
spec 7718 1 8346
spec 7598 304 8347
spec 7482 5 8348
mp 6024 8349 4576
mp 7338 8350 4576
mp 7280 8351 4576
refl 42
law 8353
subst 7241 1 7176 8352 8354
subst 7175 7177 6165 7240 8355
imp 5950 287
imp 5934 287
imp 1843 5971
all 8359
all 8360
imp 8361 1863
imp 8362 89
imp 8363 89
imp 303 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 7453
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 7459 6004
imp 5997 8378
imp 8379 89
imp 8377 8380
imp 8381 89
imp 8382 89
imp 8358 8383
imp 8384 89
imp 8385 89
imp 8357 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 5945 8391
imp 6020 1347
imp 8393 89
imp 8392 8394
imp 8395 89
* 5952 476
= 8397 0
imp 8398 1976
* 5986 304
= 64 8400
imp 8401 89
imp 7135 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8398 89
imp 8408 6004
imp 5997 8409
imp 8410 89
imp 8407 8411
imp 8412 89
imp 8413 89
imp 8399 8414
imp 8415 89
imp 8416 89
imp 7120 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 5945 8422
imp 8423 7160
imp 8424 89
= 8400 0
imp 8426 2710
* 6029 324
= 64 8428
imp 8429 89
imp 6253 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8426 89
imp 8436 6268
imp 6262 8437
imp 8438 89
imp 8435 8439
imp 8440 89
imp 8441 89
imp 8427 8442
imp 8443 89
imp 8444 89
imp 6208 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 6202 8450
imp 8451 6286
imp 8452 89
imp 7451 7137
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 7143 6268
imp 6262 8459
imp 8460 89
imp 8458 8461
imp 8462 89
imp 8463 89
imp 7556 8464
imp 8465 89
imp 8466 89
imp 7436 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 6202 8472
imp 8473 7476
imp 8474 89
= 142 8
imp 8475 8476
imp 7378 8477
imp 8453 8478
imp 6378 5934
= 8428 0
imp 8481 5934
imp 4475 6396
all 8483
all 8484
= 349 4480
imp 8486 89
all 8487
imp 8488 89
+ 4485 127
= 17 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8489 8495
imp 8496 89
imp 8497 89
imp 8485 8498
imp 8499 89
imp 8500 89
imp 303 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
* 7500 503
= 64 8510
imp 8511 89
imp 8509 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8481 89
imp 8518 6425
imp 6419 8519
imp 8520 89
imp 8517 8521
imp 8522 89
imp 8523 89
imp 8482 8524
imp 8525 89
imp 8526 89
imp 8480 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 6373 8532
imp 6441 2710
imp 8534 89
imp 8533 8535
imp 8536 89
imp 7484 1347
imp 6410 7502
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 7511
imp 8544 89
imp 8545 89
imp 8538 8546
imp 8547 89
imp 8548 89
imp 6379 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 6373 8554
imp 8555 6443
imp 8556 89
imp 7570 7688
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 7694 6425
imp 6419 8563
imp 8564 89
imp 8562 8565
imp 8566 89
imp 8567 89
imp 7672 8568
imp 8569 89
imp 8570 89
imp 7555 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 6373 8576
imp 8577 7592
imp 8578 89
= 350 8
imp 8579 8580
imp 8557 8581
imp 8537 8582
all 8583
= 8510 0
imp 8585 287
* 7616 532
= 64 8587
imp 8588 89
imp 7615 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8585 89
imp 8595 6567
imp 6561 8596
imp 8597 89
imp 8594 8598
imp 8599 89
imp 8600 89
imp 8586 8601
imp 8602 89
imp 8603 89
imp 7599 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 6515 8609
imp 8610 7641
imp 8611 89
imp 7600 1347
imp 6552 7618
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 7627
imp 8619 89
imp 8620 89
imp 8613 8621
imp 8622 89
imp 8623 89
imp 6521 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 6515 8629
imp 8630 6585
imp 8631 89
imp 7283 285
imp 7686 7313
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 7319 6567
imp 6561 8639
imp 8640 89
imp 8638 8641
imp 8642 89
imp 8643 89
imp 8633 8644
imp 8645 89
imp 8646 89
imp 7671 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 6515 8652
imp 8653 7711
imp 8654 89
imp 8655 2966
imp 8632 8656
imp 8612 8657
all 8658
all 8659
* 324 142
= 8661 0
imp 8662 89
* 7616 142
= 8664 0
imp 8665 287
* 4133 532
* 8667 350
= 64 8668
imp 8669 89
imp 7736 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8665 89
imp 8676 6673
imp 6667 8677
imp 8678 89
imp 8675 8679
imp 8680 89
imp 8681 89
imp 8666 8682
imp 8683 89
imp 8684 89
imp 7719 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 6621 8690
imp 8691 7762
imp 8692 89
= 7616 0
imp 8694 1347
= 64 8667
imp 8696 89
imp 6658 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8694 89
imp 8703 6673
imp 6667 8704
imp 8705 89
imp 8702 8706
imp 8707 89
imp 8708 89
imp 8695 8709
imp 8710 89
imp 8711 89
imp 6627 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 6621 8717
imp 8718 6691
imp 8719 89
imp 8720 7831
imp 8693 8721
all 8722
all 8723
all 8724
imp 207 8725
imp 5998 8726
spec 8008 8661 8009
spec 8727 350 8728
= 0 8661
= 673 5952
imp 8731 89
all 8732
imp 8733 89
spec 8019 8661 8020
= 673 532
imp 8736 89
all 8737
imp 8738 89
* 532 5
= 673 8740
imp 8741 89
all 8742
imp 8743 89
imp 686 8744
imp 8739 8745
spec 693 324 4576
spec 8746 142 8747
mp 8016 8748 8287
mp 8299 8749 8339
mp 8734 8735 8750
= 1 5952
refl 8661
law 8753
subst 8752 8661 0 4576 8754
mp 8730 8751 8755
intro 8756
mp 8663 8729 8757
= 0 350
= 673 476
imp 8760 89
all 8761
imp 8762 89
spec 8019 350 8020
= 5206 4107
imp 8765 89
all 8766
imp 8767 89
+ 4112 324
= 17 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8776 89
imp 4103 8777
imp 8778 89
imp 8779 89
imp 303 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
= 349 5228
imp 8789 89
all 8790
imp 8791 89
+ 5233 127
= 17 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
imp 8800 89
imp 5225 8801
imp 8802 89
imp 8803 89
imp 303 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 686
spec 3018 532 4576
spec 8813 350 8814
mp 8788 8815 4576
mp 8763 8764 8816
refl 350
law 8818
subst 2983 350 0 4576 8819
mp 8759 8817 8820
intro 8821
mp 2711 8758 8822
spec 8660 127 8823
spec 8584 1 8824
spec 8479 17 8825
* 8661 350
= 1 8397
+ 4133 4096
= 184 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 498
all 8834
all 8835
+ 2719 4104
s 8837
* 8838 5
s 8839
= 5410 8840
imp 8841 89
all 8842
imp 8843 89
* 1 8840
+ 8845 503
= 17 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8844 8851
imp 8852 89
imp 8853 89
imp 8836 8854
imp 8855 89
imp 8856 89
imp 303 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
+ 532 478
s 8866
+ 8867 1
= 8868 478
imp 8869 89
all 8870
imp 8871 89
imp 8872 7281
= 5489 8866
imp 8874 89
all 8875
imp 8876 89
+ 4104 4133
= 8027 8878
+ 5865 5955
= 184 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 498
all 8885
all 8886
+ 5218 5421
s 8888
* 8889 5
s 8890
= 502 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 350
= 17 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
imp 8904 89
imp 8887 8905
imp 8906 89
imp 8907 89
imp 303 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 8096
imp 8917 89
imp 8918 89
imp 8879 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8877 8933
imp 8934 89
imp 8873 8935
imp 8936 89
+ 478 2719
s 8938
+ 8939 1
= 8940 2719
imp 8941 89
all 8942
imp 8943 89
imp 8944 7283
= 5597 8938
imp 8946 89
all 8947
imp 8948 89
= 8127 8829
+ 5955 6210
= 184 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 498
all 8956
all 8957
+ 5421 5865
s 8959
* 8960 5
s 8961
= 502 8962
imp 8963 89
all 8964
imp 8965 89
* 1 8962
+ 8967 350
= 17 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8966 8973
imp 8974 89
imp 8975 89
imp 8958 8976
imp 8977 89
imp 8978 89
imp 303 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
* 59 4104
= 8988 17
imp 8989 89
imp 604 8990
imp 8991 89
imp 8992 89
imp 8187 8993
imp 8994 89
imp 8995 89
imp 8987 8996
imp 8997 89
imp 8998 89
imp 8950 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 8949 9013
imp 9014 89
imp 8945 9015
imp 9016 89
+ 4096 5218
= 184 9018
imp 9019 89
all 9020
imp 9021 89
imp 9022 498
all 9023
all 9024
s 8878
* 9026 5
s 9027
= 349 9028
imp 9029 89
all 9030
imp 9031 89
* 1 9028
+ 9033 127
= 17 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9032 9039
imp 9040 89
imp 9041 89
imp 9025 9042
imp 9043 89
imp 9044 89
imp 303 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
= 8397 1
imp 9053 9054
imp 7119 9055
imp 8788 9056
imp 9017 9057
+ 8838 1
= 9059 4104
imp 9060 89
all 9061
imp 9062 89
imp 9063 7380
= 5859 8837
imp 9065 89
all 9066
imp 9067 89
+ 5218 127
= 9069 9018
+ 6210 6380
= 184 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 498
all 9076
all 9077
s 8880
* 9079 5
s 9080
= 502 9081
imp 9082 89
all 9083
imp 9084 89
* 1 9081
+ 9086 350
= 17 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
imp 9085 9092
imp 9093 89
imp 9094 89
imp 9078 9095
imp 9096 89
imp 9097 89
imp 303 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
= 541 8138
imp 9107 89
all 9108
imp 9109 89
+ 8143 142
= 17 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9118 89
imp 8135 9119
imp 9120 89
imp 9121 89
imp 303 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
* 59 4133
= 9131 17
imp 9132 89
imp 604 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 9106 9139
imp 9140 89
imp 9141 89
imp 9070 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9068 9156
imp 9157 89
imp 9064 9158
imp 9159 89
= 541 5431
imp 9161 89
all 9162
imp 9163 89
+ 5436 142
= 17 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 9172 89
imp 5428 9173
imp 9174 89
imp 9175 89
imp 303 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
= 184 8888
imp 9185 89
all 9186
imp 9187 89
imp 9188 498
all 9189
all 9190
s 8829
* 9192 5
s 9193
= 349 9194
imp 9195 89
all 9196
imp 9197 89
* 1 9194
+ 9199 127
= 17 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9198 9205
imp 9206 89
imp 9207 89
imp 9191 9208
imp 9209 89
imp 9210 89
imp 303 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
* 5986 5
= 9220 1
imp 9219 9221
imp 9184 9222
imp 7119 9223
imp 9160 9224
all 9225
+ 9026 1
= 9227 4133
imp 9228 89
all 9229
imp 9230 89
imp 9231 7528
= 5946 8878
imp 9233 89
all 9234
imp 9235 89
+ 5421 127
= 9237 8888
+ 6380 6522
= 184 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 498
all 9244
all 9245
s 8951
* 9247 5
s 9248
= 502 9249
imp 9250 89
all 9251
imp 9252 89
* 1 9249
+ 9254 350
= 17 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 9253 9260
imp 9261 89
imp 9262 89
imp 9246 9263
imp 9264 89
imp 9265 89
imp 303 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
= 541 8233
imp 9275 89
all 9276
imp 9277 89
+ 8238 142
= 17 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9278 9284
imp 9285 89
imp 9286 89
imp 8230 9287
imp 9288 89
imp 9289 89
imp 303 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
* 59 4096
= 9299 17
imp 9300 89
imp 604 9301
imp 9302 89
imp 9303 89
imp 9298 9304
imp 9305 89
imp 9306 89
imp 9274 9307
imp 9308 89
imp 9309 89
imp 9238 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9236 9324
imp 9325 89
imp 9232 9326
imp 9327 89
= 541 6337
imp 9329 89
all 9330
imp 9331 89
+ 6342 142
= 17 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9332 9338
imp 9339 89
imp 9340 89
imp 6334 9341
imp 9342 89
imp 9343 89
imp 303 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
= 184 8959
imp 9353 89
all 9354
imp 9355 89
imp 9356 498
all 9357
all 9358
s 9018
* 9360 5
s 9361
= 349 9362
imp 9363 89
all 9364
imp 9365 89
* 1 9362
+ 9367 127
= 17 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9366 9373
imp 9374 89
imp 9375 89
imp 9359 9376
imp 9377 89
imp 9378 89
imp 303 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
* 478 17
* 9388 5
= 9389 1
imp 9387 9390
imp 9352 9391
imp 5456 9392
imp 9328 9393
all 9394
all 9395
+ 9192 1
= 9397 4096
imp 9398 89
all 9399
imp 9400 89
imp 9401 287
= 6203 8829
imp 9403 89
all 9404
imp 9405 89
+ 5865 127
= 9407 8959
+ 6522 6628
= 184 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 498
all 9414
all 9415
s 9071
* 9417 5
s 9418
= 502 9419
imp 9420 89
all 9421
imp 9422 89
* 1 9419
+ 9424 350
= 17 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9423 9430
imp 9431 89
imp 9432 89
imp 9416 9433
imp 9434 89
imp 9435 89
imp 303 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
= 184 6628
imp 9445 89
all 9446
imp 9447 89
imp 9448 498
all 9449
all 9450
s 6380
* 9452 5
s 9453
= 541 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 142
= 17 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
imp 9467 89
imp 9451 9468
imp 9469 89
imp 9470 89
imp 303 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 4307
imp 9480 89
imp 9481 89
imp 9444 9482
imp 9483 89
imp 9484 89
imp 9408 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9406 9499
imp 9500 89
imp 9402 9501
imp 9502 89
= 502 6337
imp 9504 89
all 9505
imp 9506 89
+ 6342 350
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 89
imp 6334 9516
imp 9517 89
imp 9518 89
imp 303 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
= 349 8891
imp 9528 89
all 9529
imp 9530 89
+ 8896 127
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9539 89
imp 8887 9540
imp 9541 89
imp 9542 89
imp 303 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 4418
imp 8087 9552
imp 9527 9553
imp 9503 9554
all 9555
all 9556
all 9557
+ 4096 350
s 9559
+ 9560 1
= 9561 350
imp 9562 89
all 9563
imp 9564 89
imp 9565 287
= 1895 9559
imp 9567 89
all 9568
imp 9569 89
+ 5865 324
= 4228 9571
+ 6628 4104
= 184 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 498
all 9578
all 9579
+ 6380 478
s 9581
* 9582 5
s 9583
= 502 9584
imp 9585 89
all 9586
imp 9587 89
* 1 9584
+ 9589 350
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9588 9595
imp 9596 89
imp 9597 89
imp 9580 9598
imp 9599 89
imp 9600 89
imp 303 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 4310
imp 9610 89
imp 9611 89
imp 9572 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9570 9626
imp 9627 89
imp 9566 9628
imp 9629 89
= 502 6479
imp 9631 89
all 9632
imp 9633 89
+ 6484 350
= 17 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
imp 9642 89
imp 6476 9643
imp 9644 89
imp 9645 89
imp 303 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
+ 5955 503
= 184 9655
imp 9656 89
all 9657
imp 9658 89
imp 9659 498
all 9660
all 9661
+ 5421 304
s 9663
* 9664 5
s 9665
= 349 9666
imp 9667 89
all 9668
imp 9669 89
* 1 9666
+ 9671 127
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9670 9677
imp 9678 89
imp 9679 89
imp 9662 9680
imp 9681 89
imp 9682 89
imp 303 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 4418
imp 4379 9692
imp 9654 9693
imp 9630 9694
all 9695
all 9696
all 9697
all 9698
spec 4427 503 4576
spec 9699 532 9700
spec 9558 324 9701
spec 9396 142 9702
spec 9226 350 9703
spec 9058 476 9704
= 7 2719
imp 9706 89
all 9707
imp 9708 89
imp 9709 7283
= 5597 5
imp 9711 89
all 9712
imp 9713 89
= 8127 142
= 502 1849
imp 9716 89
all 9717
imp 9718 89
+ 1854 350
= 17 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 9727 89
imp 2244 9728
imp 9729 89
imp 9730 89
imp 303 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 8996
imp 9740 89
imp 9741 89
imp 9715 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9714 9756
imp 9757 89
imp 9710 9758
imp 9759 89
+ 503 532
= 2719 1
+ 1 478
= 5489 9763
spec 15 532 4576
spec 9764 503 9765
= 1 6857
refl 4380
law 9768
subst 9767 4380 478 4576 9769
subst 9762 4380 9761 9766 9770
subst 9760 478 9761 9771 4576
mp 8937 9705 9772
mp 8324 9773 4576
mp 8788 9774 4576
imp 934 498
all 9776
all 9777
+ 3098 1
* 348 5
s 9780
= 9779 9781
imp 9782 89
all 9783
imp 9784 89
* 1 9781
+ 9786 532
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
imp 9794 89
imp 9778 9795
imp 9796 89
imp 9797 89
imp 303 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
subst 9806 478 9761 9771 4576
mp 8865 9775 9807
refl 8827
law 9809
subst 8828 8827 476 9808 9810
subst 6288 476 8827 9811 4576
mp 8425 8826 9812
mp 6024 9813 4576
mp 8396 9814 4576
subst 7173 42 6165 8356 9815
refl 127
law 9817
subst 2256 127 6165 9816 9818
subst 6167 127 246 7172 9819
+ 324 42
= 6071 9821
imp 6207 1976
imp 536 6226
all 9824
all 9825
imp 9826 3032
imp 9827 89
imp 9828 89
imp 303 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 1495
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 6271
imp 9843 89
imp 9844 89
imp 3052 9845
imp 9846 89
imp 9847 89
imp 9823 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 6202 9853
imp 6284 287
imp 9855 89
imp 9854 9856
imp 9857 89
imp 9858 89
imp 8812 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
+ 4274 1
= 9865 6301
imp 9866 89
all 9867
imp 9868 89
+ 6806 1
= 9870 478
imp 9871 89
all 9872
imp 9873 89
* 4133 51
+ 9875 1
= 9876 2719
imp 9877 89
all 9878
imp 9879 89
= 6295 6316
imp 9881 89
all 9882
imp 9883 89
imp 6191 6446
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 256
imp 9884 9890
imp 9880 9891
imp 5997 9892
imp 6202 9893
= 6459 4104
imp 9895 89
all 9896
imp 9897 89
= 6322 6465
imp 9899 89
all 9900
imp 9901 89
imp 6362 6588
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 258
imp 9902 9908
imp 9898 9909
imp 4100 9910
imp 6373 9911
all 9912
spec 6706 532 6707
spec 9913 51 9914
spec 9894 17 9915
mp 5945 9916 4576
mp 5904 9917 6745
= 9870 4104
imp 9919 89
all 9920
imp 9921 89
= 9876 4133
imp 9923 89
all 9924
imp 9925 89
= 9876 5
imp 9927 89
all 9928
imp 9929 89
imp 6720 9930
imp 9926 9931
* 4096 51
+ 9933 1
= 9934 17
imp 9935 89
all 9936
imp 9937 89
= 9934 5
imp 9939 89
all 9940
imp 9941 89
imp 123 9942
imp 9938 9943
all 9944
spec 140 6804 4576
spec 9945 2719 9946
spec 9932 532 9947
= 6804 2719
= 6806 1
imp 9950 9930
spec 125 6804 4576
spec 9951 2719 9952
mp 9949 9953 6812
mp 9922 9948 9954
= 5489 478
imp 9956 89
all 9957
imp 9958 89
imp 9714 6720
imp 6905 9960
= 6203 17
imp 9962 89
all 9963
imp 9964 89
= 6203 5
imp 9966 89
all 9967
imp 9968 89
imp 123 9969
imp 9965 9970
all 9971
spec 140 2719 4576
spec 9972 532 9973
spec 9961 532 9974
mp 6901 9975 4576
= 532 532
= 478 1
imp 9978 9714
spec 125 532 4576
spec 9979 532 9980
refl 532
law 9982
mp 9977 9981 9983
mp 9959 9976 9984
mp 6901 9955 9985
mp 9874 9918 9986
= 6295 5
imp 9988 89
all 9989
imp 9990 89
* 246 2719
* 246 4104
= 9993 1
= 1 6301
subst 9995 6791 6790 6854 6852
= 9993 7087
refl 9992
law 9998
subst 9997 246 6800 6850 9999
subst 9994 7035 6790 7071 10000
subst 9994 6790 6791 9996 10001
+ 9993 1
= 10003 478
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
* 246 4133
+ 10009 1
= 10010 5
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
= 7 10009
imp 10016 89
all 10017
imp 10018 89
imp 10015 10019
spec 427 9992 4576
spec 10020 532 10021
= 6295 2719
imp 10023 89
all 10024
imp 10025 89
spec 196 478 4576
+ 6963 1
= 10028 2719
imp 10029 89
all 10030
imp 10031 89
= 6295 6963
imp 10033 89
all 10034
imp 10035 89
* 4431 4133
= 6322 10037
imp 10038 89
all 10039
imp 10040 89
+ 10037 1
= 10042 5
imp 10043 89
all 10044
imp 10045 89
imp 10046 6960
imp 10041 10047
= 6464 5
imp 10049 89
all 10050
imp 10051 89
imp 123 10052
imp 8221 10053
all 10054
spec 140 4274 4576
spec 10055 6961 10056
spec 10048 478 10057
mp 10036 10058 4576
+ 9993 4104
+ 10060 1
= 10061 2719
imp 10062 89
all 10063
imp 10064 89
= 10028 10060
imp 10066 89
all 10067
imp 10068 89
+ 10009 4133
= 10042 10070
imp 10071 89
all 10072
imp 10073 89
+ 10070 1
= 10075 5
imp 10076 89
all 10077
imp 10078 89
imp 10079 10046
imp 10074 10080
* 4431 4096
+ 10082 1
= 10083 17
imp 10084 89
all 10085
imp 10086 89
= 10083 5
imp 10088 89
all 10089
imp 10090 89
imp 123 10091
imp 10087 10092
all 10093
+ 9992 2719
spec 140 6961 4576
spec 10094 10095 10096
spec 10081 478 10097
= 6961 10095
imp 6964 10046
spec 125 6961 4576
spec 10100 10095 10101
= 1 10060
= 10060 1
+ 6790 2719
+ 4104 5859
= 6752 10106
+ 4133 5
+ 10108 1
+ 4133 8
= 10109 10110
all 10111
spec 23 2719 4576
spec 10112 2719 10113
spec 10107 2719 10114
+ 1 4104
= 10060 10116
refl 10095
law 10118
subst 10117 9992 6790 10001 10119
subst 10104 10105 6965 10115 10120
subst 10103 10095 6965 10121 10119
subst 6964 6965 10095 10122 7092
mp 10099 10102 10123
mp 10069 10098 10124
= 10061 6857
imp 10126 89
all 10127
imp 10128 89
= 10075 4238
imp 10130 89
all 10131
imp 10132 89
imp 6875 10079
imp 10133 10134
* 246 4096
+ 10136 4096
+ 10137 1
= 10138 17
imp 10139 89
all 10140
imp 10141 89
= 10138 5
imp 10143 89
all 10144
imp 10145 89
imp 123 10146
imp 10142 10147
all 10148
spec 140 10095 4576
spec 10149 4380 10150
spec 10135 478 10151
= 10010 2719
imp 10153 89
all 10154
imp 10155 89
= 10075 6906
imp 10157 89
all 10158
imp 10159 89
imp 6720 10160
imp 10156 10161
+ 10136 1
= 10163 4104
imp 10164 89
all 10165
imp 10166 89
+ 10136 17
+ 10168 1
= 10169 6919
imp 10170 89
all 10171
imp 10172 89
imp 123 10173
imp 10167 10174
all 10175
* 246 5218
+ 10177 1
= 10178 127
imp 10179 89
all 10180
imp 10181 89
+ 10177 17
+ 10183 1
= 10184 150
imp 10185 89
all 10186
imp 10187 89
imp 123 10188
imp 10182 10189
all 10190
all 10191
spec 159 9992 4576
spec 10192 532 10193
spec 10176 2719 10194
spec 10162 503 10195
mp 10007 10196 4576
mp 6897 10197 4576
mp 10129 10152 10198
mp 6862 10199 6953
mp 10065 10125 10200
mp 10032 10059 10201
mp 10026 10027 10202
intro 10203
mp 10008 10022 10204
subst 9991 9992 6791 10002 10205
mp 9869 9987 10206
imp 8396 89
imp 8788 10208
imp 10209 89
spec 9862 350 4576
mp 8788 4576 4576
mp 8396 10212 4576
intro 10213
mp 10210 10211 10214
intro 10215
mp 9864 10207 10216
refl 17
law 10218
subst 1471 17 51 10217 10219
+ 324 673
= 6071 10221
imp 6207 287
imp 1843 6226
all 10224
all 10225
imp 10226 1863
imp 10227 89
imp 10228 89
imp 303 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 1495
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 6271
imp 10243 89
imp 10244 89
imp 2264 10245
imp 10246 89
imp 10247 89
imp 10223 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 6202 10253
imp 6284 1347
imp 10255 89
imp 10254 10256
imp 10257 89
imp 10258 89
imp 8335 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
= 9779 6301
imp 10265 89
all 10266
imp 10267 89
= 9870 532
imp 10269 89
all 10270
imp 10271 89
= 9876 478
imp 10273 89
all 10274
imp 10275 89
= 9865 6316
imp 10277 89
all 10278
imp 10279 89
imp 8812 6446
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 256
imp 10280 10286
imp 10276 10287
imp 5997 10288
imp 6202 10289
= 6459 2719
imp 10291 89
all 10292
imp 10293 89
= 6295 6465
imp 10295 89
all 10296
imp 10297 89
imp 6191 6588
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 258
imp 10298 10304
imp 10294 10305
imp 4100 10306
imp 6373 10307
all 10308
spec 6706 503 6707
spec 10309 51 10310
spec 10290 5 10311
mp 5945 10312 4576
mp 5904 10313 6745
spec 9932 503 9947
mp 9922 10315 9954
= 5313 532
imp 10317 89
all 10318
imp 10319 89
= 5946 478
imp 10321 89
all 10322
imp 10323 89
= 5489 5
imp 10325 89
all 10326
imp 10327 89
imp 10328 6720
imp 10324 10329
spec 9972 503 9973
spec 10330 503 10331
mp 6897 10332 4576
= 503 503
= 532 1
imp 10335 10328
spec 125 503 4576
spec 10336 503 10337
refl 503
law 10339
mp 10334 10338 10340
mp 10320 10333 10341
mp 6897 10316 10342
mp 10272 10314 10343
= 9865 5
imp 10345 89
all 10346
imp 10347 89
= 10003 532
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
spec 10020 503 10021
+ 4104 9993
+ 10355 1
= 10356 2719
imp 10357 89
all 10358
imp 10359 89
= 10028 10355
imp 10361 89
all 10362
imp 10363 89
+ 4133 10009
= 10042 10365
imp 10366 89
all 10367
imp 10368 89
+ 10365 1
= 10370 5
imp 10371 89
all 10372
imp 10373 89
imp 10374 10046
imp 10369 10375
+ 2719 9992
spec 10094 10377 10096
spec 10376 478 10378
= 6961 10377
spec 10100 10377 10101
= 1 10355
= 10355 5859
refl 10377
law 10384
subst 10383 9992 6790 10001 10385
subst 10382 10377 6965 10386 10385
subst 6964 6965 10377 10387 7092
mp 10380 10381 10388
mp 10364 10379 10389
= 10356 6857
imp 10391 89
all 10392
imp 10393 89
= 10370 4238
imp 10395 89
all 10396
imp 10397 89
imp 6875 10374
imp 10398 10399
+ 4096 10136
+ 10401 1
= 10402 17
imp 10403 89
all 10404
imp 10405 89
= 10402 5
imp 10407 89
all 10408
imp 10409 89
imp 123 10410
imp 10406 10411
all 10412
spec 140 10377 4576
spec 10413 4380 10414
spec 10400 478 10415
= 10370 6906
imp 10417 89
all 10418
imp 10419 89
imp 10014 10420
imp 6905 10421
spec 6926 9992 6942
spec 10422 503 10423
mp 6901 10424 4576
mp 10352 10425 4576
mp 10394 10416 10426
mp 6862 10427 6953
mp 10360 10390 10428
mp 10032 10059 10429
mp 10026 10027 10430
intro 10431
mp 10353 10354 10432
subst 10348 9992 6791 10002 10433
mp 10268 10344 10434
imp 7280 89
imp 8324 10436
imp 10437 89
spec 10262 142 4576
mp 8324 4576 4576
mp 7280 10440 4576
intro 10441
mp 10438 10439 10442
intro 10443
mp 10264 10435 10444
refl 5
law 10446
subst 274 5 51 10445 10447
+ 51 304
+ 51 10449
+ 304 6800
+ 324 6800
= 1 10452
= 10452 1
+ 304 51
+ 51 10455
+ 324 51
+ 51 10457
= 10458 673
spec 7194 51 7195
refl 10456
law 10461
subst 10459 10455 10449 10460 10462
+ 51 4993
= 10221 10464
spec 7206 51 7207
spec 10465 51 10466
subst 10454 10456 10450 10463 10467
refl 10451
law 10469
subst 10453 10451 10450 10468 10470
= 6071 4993
subst 10472 246 6800 6850 6144
subst 6139 10451 10450 10468 10473
subst 6139 10450 10451 10471 10474
subst 10222 51 5 10448 10475
subst 9822 51 17 10220 10476
subst 6139 6165 246 9820 10477
mp 6163 6164 10478
mp 6154 6162 10479
= 246 6073
= 246 1
imp 10482 251
spec 125 246 4576
spec 10483 6073 10484
= 1 6073
= 6073 1
+ 0 6800
spec 3 6800 4576
= 6073 2
refl 6073
law 10491
subst 10490 246 6800 6850 10492
subst 10487 10488 6800 10489 10493
subst 10486 6073 6800 10494 10492
subst 10482 6800 6073 10495 6850
mp 10481 10485 10496
mp 6150 10480 10497
mp 6077 6146 10498
mp 6077 6104 10499
mp 6069 6070 10500
intro 10501
+ 478 0
+ 10503 1
= 10504 6857
imp 10505 89
all 10506
imp 10507 89
= 5489 10503
imp 10509 89
all 10510
imp 10511 89
+ 2719 0
= 5597 10513
imp 10514 89
all 10515
imp 10516 89
+ 10513 1
= 10518 5
imp 10519 89
all 10520
imp 10521 89
imp 10522 9714
imp 10517 10523
= 5859 17
imp 10525 89
all 10526
imp 10527 89
= 5859 5
imp 10529 89
all 10530
imp 10531 89
imp 123 10532
imp 10528 10533
all 10534
+ 532 0
spec 140 532 4576
spec 10535 10536 10537
spec 10524 4380 10538
= 532 10536
spec 9979 10536 9980
= 1 10503
add0 532
law 10543
refl 10536
law 10545
subst 10542 10536 532 10544 10546
mp 10540 10541 10547
mp 10512 10539 10548
= 6858 6857
imp 10550 89
all 10551
imp 10552 89
= 10518 4238
imp 10554 89
all 10555
imp 10556 89
imp 6875 10522
imp 10557 10558
+ 4104 0
+ 10560 1
= 10561 17
imp 10562 89
all 10563
imp 10564 89
= 10561 5
imp 10566 89
all 10567
imp 10568 89
imp 123 10569
imp 10565 10570
all 10571
spec 140 10536 4576
spec 10572 4380 10573
spec 10559 4380 10574
= 2 532
imp 10576 89
all 10577
imp 10578 89
= 5597 2719
imp 10580 89
all 10581
imp 10582 89
= 10518 6906
imp 10584 89
all 10585
imp 10586 89
imp 112 10587
imp 10583 10588
= 5859 4104
imp 10590 89
all 10591
imp 10592 89
+ 4104 17
+ 10594 1
= 10595 6919
imp 10596 89
all 10597
imp 10598 89
imp 123 10599
imp 10593 10600
all 10601
= 5946 127
imp 10603 89
all 10604
imp 10605 89
+ 4133 17
+ 10607 1
= 10608 150
imp 10609 89
all 10610
imp 10611 89
imp 123 10612
imp 10606 10613
all 10614
all 10615
spec 159 532 4576
spec 10616 532 10617
spec 10602 0 10618
spec 10589 503 10619
spec 107 532 4576
mp 9959 10620 10621
spec 112 503 4576
mp 10579 10622 10623
mp 10508 10575 10624
= 4380 4380
spec 6950 4380 6951
mp 10626 10627 9769
mp 10553 10625 10628
mp 10508 10549 10629
subst 9714 4380 478 4576 10630
mp 6065 10502 10631
mp 6061 4576 10632
intro 10633
gen 10634
mp 6026 6060 10635
intro 10636
dne 10637
mp 5934 4576 10638
intro 10639
gen 10640
mp 5932 5933 10641
intro 10642
dne 10643
mp 2710 4576 10644
intro 10645
gen 10646
mp 5846 5847 10647
intro 10648
dne 10649
mp 1976 4576 10650
intro 10651
gen 10652
mp 5795 5822 10653
intro 10654
dne 10655
mp 287 4576 10656
intro 10657
gen 10658
mp 5770 5771 10659
intro 10660
dne 10661
mp 1347 4576 10662
intro 10663
gen 10664
mp 5770 5771 10665
intro 10666
dne 10667
mp 285 4576 10668
intro 10669
gen 10670
mp 5770 5771 10671
intro 10672
dne 10673
intro 10674
intro 10675
gen 10676
gen 10677
intro 10678
intro 10679
intro 10680
intro 10681
intro 10682
intro 10683
gen 10684
gen 10685
gen 10686
gen 10687
mp 4571 5768 10688
intro 10689
* 2492 17
= 10691 1
* 69 127
* 784 142
= 10694 1
* 5 17
* 10696 127
+ 142 350
+ 350 142
= 10698 10699
+ 2825 1
= 10701 476
imp 10702 89
all 10703
imp 10704 89
imp 10705 1976
= 1970 2824
imp 10707 89
all 10708
imp 10709 89
= 4094 4380
+ 4096 4133
= 184 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 498
all 10717
all 10718
+ 4104 2719
s 10720
* 10721 5
s 10722
= 502 10723
imp 10724 89
all 10725
imp 10726 89
* 1 10723
+ 10728 350
= 17 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10727 10734
imp 10735 89
imp 10736 89
imp 10719 10737
imp 10738 89
imp 10739 89
imp 303 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 4177
imp 10749 89
imp 10750 89
imp 10711 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10710 10765
imp 10766 89
imp 10706 10767
imp 10768 89
+ 350 476
= 10770 4216
= 184 6857
imp 10772 89
all 10773
imp 10774 89
imp 10775 498
all 10776
all 10777
s 2816
* 10779 5
s 10780
= 541 10781
imp 10782 89
all 10783
imp 10784 89
* 1 10781
+ 10786 142
= 17 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 10785 10792
imp 10793 89
imp 10794 89
imp 10778 10795
imp 10796 89
imp 10797 89
imp 303 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 501 6242
imp 10807 89
imp 10808 89
imp 303 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
* 70 142
= 10818 5
imp 10817 10819
imp 4355 10820
imp 10806 10821
imp 10771 10822
imp 10769 10823
+ 4389 1
= 10825 304
imp 10826 89
all 10827
imp 10828 89
imp 10829 2710
= 2712 4388
imp 10831 89
all 10832
imp 10833 89
= 5216 6857
+ 5218 4096
= 184 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 498
all 10841
all 10842
s 4230
* 10844 5
s 10845
= 502 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 350
= 17 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
imp 10859 89
imp 10843 10860
imp 10861 89
imp 10862 89
imp 303 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
* 59 503
= 10872 17
imp 10873 89
imp 604 10874
imp 10875 89
imp 10876 89
imp 5277 10877
imp 10878 89
imp 10879 89
imp 10871 10880
imp 10881 89
imp 10882 89
imp 10835 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10834 10897
imp 10898 89
imp 10830 10899
imp 10900 89
+ 476 304
= 10902 2824
= 184 4238
imp 10904 89
all 10905
imp 10906 89
imp 10907 498
all 10908
all 10909
s 4380
* 10911 5
s 10912
= 502 10913
imp 10914 89
all 10915
imp 10916 89
* 1 10913
+ 10918 350
= 17 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
imp 10926 89
imp 10910 10927
imp 10928 89
imp 10929 89
imp 303 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 4478 8498
imp 10939 89
imp 10940 89
imp 303 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 4507
imp 4756 10950
imp 10938 10951
imp 10903 10952
imp 10901 10953
all 10954
+ 10779 1
= 10956 324
imp 10957 89
all 10958
imp 10959 89
imp 10960 5934
= 4993 2816
imp 10962 89
all 10963
imp 10964 89
+ 478 127
= 10966 4238
+ 5421 5218
= 184 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 498
all 10973
all 10974
s 10712
* 10976 5
s 10977
= 502 10978
imp 10979 89
all 10980
imp 10981 89
* 1 10978
+ 10983 350
= 17 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10982 10989
imp 10990 89
imp 10991 89
imp 10975 10992
imp 10993 89
imp 10994 89
imp 303 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
= 541 5228
imp 11004 89
all 11005
imp 11006 89
+ 5233 142
= 17 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 89
imp 5225 11016
imp 11017 89
imp 11018 89
imp 303 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
* 59 532
= 11028 17
imp 11029 89
imp 604 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 89
imp 11003 11036
imp 11037 89
imp 11038 89
imp 10967 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 10965 11053
imp 11054 89
imp 10961 11055
imp 11056 89
+ 304 324
= 11058 4388
= 184 10720
imp 11060 89
all 11061
imp 11062 89
imp 11063 498
all 11064
all 11065
s 6857
* 11067 5
s 11068
= 502 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 350
= 17 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 11082 89
imp 11066 11083
imp 11084 89
imp 11085 89
imp 303 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
= 349 4276
imp 11095 89
all 11096
imp 11097 89
+ 4281 127
= 17 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11098 11104
imp 11105 89
imp 11106 89
imp 4273 11107
imp 11108 89
imp 11109 89
imp 303 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 4933
imp 4505 11119
imp 11094 11120
imp 11059 11121
imp 11057 11122
all 11123
all 11124
+ 10911 1
= 11126 503
imp 11127 89
all 11128
imp 11129 89
imp 11130 6061
= 5102 4380
imp 11132 89
all 11133
imp 11134 89
+ 2719 127
= 11136 10720
+ 5865 5421
= 184 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 498
all 11143
all 11144
s 10836
* 11146 5
s 11147
= 502 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 350
= 17 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
imp 11161 89
imp 11145 11162
imp 11163 89
imp 11164 89
imp 303 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
* 59 478
= 11174 17
imp 11175 89
imp 604 11176
imp 11177 89
imp 11178 89
imp 9184 11179
imp 11180 89
imp 11181 89
imp 11173 11182
imp 11183 89
imp 11184 89
imp 11137 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11135 11199
imp 11200 89
imp 11131 11201
imp 11202 89
imp 604 4303
imp 4301 11204
imp 4266 11205
imp 4229 11206
imp 11203 11207
all 11208
all 11209
all 11210
+ 11067 1
= 11212 532
imp 11213 89
all 11214
imp 11215 89
imp 11216 1976
= 5313 6857
imp 11218 89
all 11219
imp 11220 89
+ 4104 127
= 11222 4230
+ 5955 5865
= 184 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 498
all 11229
all 11230
s 10968
* 11232 5
s 11233
= 502 11234
imp 11235 89
all 11236
imp 11237 89
* 1 11234
+ 11239 350
= 17 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11238 11245
imp 11246 89
imp 11247 89
imp 11231 11248
imp 11249 89
imp 11250 89
imp 303 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 9352 4174
imp 11260 89
imp 11261 89
imp 11259 11262
imp 11263 89
imp 11264 89
imp 11223 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11221 11279
imp 11280 89
imp 11217 11281
imp 11282 89
imp 4168 4199
imp 10748 11284
imp 10711 11285
imp 11283 11286
all 11287
all 11288
all 11289
all 11290
+ 4239 1
= 11292 476
imp 11293 89
all 11294
imp 11295 89
imp 11296 1976
= 1970 4238
imp 11298 89
all 11299
imp 11300 89
= 4094 10712
+ 6210 5955
= 184 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 498
all 11308
all 11309
s 11138
* 11311 5
s 11312
= 502 11313
imp 11314 89
all 11315
imp 11316 89
* 1 11313
+ 11318 350
= 17 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11317 11324
imp 11325 89
imp 11326 89
imp 11310 11327
imp 11328 89
imp 11329 89
imp 303 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 4177
imp 11339 89
imp 11340 89
imp 11302 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11301 11355
imp 11356 89
imp 11297 11357
imp 11358 89
= 475 6857
imp 10871 4200
imp 11360 11361
imp 11359 11362
all 11363
all 11364
all 11365
all 11366
all 11367
spec 4209 10699 4576
spec 11368 142 11369
spec 11291 127 11370
spec 11211 350 11371
spec 11125 1 11372
spec 10955 5 11373
spec 10824 17 11374
mp 4331 11375 4576
= 1 4216
+ 1 476
= 1970 11378
spec 15 350 4576
spec 11379 142 11380
refl 10699
law 11382
subst 11377 10699 10698 11381 11383
mp 10700 11376 11384
mp 4416 11385 4576
mp 4379 11386 4576
mp 4355 11387 4576
* 5 2620
* 2620 142
= 1 11390
* 2620 1
* 17 391
= 11392 11393
* 163 1
* 127 59
= 11395 11396
all 11397
spec 86 5 4576
spec 11398 17 11399
spec 11394 127 11400
refl 10697
law 11402
subst 11391 10697 11389 11401 11403
= 10694 3404
= 391 1653
spec 66 17 4576
spec 11406 5 11407
refl 10693
law 11409
subst 11405 69 10696 11408 11410
subst 10695 10697 11389 11401 11411
subst 10695 11389 10697 11404 11412
subst 10695 10697 1 11388 11413
= 1 10694
subst 11415 10693 11389 11412 11410
* 2620 5
* 127 142
* 11418 17
= 11419 1
* 5 127
* 17 11421
* 127 2615
= 11423 1
* 127 70
= 1788 11425
* 2429 1
* 142 59
= 11427 11428
all 11429
spec 86 17 4576
spec 11430 5 11431
spec 11426 127 11432
subst 11415 10693 11422 11433 11410
subst 11424 10693 10697 11411 11434
subst 11424 10697 11389 11401 11435
* 17 163
* 127 161
= 11438 391
= 1391 3404
spec 66 127 4576
spec 11440 5 11441
refl 11437
law 11443
subst 11439 163 11421 11442 11444
* 11418 1
* 127 1391
= 11446 11447
spec 11430 127 11431
spec 11448 5 11449
subst 11420 11437 11422 11445 11450
subst 11420 11422 11389 11436 11451
= 10691 1916
spec 11440 17 11441
refl 4417
law 11455
subst 11453 784 2620 11454 11456
subst 10692 11417 11389 11452 11457
subst 10692 11389 10693 11416 11458
subst 10692 10693 1 11414 11459
intro 11460
intro 11461
intro 11462
intro 11463
gen 11464
gen 11465
gen 11466
gen 11467
gen 11468
gen 11469
mp 4428 10690 11470
intro 11471
imp 2255 89
all 11473
spec 1228 127 4576
imp 604 89
all 11476
spec 1228 17 4576
imp 8295 89
= 2 350
imp 11480 89
all 11481
imp 11482 89
imp 8018 686
imp 112 11484
spec 225 0 4576
spec 11485 142 11486
spec 112 142 4576
mp 11483 11487 11488
= 0 17
spec 8019 17 8020
imp 10949 686
spec 3018 476 4576
spec 11492 17 11493
mp 531 11494 4576
mp 916 11491 11495
subst 1471 17 0 4576 10219
mp 11490 11496 11497
intro 11498
= 127 1
= 82 0
* 69 0
= 11502 1
* 64 0
mul0 64
law 11505
* 1 0
= 11502 11507
= 70 1916
spec 66 5 4576
spec 11509 1 11510
* 59 0
refl 11512
law 11513
subst 11508 59 64 11511 11514
subst 11503 11504 0 11506 11515
subst 11501 0 142 8343 11516
* 69 350
= 1 11518
imp 5210 2710
imp 5253 10880
imp 11521 89
imp 11522 89
imp 5217 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 5215 11537
imp 11538 89
imp 11520 11539
imp 11540 89
= 1720 304
= 4811 4480
imp 11543 89
all 11544
imp 11545 89
+ 4485 476
= 17 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11546 11552
imp 11553 89
imp 11554 89
imp 4478 11555
imp 11556 89
imp 11557 89
imp 303 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
* 70 350
= 11567 127
imp 2255 11568
imp 531 11569
imp 11566 11570
imp 11542 11571
imp 11541 11572
= 5410 324
imp 11574 89
all 11575
imp 11576 89
imp 11577 5934
= 4993 503
imp 11579 89
all 11580
imp 11581 89
= 10966 2719
imp 5456 11036
imp 11584 89
imp 11585 89
imp 11583 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11582 11600
imp 11601 89
imp 11578 11602
imp 11603 89
= 3415 324
= 4084 4276
imp 11606 89
all 11607
imp 11608 89
+ 4281 304
= 17 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11609 11615
imp 11616 89
imp 11617 89
imp 4273 11618
imp 11619 89
imp 11620 89
imp 303 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
= 4932 142
imp 3043 11630
imp 4505 11631
imp 11629 11632
imp 11605 11633
imp 11604 11634
all 11635
= 9779 503
imp 11637 89
all 11638
imp 11639 89
imp 11640 6061
= 5102 532
imp 11642 89
all 11643
imp 11644 89
= 11136 4104
imp 9527 11182
imp 11647 89
imp 11648 89
imp 11646 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11645 11663
imp 11664 89
imp 11641 11665
imp 11666 89
= 1709 503
imp 10817 4303
imp 4301 11669
imp 4845 11670
imp 11668 11671
imp 11667 11672
all 11673
all 11674
= 9865 532
imp 11676 89
all 11677
imp 11678 89
imp 11679 7281
= 5313 478
imp 11681 89
all 11682
imp 11683 89
= 11222 4133
imp 9352 8093
imp 11686 89
imp 11687 89
imp 9654 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11684 11705
imp 11706 89
imp 11680 11707
imp 11708 89
imp 604 4170
imp 4168 11710
imp 4132 11711
imp 4095 11712
imp 11709 11713
all 11714
all 11715
all 11716
imp 8025 1976
imp 8087 4174
imp 11719 89
imp 11720 89
imp 8063 11721
imp 11722 89
imp 11723 89
imp 8028 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 6065 11738
imp 11739 89
imp 11718 11740
imp 11741 89
imp 5277 4199
imp 5253 11743
imp 5217 11744
imp 11742 11745
all 11746
all 11747
all 11748
all 11749
= 6322 476
imp 11751 89
all 11752
imp 11753 89
imp 11754 1976
= 1970 4104
imp 11756 89
all 11757
imp 11758 89
= 4094 5218
imp 8163 4177
imp 11761 89
imp 11762 89
imp 11760 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11759 11777
imp 11778 89
imp 11755 11779
imp 11780 89
= 475 2719
imp 5456 4200
imp 11782 11783
imp 11781 11784
all 11785
all 11786
all 11787
all 11788
all 11789
spec 4209 476 4576
spec 11790 350 11791
spec 11750 142 11792
spec 11717 127 11793
spec 11675 17 11794
spec 11636 5 11795
spec 11573 1 11796
mp 4198 11797 4576
mp 477 11798 4576
mp 531 11799 4576
mp 569 11800 4576
mp 604 11801 4576
refl 605
law 11803
subst 11519 605 17 11802 11804
subst 11500 605 0 11517 11805
mp 1347 11499 11806
intro 11807
refl 0
law 11809
subst 206 0 142 4576 11810
mp 1976 11808 11811
intro 11812
mp 11479 11489 11813
mp 8299 4576 11814
intro 11815
gen 11816
mp 11477 11478 11817
intro 11818
dne 11819
mp 795 4576 11820
intro 11821
gen 11822
mp 11474 11475 11823
intro 11824
dne 11825
mp 916 4576 11826
intro 11827
gen 11828
mp 11474 11475 11829
intro 11830
dne 11831
mp 682 4576 11832
intro 11833
gen 11834
mp 473 4576 11835
intro 11836
dne 11837
intro 11838
intro 11839
gen 11840
gen 11841
gen 11842
mp 4215 11472 11843
intro 11844
mp 4195 4576 4576
intro 11846
intro 11847
mp 4197 4576 11848
intro 11849
dne 11850
spec 4091 127 4576
mp 477 11852 4576
intro 11853
mp 4093 11851 11854
= 11518 127
* 784 476
= 11857 142
* 2492 304
= 11859 350
* 2813 324
= 11861 476
* 2854 503
= 11863 1
= 5410 4107
imp 11865 89
all 11866
imp 11867 89
+ 4112 503
= 17 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11868 11874
imp 11875 89
imp 11876 89
imp 4103 11877
imp 11878 89
imp 11879 89
imp 303 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
= 9779 5228
imp 11889 89
all 11890
imp 11891 89
+ 5233 532
= 17 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11892 11898
imp 11899 89
imp 11900 89
imp 5225 11901
imp 11902 89
imp 11903 89
imp 303 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
= 304 1
imp 8812 11913
imp 11912 11914
imp 6191 119
imp 9184 11916
all 11917
spec 2240 532 4576
spec 11918 476 11919
spec 11915 17 11920
mp 11888 11921 4576
mp 4132 11922 4576
refl 476
law 11924
subst 2703 476 17 11923 11925
* 1 350
* 11927 503
= 11928 127
= 5206 4143
imp 11930 89
all 11931
imp 11932 89
+ 4148 324
= 17 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11933 11939
imp 11940 89
imp 11941 89
imp 4140 11942
imp 11943 89
imp 11944 89
imp 303 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
= 476 1
imp 8335 11954
imp 11888 11955
imp 8812 119
imp 11027 11957
all 11958
spec 2240 503 4576
spec 11959 350 11960
spec 11956 5 11961
mp 11953 11962 4576
mp 4168 11963 4576
subst 2983 350 5 11964 8819
* 70 503
= 11966 127
= 4084 4480
imp 11968 89
all 11969
imp 11970 89
+ 4485 304
= 17 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11971 11977
imp 11978 89
imp 11979 89
imp 4478 11980
imp 11981 89
imp 11982 89
imp 303 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
= 5206 4276
imp 11992 89
all 11993
imp 11994 89
+ 4281 324
= 17 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11995 12001
imp 12002 89
imp 12003 89
imp 4273 12004
imp 12005 89
imp 12006 89
imp 303 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
= 350 1
imp 11118 12016
imp 12015 12017
imp 4140 7300
imp 12019 89
imp 12020 89
imp 303 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 119
imp 4168 12030
all 12031
spec 2240 304 4576
spec 12032 142 12033
spec 12018 1 12034
mp 11991 12035 4576
= 541 9781
imp 12037 89
all 12038
imp 12039 89
+ 9786 142
= 17 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12040 12046
imp 12047 89
imp 12048 89
imp 9778 12049
imp 12050 89
imp 12051 89
imp 303 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
= 4094 3407
+ 1 142
= 12062 7193
= 142 324
imp 12063 12064
+ 1 350
= 12066 13
= 350 5
imp 12067 12068
all 12069
spec 46 127 4576
spec 12070 304 12071
spec 12065 503 12072
+ 532 142
= 12074 1
+ 532 324
= 1 12076
refl 3407
law 12078
subst 12077 3407 532 4576 12079
subst 12075 532 3407 12080 4576
mp 12061 12073 12081
subst 12060 127 304 12082 4576
mp 10949 12036 12083
subst 3044 142 1 12084 8342
subst 11967 1 142 12085 4576
subst 11929 5 350 11965 12086
subst 11864 17 476 11926 12087
intro 12088
mp 4170 4576 4576
intro 12090
intro 12091
mp 4172 4576 12092
intro 12093
dne 12094
mp 4170 12089 12095
intro 12096
mp 604 4576 4576
intro 12098
intro 12099
mp 4172 4576 12100
intro 12101
dne 12102
mp 604 12097 12103
intro 12104
mp 4173 4576 4576
intro 12106
intro 12107
mp 4175 4576 12108
intro 12109
dne 12110
mp 4173 12105 12111
intro 12112
mp 4168 4576 4576
intro 12114
intro 12115
mp 4175 4576 12116
intro 12117
dne 12118
mp 4168 12113 12119
intro 12120
mp 4176 4576 4576
intro 12122
intro 12123
mp 4178 4576 12124
intro 12125
dne 12126
mp 4176 12121 12127
intro 12128
mp 4132 4576 4576
intro 12130
intro 12131
mp 4178 4576 12132
intro 12133
dne 12134
mp 4132 12129 12135
intro 12136
mp 4179 4576 4576
intro 12138
intro 12139
mp 4181 4576 12140
intro 12141
dne 12142
mp 4179 12137 12143
intro 12144
mp 4095 4576 4576
intro 12146
intro 12147
mp 4181 4576 12148
intro 12149
dne 12150
mp 4095 12145 12151
intro 12152
mp 4182 12153 4576
mp 11862 4576 12154
intro 12155
gen 12156
mp 4184 4576 12157
intro 12158
dne 12159
mp 11860 4576 12160
intro 12161
gen 12162
mp 4187 4576 12163
intro 12164
dne 12165
mp 11858 4576 12166
intro 12167
gen 12168
mp 4190 4576 12169
intro 12170
dne 12171
mp 11856 4576 12172
intro 12173
gen 12174
mp 4193 11855 12175
intro 12176
dne 12177
intro 12178
intro 12179
intro 12180
intro 12181
intro 12182
gen 12183
gen 12184
gen 12185
gen 12186
gen 12187
gen 12188
gen 12189
mp 4210 11845 12190
intro 12191
imp 1976 206
= 7 476
imp 12194 89
all 12195
imp 12196 89
+ 2397 1
= 12198 142
imp 12199 89
imp 12197 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 8299 12205
imp 12206 89
imp 12193 12207
imp 12208 89
imp 12209 89
all 12210
= 1426 350
imp 12212 89
imp 846 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 682 12218
imp 12219 89
imp 1461 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
spec 1469 17 4576
spec 12225 127 12226
imp 4997 1347
imp 573 5014
all 12229
all 12230
imp 12231 593
imp 12232 89
imp 12233 89
imp 303 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 1495
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 1501 5043
imp 5037 12248
imp 12249 89
imp 12247 12250
imp 12251 89
imp 12252 89
imp 1479 12253
imp 12254 89
imp 12255 89
imp 12228 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 2709 12261
imp 5059 285
imp 12263 89
imp 12262 12264
imp 12265 89
imp 12266 89
imp 2214 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
spec 1531 1 4576
spec 1530 142 12275
= 17 127
= 42 142
imp 2255 12267
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
= 541 476
imp 12284 89
all 12285
imp 12286 89
= 502 304
imp 12288 89
all 12289
imp 12290 89
imp 5106 1347
imp 573 5123
all 12293
all 12294
imp 12295 593
imp 12296 89
imp 12297 89
imp 303 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 1495
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 1501 5152
imp 5146 12312
imp 12313 89
imp 12311 12314
imp 12315 89
imp 12316 89
imp 1479 12317
imp 12318 89
imp 12319 89
imp 12292 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 5101 12325
imp 5168 285
imp 12327 89
imp 12326 12328
imp 12329 89
imp 12330 89
imp 3043 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 206
imp 12291 12337
imp 5317 1347
imp 573 5334
all 12340
all 12341
imp 12342 593
imp 12343 89
imp 12344 89
imp 303 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 1495
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 1501 5363
imp 5357 12359
imp 12360 89
imp 12358 12361
imp 12362 89
imp 12363 89
imp 1479 12364
imp 12365 89
imp 12366 89
imp 12339 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 5312 12372
imp 5379 285
imp 12374 89
imp 12373 12375
imp 12376 89
imp 12377 89
imp 2214 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 206
imp 573 12384
all 12385
spec 3997 350 4576
spec 12386 127 12387
spec 12338 1 12388
mp 12287 12389 4576
imp 5106 287
imp 1843 5123
all 12392
all 12393
imp 12394 1863
imp 12395 89
imp 12396 89
imp 303 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 1495
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 12314
imp 12411 89
imp 12412 89
imp 2264 12413
imp 12414 89
imp 12415 89
imp 12391 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 5101 12421
imp 5168 1347
imp 12423 89
imp 12422 12424
imp 12425 89
imp 12426 89
imp 1184 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
= 7 304
imp 12433 89
all 12434
imp 12435 89
* 476 17
+ 12437 1
= 12438 350
imp 12439 89
imp 12436 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 8763 12445
imp 12446 89
imp 3522 12447
imp 12448 89
* 476 540
= 502 12450
imp 12451 89
all 12452
imp 12453 89
* 476 142
+ 12455 1
= 12456 350
imp 12457 89
all 12458
imp 12459 89
= 673 304
imp 12461 89
all 12462
imp 12463 89
* 304 350
+ 12465 1
= 12466 476
imp 12467 89
all 12468
imp 12469 89
* 304 351
= 4811 12471
imp 12472 89
all 12473
imp 12474 89
imp 5934 206
= 7 324
imp 12477 89
all 12478
imp 12479 89
* 304 5
+ 12481 1
= 12482 476
imp 12483 89
imp 12480 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12464 12489
imp 12490 89
imp 12476 12491
imp 12492 89
imp 12493 2256
imp 12475 12494
imp 12470 12495
imp 12464 12496
= 673 324
imp 12498 89
all 12499
imp 12500 89
* 324 17
+ 12502 1
= 12503 304
imp 12504 89
all 12505
imp 12506 89
* 324 183
= 4084 12508
imp 12509 89
all 12510
imp 12511 89
imp 6061 206
= 7 503
imp 12514 89
all 12515
imp 12516 89
* 324 5
+ 12518 1
= 12519 304
imp 12520 89
imp 12517 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12501 12526
imp 12527 89
imp 12513 12528
imp 12529 89
imp 12530 258
imp 12512 12531
imp 12507 12532
imp 12501 12533
all 12534
* 503 17
+ 12536 1
= 12537 127
imp 12538 89
all 12539
imp 12540 89
* 503 183
= 349 12542
imp 12543 89
all 12544
imp 12545 89
imp 7281 206
= 7 532
imp 12548 89
all 12549
imp 12550 89
* 503 5
+ 12552 1
= 12553 127
imp 12554 89
imp 12551 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 8016 12560
imp 12561 89
imp 12547 12562
imp 12563 89
imp 12564 258
imp 12546 12565
imp 12541 12566
imp 8016 12567
all 12568
all 12569
spec 4073 350 4576
spec 12570 142 12571
spec 12535 127 12572
spec 12497 5 12573
= 673 246
imp 12575 89
all 12576
imp 12577 89
imp 251 686
imp 12578 12579
imp 123 686
imp 682 12581
all 12582
spec 140 51 4576
spec 12583 246 12584
spec 12580 350 12585
= 2 51
imp 12587 89
all 12588
imp 12589 89
imp 112 677
spec 190 0 4576
spec 12591 51 12592
spec 112 51 4576
mp 12590 12593 12594
mp 12578 12586 12595
mp 2018 4576 4576
intro 12597
intro 12598
mp 2988 4576 12599
intro 12600
dne 12601
mp 2018 12596 12602
mp 8763 12574 12603
mp 12460 12604 4576
mp 12454 12605 4576
mp 12449 12606 4576
subst 12432 5 127 12607 4576
mp 12283 12390 12608
refl 1
law 12610
subst 258 1 0 12609 12611
= 2 142
subst 274 5 127 12607 10447
spec 3 127 4576
subst 12613 127 5 12614 12615
subst 12278 0 1 12612 12616
imp 4997 1976
imp 536 5014
all 12619
all 12620
imp 12621 3032
imp 12622 89
imp 12623 89
imp 303 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 1495
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 12250
imp 12638 89
imp 12639 89
imp 3052 12640
imp 12641 89
imp 12642 89
imp 12618 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 2709 12648
imp 5059 287
imp 12650 89
imp 12649 12651
imp 12652 89
imp 12653 89
imp 3043 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 5106 2710
imp 482 5123
all 12661
all 12662
imp 12663 6242
imp 12664 89
imp 12665 89
imp 303 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 1495
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 12314
imp 12680 89
imp 12681 89
imp 6209 12682
imp 12683 89
imp 12684 89
imp 12660 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 5101 12690
imp 5168 1976
imp 12692 89
imp 12691 12693
imp 12694 89
imp 12695 89
imp 10817 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 604 12331
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
= 127 42
imp 12706 12707
imp 12701 12708
imp 5317 287
imp 1843 5334
all 12711
all 12712
imp 12713 1863
imp 12714 89
imp 12715 89
imp 303 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 1495
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 12361
imp 12730 89
imp 12731 89
imp 2264 12732
imp 12733 89
imp 12734 89
imp 12710 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 5312 12740
imp 5379 1347
imp 12742 89
imp 12741 12743
imp 12744 89
imp 12745 89
imp 10949 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 2255 12378
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 3540
imp 12751 12757
all 12758
imp 5493 287
imp 1843 5510
all 12761
all 12762
imp 12763 1863
imp 12764 89
imp 12765 89
imp 303 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 1495
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 1501 5539
imp 5533 12780
imp 12781 89
imp 12779 12782
imp 12783 89
imp 12784 89
imp 2264 12785
imp 12786 89
imp 12787 89
imp 12760 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 5488 12793
imp 5555 1347
imp 12795 89
imp 12794 12796
imp 12797 89
imp 12798 89
imp 11118 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 5493 1347
imp 573 5510
all 12806
all 12807
imp 12808 593
imp 12809 89
imp 12810 89
imp 303 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 1495
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 12782
imp 12825 89
imp 12826 89
imp 1479 12827
imp 12828 89
imp 12829 89
imp 12805 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 5488 12835
imp 5555 285
imp 12837 89
imp 12836 12838
imp 12839 89
imp 12840 89
imp 604 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 3829
imp 12804 12847
all 12848
all 12849
imp 12493 12850
imp 2709 12851
= 12519 17
imp 12853 89
imp 12517 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12501 12859
imp 12860 89
imp 12513 12861
imp 12862 89
imp 5601 287
imp 1843 5618
all 12865
all 12866
imp 12867 1863
imp 12868 89
imp 12869 89
imp 303 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 1495
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 1501 5647
imp 5641 12884
imp 12885 89
imp 12883 12886
imp 12887 89
imp 12888 89
imp 2264 12889
imp 12890 89
imp 12891 89
imp 12864 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 5596 12897
imp 5663 1347
imp 12899 89
imp 12898 12900
imp 12901 89
imp 12902 89
imp 2255 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 5601 1347
imp 573 5618
all 12910
all 12911
imp 12912 593
imp 12913 89
imp 12914 89
imp 303 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 1495
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 12886
imp 12929 89
imp 12930 89
imp 1479 12931
imp 12932 89
imp 12933 89
imp 12909 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 5596 12939
imp 5663 285
imp 12941 89
imp 12940 12942
imp 12943 89
imp 12944 89
imp 604 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12950 3829
imp 12908 12951
all 12952
all 12953
imp 12863 12954
imp 5101 12955
all 12956
spec 3867 350 4576
spec 12957 142 12958
spec 12852 5 12959
mp 2989 12960 4576
mp 12449 12961 4576
spec 12759 17 12962
spec 12709 1 12963
mp 12659 12964 4576
mp 12272 12965 4576
subst 11500 13 127 12617 12966
mp 12277 4576 12967
intro 12968
gen 12969
mp 12274 12276 12970
intro 12971
dne 12972
mp 2544 4576 12973
intro 12974
gen 12975
mp 12211 12227 12976
intro 12977
dne 12978
intro 12979
intro 12980
intro 12981
intro 12982
intro 12983
gen 12984
gen 12985
gen 12986
gen 12987
mp 4083 12192 12988
intro 12989
spec 229 1 4576
spec 228 5 12991
= 349 5
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 12997 720
spec 4001 5 4576
spec 12998 1 12999
= 349 127
imp 13001 89
all 13002
imp 13003 89
spec 196 17 4576
+ 4050 1
= 13006 127
imp 13007 89
all 13008
imp 13009 89
* 350 348
= 541 13011
imp 13012 89
all 13013
imp 13014 89
+ 13011 1
= 13016 5
imp 13017 89
all 13018
imp 13019 89
= 541 5
imp 13021 89
all 13022
imp 13023 89
imp 13020 13024
imp 13015 13025
= 502 17
imp 13027 89
all 13028
imp 13029 89
imp 123 4810
imp 13030 13031
all 13032
* 127 6
spec 140 183 4576
spec 13033 13034 13035
spec 13026 17 13036
mp 4054 13037 4576
imp 201 13010
imp 13010 201
imp 13040 89
imp 13039 13041
* 350 17
+ 13043 1
= 13044 142
imp 13045 89
imp 12197 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 8299 13051
imp 13052 89
imp 2038 13053
imp 13054 89
all 12200
imp 13056 89
imp 219 13057
imp 13057 219
imp 13059 89
imp 13058 13060
imp 13061 89
imp 13055 13062
imp 8299 13063
* 476 5
+ 13065 1
= 13066 350
imp 13067 89
all 13068
imp 13069 89
imp 219 13070
imp 13070 219
imp 13072 89
imp 13071 13073
imp 13074 89
imp 12449 13075
imp 8763 13076
all 13077
= 1444 476
imp 13079 89
imp 1443 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 916 13085
imp 13086 89
imp 1348 13087
imp 13088 89
= 3838 476
imp 13090 89
all 13091
imp 13092 89
imp 219 13093
imp 13093 219
imp 13095 89
imp 13094 13096
imp 13097 89
imp 13089 13098
imp 916 13099
all 13100
all 13101
spec 4044 17 4576
spec 13102 127 13103
spec 13078 1 13104
spec 13064 6 13105
mp 795 13106 4576
mp 4066 13107 4576
mp 13039 4576 4576
intro 13109
intro 13110
mp 13042 13108 13111
intro 13112
dne 13113
mp 201 13114 4576
mp 13010 13038 13115
mp 13004 13005 13116
intro 13117
mp 3999 13000 13118
mp 219 12992 13119
imp 123 4049
imp 4049 123
imp 13122 89
imp 13121 13123
spec 13064 5 13105
mp 795 13125 4576
mp 4066 13126 4576
mp 13122 4576 4576
intro 13128
intro 13129
mp 13124 13127 13130
intro 13131
dne 13132
mp 4049 13133 4576
mp 123 13120 13134
intro 13135
intro 13136
intro 13137
intro 13138
gen 13139
gen 13140
gen 13141
gen 13142
mp 4074 12990 13143
intro 13144
all 1446
imp 13146 89
= 3838 784
imp 13148 89
all 13149
imp 13150 89
= 162 2492
imp 13152 89
all 13153
imp 13154 89
+ 2492 1
= 13156 5
imp 13157 89
all 13158
imp 13159 89
= 162 5
imp 13161 89
all 13162
imp 13163 89
imp 13160 13164
imp 13155 13165
+ 1717 1
= 13167 17
imp 13168 89
all 13169
imp 13170 89
= 13167 5
imp 13172 89
all 13173
imp 13174 89
imp 123 13175
imp 13171 13176
all 13177
spec 140 70 4576
spec 13178 69 13179
spec 13166 127 13180
= 128 127
imp 13182 89
all 13183
imp 13184 89
= 143 142
imp 13186 89
all 13187
imp 13188 89
= 162 2429
imp 13190 89
all 13191
imp 13192 89
imp 123 13193
imp 13189 13194
= 1895 350
imp 13196 89
all 13197
imp 13198 89
= 13044 2397
imp 13200 89
all 13201
imp 13202 89
imp 123 13203
imp 13199 13204
all 13205
= 1970 127
imp 13207 89
all 13208
imp 13209 89
= 12438 163
imp 13211 89
all 13212
imp 13213 89
imp 123 13214
imp 13210 13215
all 13216
all 13217
spec 172 17 4576
spec 13218 17 13219
spec 13206 1 13220
spec 13195 5 13221
spec 107 17 4576
mp 13185 13222 13223
mp 219 13224 4576
mp 13151 13181 13225
imp 2506 89
all 13227
imp 13228 89
imp 795 13229
imp 13230 89
imp 4055 13231
imp 13232 89
all 2504
imp 13234 89
imp 13233 13235
= 1426 476
imp 13237 89
imp 846 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 682 13243
imp 13244 89
imp 1461 13245
imp 13246 89
all 13238
imp 13248 89
imp 13247 13249
all 13250
spec 4007 127 4576
spec 13251 17 13252
spec 13236 5 13253
mp 1455 13254 4576
mp 13147 13226 13255
intro 13256
mp 4035 4576 13257
= 541 142
imp 13259 89
all 13260
imp 13261 89
spec 196 127 4576
= 541 163
imp 13264 89
all 13265
imp 13266 89
= 502 161
imp 13268 89
all 13269
imp 13270 89
imp 13164 4810
imp 13271 13272
= 4811 5
imp 13274 89
all 13275
imp 13276 89
imp 123 13277
imp 4815 13278
all 13279
spec 140 348 4576
spec 13280 70 13281
spec 13273 127 13282
* 127 183
+ 13284 1
= 13285 163
imp 13286 89
all 13287
imp 13288 89
= 541 13284
imp 13290 89
all 13291
imp 13292 89
* 142 348
= 502 13294
imp 13295 89
all 13296
imp 13297 89
+ 13294 1
= 13299 5
imp 13300 89
all 13301
imp 13302 89
imp 13303 4810
imp 13298 13304
spec 13280 4021 13281
spec 13305 70 13306
* 142 6
= 502 13308
imp 13309 89
all 13310
imp 13311 89
imp 13233 13312
imp 795 13313
= 4811 4021
imp 13315 89
all 13316
imp 13317 89
imp 13247 13318
imp 682 13319
all 13320
spec 4029 127 4576
spec 13321 17 13322
spec 13314 5 13323
mp 916 13324 4576
mp 1455 13325 4576
mp 13293 13307 13326
= 13299 2429
imp 13328 89
all 13329
imp 13330 89
imp 12996 13331
imp 13189 13332
spec 13206 6 13220
spec 13333 1 13334
mp 13185 13335 13223
imp 219 89
spec 427 1 4576
spec 426 5 13338
mp 13337 13339 4576
mp 201 13336 13340
mp 13289 13327 13341
mp 13267 13283 13342
mp 4034 13343 4576
mp 13262 13263 13344
intro 13345
dne 13346
intro 13347
mp 4036 13258 13348
intro 13349
intro 13350
intro 13351
gen 13352
gen 13353
gen 13354
gen 13355
mp 4045 13145 13356
intro 13357
mp 1462 4576 4576
intro 13359
intro 13360
mp 1464 4576 13361
intro 13362
dne 13363
mp 682 13364 4576
+ 5 784
s 13366
+ 13367 1
= 13368 13284
imp 13369 89
all 13370
imp 13371 89
= 541 13367
imp 13373 89
all 13374
imp 13375 89
+ 17 2492
s 13377
= 502 13378
imp 13379 89
all 13380
imp 13381 89
+ 13378 1
= 13383 5
imp 13384 89
all 13385
imp 13386 89
imp 13387 4810
imp 13382 13388
+ 1 69
s 13390
spec 13280 13391 13281
spec 13389 4021 13392
= 348 13391
= 540 1
imp 13395 4810
spec 125 348 4576
spec 13396 13391 13397
= 540 208
= 868 1
+ 1 10696
= 1 13366
= 13366 8
refl 13390
law 13404
subst 13403 69 10696 11408 13405
subst 13402 13390 13401 13406 13405
+ 10696 1
+ 2620 1
+ 1 2620
= 13409 13410
spec 15 10696 4576
spec 13411 1 13412
= 868 13
refl 1426
law 13415
subst 13414 69 10696 11408 13416
subst 13400 13408 13401 13413 13417
subst 13400 13401 13390 13407 13418
= 1 868
subst 13420 1426 127 4576 13416
subst 7173 1426 13390 13419 13421
refl 348
law 13423
subst 13399 127 13390 13422 13424
mp 13394 13398 13425
mp 13376 13393 13426
+ 127 784
+ 13428 1
= 13429 13284
imp 13430 89
all 13431
imp 13432 89
= 13368 13428
imp 13434 89
all 13435
imp 13436 89
+ 142 2492
= 13383 13438
imp 13439 89
all 13440
imp 13441 89
+ 13438 1
= 13443 5
imp 13444 89
all 13445
imp 13446 89
imp 13447 13387
imp 13442 13448
+ 127 2813
s 13450
+ 13451 1
= 13452 17
imp 13453 89
all 13454
imp 13455 89
= 13452 5
imp 13457 89
all 13458
imp 13459 89
imp 123 13460
imp 13456 13461
all 13462
+ 17 69
spec 140 13391 4576
spec 13463 13464 13465
spec 13449 4021 13466
= 1444 784
imp 13468 89
all 13469
imp 13470 89
+ 142 5
= 13383 13472
imp 13473 89
all 13474
imp 13475 89
imp 13160 13476
imp 2549 13477
s 2810
+ 13479 1
= 13480 898
imp 13481 89
all 13482
imp 13483 89
imp 123 13484
imp 2491 13485
all 13486
spec 4019 1 4576
spec 4018 17 13488
spec 13487 69 13489
spec 13478 69 13490
mp 846 13491 4576
spec 107 69 4576
mp 13471 13492 13493
mp 13437 13467 13494
= 13464 4021
= 13428 1
imp 13497 13447
spec 125 13464 4576
spec 13498 4021 13499
+ 10696 17
= 1 13284
= 13284 1
* 17 6995
+ 51 17
* 127 13505
= 13506 1
+ 17 10696
spec 7212 10696 7213
* 17 51
+ 13510 69
* 127 51
+ 13512 784
= 13513 1
= 13428 128
refl 13464
law 13516
subst 13515 69 10696 11408 13517
+ 1 784
= 13513 13519
spec 53 17 4576
refl 13511
law 13522
subst 13520 13510 17 13521 13523
subst 13514 13464 13508 13518 13524
* 127 673
+ 13512 391
= 13526 13527
* 142 8
+ 2429 1391
= 13529 13530
all 13531
spec 74 17 4576
spec 13532 51 13533
spec 13528 5 13534
subst 13507 13511 13508 13525 13535
subst 13507 13508 13501 13509 13536
= 13284 391
= 183 1
+ 5 51
= 25 42
spec 15 5 4576
spec 13541 51 13542
+ 17 51
= 1 13544
= 13544 1
+ 5 0
s 13547
+ 17 0
s 13549
= 13550 208
add0 5
law 13552
refl 13548
law 13554
subst 13551 13547 5 13553 13555
addS 5 0
law 13557
subst 13546 13548 6 13556 13558
refl 13540
law 13560
subst 13545 13540 6 13559 13561
subst 13539 13540 6995 13543 13562
refl 4021
law 13564
subst 13538 6 6995 13563 13565
subst 13503 13504 13501 13537 13566
subst 13502 4021 13501 13567 13565
subst 13497 13508 13501 13509 13518
subst 13497 13501 4021 13568 13569
mp 13496 13500 13570
mp 13433 13495 13571
mp 13372 13427 13572
intro 13573
mp 1427 4576 4576
intro 13575
intro 13576
mp 1429 4576 13577
intro 13578
dne 13579
mp 1427 13574 13580
intro 13581
mp 846 4576 4576
intro 13583
intro 13584
mp 1429 4576 13585
intro 13586
dne 13587
mp 846 13582 13588
intro 13589
mp 1430 13590 4576
mp 13293 4576 13591
intro 13592
gen 13593
mp 1432 13365 13594
intro 13595
dne 13596
intro 13597
intro 13598
gen 13599
gen 13600
gen 13601
mp 4030 13358 13602
intro 13603
+ 540 17
+ 13605 1
= 13606 150
imp 13607 89
all 13608
imp 13609 89
= 4010 13605
imp 13611 89
all 13612
imp 13613 89
s 475
+ 13615 1
+ 351 127
= 13616 13617
imp 13618 89
all 13619
imp 13620 89
+ 13617 1
= 13622 5
imp 13623 89
all 13624
imp 13625 89
= 13616 5
imp 13627 89
all 13628
imp 13629 89
imp 13626 13630
imp 13621 13631
+ 1721 1
= 13633 17
imp 13634 89
all 13635
imp 13636 89
= 13633 5
imp 13638 89
all 13639
imp 13640 89
imp 123 13641
imp 13637 13642
all 13643
+ 348 5
s 150
spec 140 13646 4576
spec 13644 13645 13647
spec 13632 25 13648
= 13646 13645
= 4009 1
imp 13651 13630
spec 125 13646 4576
spec 13652 13645 13653
= 1 13605
s 143
= 541 13656
spec 11 127 4576
spec 13657 5 13658
refl 13645
law 13660
subst 13655 13645 13646 13659 13661
mp 13650 13654 13662
mp 13614 13649 13663
= 13622 13472
imp 13665 89
all 13666
imp 13667 89
imp 136 13668
imp 4440 13669
+ 577 17
+ 13671 1
= 13672 898
imp 13673 89
all 13674
imp 13675 89
imp 123 13676
imp 4965 13677
all 13678
= 4084 127
imp 13680 89
all 13681
imp 13682 89
+ 1847 17
+ 13684 1
= 13685 150
imp 13686 89
all 13687
imp 13688 89
imp 123 13689
imp 13683 13690
all 13691
all 13692
spec 159 348 4576
spec 13693 17 13694
spec 13679 5 13695
spec 13670 1 13696
mp 1264 13697 4576
mp 123 13698 4576
mp 13610 13664 13699
intro 13700
intro 13701
gen 13702
gen 13703
gen 13704
gen 13705
mp 4020 13604 13706
intro 13707
imp 1545 89
all 13709
imp 285 2256
= 1552 350
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 425 13716
imp 13717 89
imp 682 13718
imp 13719 89
imp 13711 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
spec 1567 17 4576
spec 13725 5 13726
spec 1446 1 4576
= 13156 350
imp 13729 89
imp 2501 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 795 13735
imp 13736 89
imp 1901 13737
imp 13738 89
imp 287 2256
+ 1391 5
= 13741 350
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 1443 13746
imp 13747 89
imp 795 13748
imp 13749 89
imp 13740 13750
imp 13751 89
imp 13752 1445
imp 13739 13753
= 13044 476
imp 13755 89
imp 12197 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 8299 13761
imp 13762 89
imp 2038 13763
imp 13764 89
imp 1976 3044
+ 1834 5
= 13767 476
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 2501 13772
imp 13773 89
imp 8299 13774
imp 13775 89
imp 13766 13776
imp 13777 89
imp 13778 2503
imp 13765 13779
all 13780
= 1444 304
imp 13782 89
imp 1443 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 916 13788
imp 13789 89
imp 1348 13790
imp 13791 89
imp 1347 2983
= 1534 304
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 846 13798
imp 13799 89
imp 916 13800
imp 13801 89
imp 13793 13802
imp 13803 89
imp 13804 13237
imp 13792 13805
all 13806
all 13807
spec 2530 127 4576
spec 13808 17 13809
spec 13781 5 13810
spec 13754 1 13811
mp 1455 13812 4576
mp 1545 13813 4576
mp 1427 13728 13814
intro 13815
mp 13147 4576 13816
intro 13817
gen 13818
mp 13710 13727 13819
intro 13820
dne 13821
intro 13822
gen 13823
gen 13824
gen 13825
mp 4008 13708 13826
intro 13827
mp 201 4576 13340
intro 13829
dne 13830
intro 13831
gen 13832
gen 13833
mp 4002 13828 13834
intro 13835
imp 4598 206
imp 3937 13837
imp 4379 4558
all 13839
= 349 142
imp 13841 89
all 13842
imp 13843 89
imp 5028 1380
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 1390 5043
imp 5037 13850
imp 13851 89
imp 13849 13852
imp 13853 89
imp 13854 89
imp 1348 13855
imp 13856 89
imp 13857 89
imp 4998 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 2709 13863
imp 13864 5061
imp 13865 89
imp 13866 206
imp 2236 13867
all 13868
all 13869
imp 2501 13870
spec 3987 127 4576
spec 13871 17 13872
mp 13844 13873 4576
spec 13840 1 13874
spec 13838 5 13875
mp 2214 13876 4576
mp 2316 13877 4576
intro 13878
mp 2316 4576 4576
intro 13880
intro 13881
mp 3989 4576 13882
intro 13883
dne 13884
mp 2316 13879 13885
intro 13886
mp 2214 4576 4576
intro 13888
intro 13889
mp 3989 4576 13890
intro 13891
dne 13892
mp 2214 13887 13893
intro 13894
mp 3990 13895 4576
mp 285 4576 13896
intro 13897
gen 13898
mp 3992 4576 13899
intro 13900
dne 13901
intro 13902
intro 13903
gen 13904
gen 13905
gen 13906
mp 3998 13836 13907
intro 13908
mp 3186 4576 4576
intro 13910
intro 13911
mp 3980 4576 13912
intro 13913
dne 13914
mp 2285 13915 4576
mp 206 4576 13916
intro 13917
imp 2052 380
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 390 2064
imp 2018 13924
imp 13925 89
imp 13923 13926
imp 13927 89
imp 13928 89
imp 288 13929
imp 13930 89
imp 13931 89
imp 2037 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 3050 13937
imp 13938 3731
imp 13939 89
imp 13940 206
= 1391 17
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 273 89
imp 13947 4645
spec 3207 5 4576
spec 13948 127 13949
= 541 350
imp 13951 89
all 13952
imp 13953 89
= 1895 5
imp 13955 89
all 13956
imp 13957 89
imp 13958 13024
imp 13954 13959
spec 13033 127 13035
spec 13960 17 13961
mp 13844 13962 4576
imp 604 1838
all 13964
imp 13965 147
imp 147 13965
imp 13967 89
imp 13966 13968
imp 2255 1577
all 13970
imp 13971 799
imp 799 13971
imp 13973 89
imp 13972 13974
imp 13975 89
imp 264 13976
spec 3958 17 4576
spec 13977 127 13978
mp 2262 13979 4576
mp 13966 4576 4576
intro 13981
intro 13982
mp 13969 13980 13983
intro 13984
dne 13985
imp 576 3485
imp 13987 89
imp 13988 89
imp 303 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
= 4811 1849
imp 13998 89
all 13999
imp 14000 89
+ 1854 476
= 17 14002
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 14001 14007
imp 14008 89
imp 14009 89
imp 2244 14010
imp 14011 89
imp 14012 89
imp 303 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 2255 11500
imp 14021 14022
imp 3043 119
imp 569 14024
all 14025
spec 2240 127 4576
spec 14026 17 14027
spec 14023 1 14028
mp 13997 14029 4576
mp 604 14030 4576
subst 2063 17 1 14031 4576
intro 14032
gen 14033
mp 13965 13986 14034
mp 147 13963 14035
mp 13004 13005 14036
intro 14037
mp 13946 13950 14038
spec 13941 1 14039
mp 3981 14040 4576
mp 206 4576 14041
intro 14042
mp 2285 13918 14043
intro 14044
dne 14045
intro 14046
intro 14047
gen 14048
gen 14049
intro 14050
gen 14051
gen 14052
mp 3988 13909 14053
intro 14054
imp 2214 89
all 14056
spec 1228 5 4576
imp 395 4657
imp 604 14059
imp 1395 1880
imp 1184 14061
all 14062
spec 3888 5 4576
mp 280 14064 4576
spec 14063 17 14065
spec 14060 1 14066
mp 2214 14067 4576
imp 604 395
spec 14069 1 4576
mp 2214 14070 4576
mp 1577 14068 14071
mp 474 4576 14072
intro 14073
gen 14074
mp 14057 14058 14075
intro 14076
dne 14077
intro 14078
mp 3952 4576 14079
imp 1184 1395
all 14081
imp 136 14082
imp 916 14083
spec 3949 5 4576
spec 14084 17 14085
spec 12580 5 12585
spec 117 51 4576
mp 12578 14087 14088
mp 269 4576 4576
intro 14090
intro 14091
mp 279 4576 14092
intro 14093
dne 14094
mp 269 14089 14095
mp 682 14086 14096
mp 474 14097 4576
spec 14069 1 14098
mp 2214 14099 4576
intro 14100
gen 14101
intro 14102
mp 3953 14080 14103
intro 14104
intro 14105
gen 14106
gen 14107
mp 3959 14055 14108
intro 14109
imp 1577 1838
imp 1927 14111
= 2020 17
imp 14113 89
all 14114
imp 14115 89
imp 1577 2063
imp 14116 14117
all 14118
spec 1581 127 4576
spec 14119 1 14120
spec 14112 5 14121
imp 2255 1838
imp 8299 14123
spec 3892 127 4576
spec 14124 1 14125
mp 795 14126 4576
mp 604 14127 4576
mp 1395 14122 14128
imp 604 1577
imp 4379 14130
imp 569 13970
all 14132
imp 4756 3938
all 14134
all 14135
imp 13958 14136
spec 3943 127 4576
spec 14137 17 14138
mp 147 14139 4576
spec 14133 1 14140
spec 14131 5 14141
mp 604 14142 4576
mp 2236 14143 4576
mp 255 14129 14144
mp 13945 4576 14145
intro 14146
gen 14147
mp 11477 11478 14148
intro 14149
dne 14150
intro 14151
gen 14152
intro 14153
intro 14154
gen 14155
gen 14156
mp 3950 14110 14157
intro 14158
+ 503 350
= 184 14160
imp 14161 89
all 14162
imp 14163 89
imp 14164 498
all 14165
all 14166
s 4446
* 14168 5
s 14169
= 541 14170
imp 14171 89
all 14172
imp 14173 89
* 1 14170
+ 14175 142
= 17 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14174 14181
imp 14182 89
imp 14183 89
imp 14167 14184
imp 14185 89
imp 14186 89
imp 303 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
+ 532 476
= 184 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 498
all 14201
all 14202
+ 324 142
s 14204
* 14205 5
s 14206
= 349 14207
imp 14208 89
all 14209
imp 14210 89
* 1 14207
+ 14212 127
= 17 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14211 14218
imp 14219 89
imp 14220 89
imp 14203 14221
imp 14222 89
imp 14223 89
imp 303 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 1395
+ 478 476
= 184 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 498
all 14239
all 14240
+ 503 142
s 14242
* 14243 5
s 14244
= 349 14245
imp 14246 89
all 14247
imp 14248 89
* 1 14245
+ 14250 127
= 17 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14249 14256
imp 14257 89
imp 14258 89
imp 14241 14259
imp 14260 89
imp 14261 89
imp 303 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 1838
all 14271
+ 2719 476
= 184 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 498
all 14278
all 14279
s 12074
* 14281 5
s 14282
= 349 14283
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
imp 303 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 395
all 14309
all 14310
imp 3043 14311
spec 3925 142 4576
spec 14312 17 14313
mp 9739 14314 4576
spec 14272 1 14315
spec 14233 5 14316
= 502 9781
imp 14318 89
all 14319
imp 14320 89
+ 9786 350
= 17 14322
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 14321 14327
imp 14328 89
imp 14329 89
imp 9778 14330
imp 14331 89
imp 14332 89
imp 303 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
= 1 898
refl 143
law 14343
subst 14342 143 127 4576 14344
subst 14341 127 143 14345 4576
mp 14195 14317 14346
mp 698 4576 14347
intro 14348
gen 14349
mp 146 4576 14350
intro 14351
dne 14352
intro 14353
intro 14354
gen 14355
gen 14356
intro 14357
gen 14358
gen 14359
mp 3944 14159 14360
intro 14361
+ 324 577
= 184 14363
imp 14364 89
all 14365
imp 14366 89
imp 14367 498
all 14368
all 14369
+ 476 540
s 14371
* 14372 5
s 14373
= 349 14374
imp 14375 89
all 14376
imp 14377 89
* 1 14374
+ 14379 127
= 17 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
imp 14387 89
imp 14370 14388
imp 14389 89
imp 14390 89
imp 303 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 395
all 14400
imp 3922 14401
all 14402
+ 304 0
= 184 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 498
all 14409
all 14410
+ 350 0
s 14412
* 14413 5
s 14414
= 349 14415
imp 14416 89
all 14417
imp 14418 89
* 1 14415
+ 14420 127
= 17 14421
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 14419 14426
imp 14427 89
imp 14428 89
imp 14411 14429
imp 14430 89
imp 14431 89
imp 303 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 1577
all 14441
ind 3922
imp 2507 395
spec 2634 5 4576
spec 14444 1 14445
imp 604 2507
imp 13997 14447
imp 2255 119
imp 4379 14449
all 14450
spec 2240 17 4576
spec 14451 5 14452
spec 14448 1 14453
mp 2236 14454 4576
add0 17
law 14456
subst 12060 13549 17 14457 4576
mp 2214 14455 14458
mp 119 14446 14459
intro 14460
gen 14461
mp 14442 14443 14462
imp 3411 498
all 14464
all 14465
imp 14466 3432
imp 14467 89
imp 14468 89
imp 303 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
* 4009 1
= 5 14478
imp 14479 89
imp 14477 14480
imp 14481 89
imp 14482 89
all 14483
s 1709
= 184 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 498
all 14490
all 14491
s 1721
* 14493 5
s 14494
= 349 14495
imp 14496 89
all 14497
imp 14498 89
* 1 14495
+ 14500 127
= 17 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 14499 14506
imp 14507 89
imp 14508 89
imp 14492 14509
imp 14510 89
imp 14511 89
imp 303 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
s 3407
= 184 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 498
all 14526
all 14527
s 3416
* 14529 5
s 14530
= 349 14531
imp 14532 89
all 14533
imp 14534 89
* 1 14531
+ 14536 127
= 17 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14535 14542
imp 14543 89
imp 14544 89
imp 14528 14545
imp 14546 89
imp 14547 89
imp 303 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
= 184 12076
imp 14557 89
all 14558
imp 14559 89
imp 14560 498
all 14561
all 14562
* 14485 5
s 14564
= 349 14565
imp 14566 89
all 14567
imp 14568 89
* 1 14565
+ 14570 127
= 17 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14569 14576
imp 14577 89
imp 14578 89
imp 14563 14579
imp 14580 89
imp 14581 89
imp 303 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
* 13615 1
= 5 14591
imp 14592 89
imp 14590 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14556 14598
spec 2224 150 4576
spec 14599 1 14600
+ 127 6
+ 142 183
= 14603 1
+ 51 7174
= 1 4009
+ 7174 51
+ 17 142
+ 14608 51
= 14609 1
+ 51 127
+ 5 14611
+ 17 673
+ 51 25
= 14613 14614
+ 5 128
= 7227 14616
all 14617
spec 34 5 4576
spec 14618 51 14619
spec 14615 127 14620
+ 127 51
+ 5 14622
+ 142 51
+ 17 14624
= 14625 25
= 143 12062
spec 15 127 4576
spec 14627 51 14628
refl 14623
law 14630
subst 14626 14622 14611 14629 14631
+ 14608 1
+ 17 143
= 14633 14634
spec 7229 127 7230
spec 14635 51 14636
subst 14610 14623 14612 14632 14637
subst 14610 14612 14605 14621 14638
s 7174
= 1 14609
+ 7174 0
s 14642
+ 14608 0
s 14644
= 14645 208
add0 7174
law 14647
refl 14643
law 14649
subst 14646 14642 7174 14648 14650
addS 7174 0
law 14652
subst 14610 14643 14640 14651 14653
refl 14607
law 14655
subst 14641 14607 14640 14654 14656
= 4009 208
spec 14627 5 14628
refl 13646
law 14660
subst 14658 150 7174 14659 14661
subst 13651 14640 14607 14657 14662
subst 13651 14607 14605 14639 14663
subst 14606 13646 14605 14664 14661
+ 127 6995
+ 142 13505
= 14667 1
+ 51 150
+ 51 148
= 14670 673
refl 14669
law 14672
subst 14671 150 7174 14659 14673
+ 142 673
+ 51 143
= 14675 14676
+ 350 8
+ 5 1895
= 14678 14679
all 14680
spec 34 127 4576
spec 14681 51 14682
spec 14677 5 14683
subst 14668 14669 14605 14674 14684
= 14603 143
refl 14602
law 14687
subst 14686 6 6995 13563 14688
subst 14604 14666 14605 14685 14689
subst 14604 14605 13646 14665 14690
subst 12060 14602 13646 14691 4576
mp 14520 14601 14692
subst 274 5 14478 4576 10447
* 1 4009
* 5 13615
= 14696 1
+ 1916 3404
+ 1 14698
* 13615 5
= 1 14700
= 14700 1
+ 51 14608
* 14703 1
+ 127 350
+ 51 14705
* 14706 5
= 14707 1
* 14608 1
+ 55 14709
* 14705 5
+ 289 14711
= 14712 1
+ 1 14709
+ 5 14711
= 14715 8
= 14711 1
+ 70 1391
+ 163 2397
= 14719 1
+ 1916 1391
+ 11421 2397
+ 11421 1
= 14722 14723
= 1834 11927
spec 66 142 4576
spec 14725 1 14726
refl 14721
law 14728
subst 14724 1391 3404 14727 14729
+ 1 2397
= 14719 14731
spec 11406 1 11407
refl 14718
law 14734
subst 14732 70 1916 14733 14735
subst 14720 14721 14698 14730 14736
* 14705 1
+ 391 1834
= 14738 14739
* 13472 1
+ 1391 59
= 14741 14742
all 14743
spec 80 17 4576
spec 14744 142 14745
spec 14740 1 14746
subst 14717 14718 14698 14737 14747
refl 14714
law 14749
subst 14716 14709 14698 14748 14750
+ 1 14711
= 14712 14752
spec 56 1 4576
refl 14710
law 14755
subst 14753 55 1 14754 14756
subst 14713 14714 14699 14751 14757
* 14706 1
+ 55 14738
= 14759 14760
spec 7067 14608 7068
spec 14761 1 14762
subst 14708 14710 14699 14758 14763
= 14700 64
= 13615 1
+ 14705 51
= 14767 1
+ 51 142
+ 17 14769
+ 127 673
+ 51 128
= 14771 14772
+ 142 8
+ 5 143
= 14774 14775
all 14776
spec 34 17 4576
spec 14777 51 14778
spec 14773 142 14779
+ 350 51
+ 127 14781
= 14782 128
= 1895 12066
spec 15 142 4576
spec 14784 51 14785
refl 14625
law 14787
subst 14783 14624 14769 14786 14788
+ 14705 1
+ 127 1895
= 14790 14791
+ 13472 1
= 14793 14774
all 14794
spec 23 17 4576
spec 14795 142 14796
spec 14792 51 14797
subst 14768 14625 14770 14789 14798
subst 14768 14770 14703 14780 14799
s 14608
= 1 14767
+ 14705 0
s 14803
= 14804 208
add0 14608
law 14806
refl 14645
law 14808
subst 14805 14644 14608 14807 14809
addS 14608 0
law 14811
subst 14768 14645 14801 14810 14812
refl 14609
law 14814
subst 14802 14609 14801 14813 14815
= 13615 208
spec 14784 17 14785
refl 4009
law 14819
subst 14817 148 14608 14818 14820
subst 14766 14801 14609 14816 14821
subst 14766 14609 14703 14800 14822
refl 14478
law 14824
subst 14765 4009 14703 14823 14825
subst 14702 14704 14699 14764 14826
subst 14701 14478 14699 14827 14825
* 1 14703
* 5 14706
= 14830 1
* 1 14608
+ 52 14832
* 5 51
* 5 14705
+ 14834 14835
= 14836 1
+ 1 14832
+ 5 14835
= 14839 8
* 5 128
+ 11421 59
= 14841 14842
spec 74 1 4576
spec 73 17 14844
spec 14843 142 14845
refl 14838
law 14847
subst 14840 14832 14698 14846 14848
+ 1 14835
= 14836 14850
spec 53 1 4576
refl 14833
law 14853
subst 14851 52 1 14852 14854
subst 14837 14838 14699 14849 14855
* 5 673
+ 14834 59
= 14857 14858
spec 73 51 14844
spec 14859 14608 14860
subst 14831 14833 14699 14856 14861
= 14696 59
refl 14695
law 14864
subst 14863 4009 14703 14823 14865
subst 14697 14829 14699 14862 14866
subst 14697 14699 14478 14828 14867
= 1834 69
imp 14869 89
all 14870
imp 14871 89
imp 1927 14872
= 2020 69
imp 14874 89
all 14875
imp 14876 89
imp 14116 14877
all 14878
spec 705 127 4576
spec 14879 1 14880
spec 14873 4009 14881
imp 14590 1838
spec 14883 1 4576
mp 14477 14884 4576
mp 1395 14882 14885
subst 1838 14695 14478 14868 14886
subst 1838 14478 5 14694 14887
intro 14888
mp 14479 4576 4576
intro 14890
intro 14891
mp 14481 4576 14892
intro 14893
dne 14894
mp 14479 14889 14895
intro 14896
mp 14477 4576 4576
intro 14898
intro 14899
mp 14481 4576 14900
intro 14901
dne 14902
mp 14477 14897 14903
intro 14904
mp 14482 14905 4576
mp 13945 4576 14906
intro 14907
gen 14908
mp 14484 14693 14909
intro 14910
dne 14911
intro 14912
gen 14913
intro 14914
gen 14915
mp 14403 14463 14916
intro 14917
gen 14918
gen 14919
mp 3926 14362 14920
intro 14921
= 17 208
imp 14923 89
all 14924
spec 773 5 4576
mp 682 14926 4576
= 17 58
imp 14928 89
imp 1184 14929
imp 14930 89
imp 14931 89
all 14932
= 184 351
imp 14934 89
all 14935
imp 14936 89
imp 14937 498
all 14938
all 14939
s 348
* 14941 5
s 14942
= 541 14943
imp 14944 89
all 14945
imp 14946 89
* 1 14943
+ 14948 142
= 17 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14947 14954
imp 14955 89
imp 14956 89
imp 14940 14957
imp 14958 89
imp 14959 89
imp 303 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
spec 2224 1 4576
spec 2223 5 14969
subst 14341 17 208 4576 4576
mp 14968 14970 14971
spec 2453 1 4576
= 2429 1
subst 1471 17 58 4576 10219
= 2429 64
refl 391
law 14977
subst 14976 127 6 4576 14978
subst 14974 58 17 14975 14979
mp 695 14973 14980
intro 14981
intro 14982
mp 14928 4576 4576
intro 14984
intro 14985
mp 14930 4576 14986
intro 14987
dne 14988
mp 14928 14983 14989
intro 14990
mp 1184 4576 4576
intro 14992
intro 14993
mp 14930 4576 14994
intro 14995
dne 14996
mp 1184 14991 14997
intro 14998
mp 14931 14999 4576
mp 2455 4576 15000
intro 15001
gen 15002
mp 14933 14972 15003
intro 15004
dne 15005
mp 698 4576 15006
intro 15007
gen 15008
mp 14925 14927 15009
intro 15010
dne 15011
intro 15012
intro 15013
gen 15014
gen 15015
mp 3893 14922 15016
intro 15017
= 128 183
imp 15019 89
all 15020
imp 15021 89
imp 395 15022
imp 2200 15023
all 15024
imp 3886 15025
all 15026
= 25 0
imp 15028 89
all 15029
imp 15030 89
imp 1577 15031
imp 2187 15032
all 15033
ind 3886
= 70 51
imp 15036 89
all 15037
imp 15038 89
spec 3882 5 4576
mp 280 15040 4576
spec 2188 1 4576
mp 2187 15042 4576
subst 395 1 51 15043 4576
mp 15039 15041 15044
intro 15045
dne 15046
intro 15047
intro 15048
gen 15049
mp 15034 15035 15050
= 184 1847
imp 15052 89
all 15053
imp 15054 89
imp 15055 498
all 15056
all 15057
s 351
* 15059 5
s 15060
= 349 15061
imp 15062 89
all 15063
imp 15064 89
* 1 15061
+ 15066 127
= 17 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15065 15072
imp 15073 89
imp 15074 89
imp 15058 15075
imp 15076 89
imp 15077 89
imp 303 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
= 5 739
imp 15087 89
imp 604 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15086 15093
spec 2224 5 4576
spec 15094 1 15095
mp 2200 15096 4576
= 143 348
imp 15098 89
all 15099
imp 15100 89
= 1391 348
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
= 128 348
imp 15107 89
all 15108
imp 15109 89
imp 1050 13958
imp 4890 15111
imp 123 5184
imp 4902 15113
all 15114
spec 140 127 4576
spec 15115 17 15116
spec 15112 183 15117
imp 1838 4890
imp 604 15119
spec 15120 1 4576
mp 2214 15121 4576
= 1391 9780
imp 15123 89
all 15124
imp 15125 89
imp 15126 1395
imp 1395 15126
imp 15128 89
imp 15127 15129
= 59 540
imp 15131 89
all 15132
imp 15133 89
imp 15134 256
imp 803 15135
all 15136
= 59 351
imp 15138 89
all 15139
imp 15140 89
imp 15141 256
imp 255 15142
all 15143
* 540 17
= 59 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 255
imp 255 15149
imp 15151 89
imp 15150 15152
imp 15153 89
imp 15144 15154
= 59 577
imp 15156 89
all 15157
imp 15158 89
imp 15159 256
imp 255 15160
all 15161
* 351 17
= 59 15163
imp 15164 89
all 15165
imp 15166 89
imp 15167 255
imp 255 15167
imp 15169 89
imp 15168 15170
imp 15171 89
imp 15162 15172
all 15173
spec 2685 183 4576
spec 15174 1 15175
spec 15155 127 15176
= 1834 540
imp 15178 89
all 15179
imp 15180 89
mp 3047 4576 4576
intro 15182
intro 15183
mp 3049 4576 15184
intro 15185
dne 15186
spec 3046 1 15187
mp 803 15188 4576
mp 257 15189 4576
subst 15141 1 142 15190 4576
mp 15181 4576 15191
intro 15192
dne 15193
intro 15194
intro 15195
gen 15196
mp 15137 15177 15197
mp 15127 4576 4576
intro 15199
intro 15200
mp 15130 15198 15201
intro 15202
dne 15203
subst 1838 5 2215 4576 4576
mp 15126 15204 15205
mp 1395 15122 15206
mp 147 15118 15207
spec 117 17 4576
mp 15110 15208 15209
mp 15101 4576 15210
intro 15211
= 183 0
imp 15213 89
imp 207 13958
imp 1838 15215
spec 3211 127 4576
spec 15216 183 15217
mp 15105 15218 4576
nz 17
law 15220
mp 15214 15219 15221
mp 15101 4576 15222
intro 15223
mp 15106 15212 15224
intro 15225
dne 15226
intro 15227
mp 2216 4576 4576
intro 15229
intro 15230
mp 2218 4576 15231
intro 15232
dne 15233
mp 2216 15228 15234
intro 15235
mp 2218 4576 13890
intro 15237
dne 15238
mp 2214 15236 15239
intro 15240
mp 2219 15241 4576
mp 15101 4576 15242
intro 15243
gen 15244
mp 2221 15097 15245
intro 15246
dne 15247
intro 15248
intro 15249
gen 15250
intro 15251
gen 15252
mp 15027 15051 15253
intro 15254
gen 15255
mp 3889 15018 15256
intro 15257
= 51 1
imp 15259 89
imp 251 15260
spec 204 51 4576
spec 15261 1 15262
mp 251 4576 4576
intro 15264
intro 15265
mp 263 4576 15266
intro 15267
dne 15268
mp 251 15263 15269
subst 258 1 51 4576 12611
mp 15259 15270 15271
intro 15272
spec 3879 1 4576
mp 2646 15274 4576
mp 256 15273 15275
intro 15276
intro 15277
gen 15278
mp 3883 15258 15279
intro 15280
spec 3877 1 4576
spec 3876 51 15282
mp 2646 15283 4576
spec 97 1 4576
mp 97 15284 15285
intro 15286
gen 15287
mp 3880 15281 15288
intro 15289
imp 720 2507
imp 136 15291
spec 229 5 4576
spec 15292 1 15293
imp 207 136
imp 395 15295
spec 3211 5 4576
spec 15296 1 15297
mp 1577 15298 4576
mp 207 15299 4576
mp 123 15294 15300
spec 3211 1 4576
spec 3210 5 15302
mp 255 15303 4576
mp 1501 15304 4576
mp 219 15301 15305
mp 119 4576 15306
intro 15307
subst 274 5 0 4576 10447
subst 119 0 5 15309 4576
intro 15310
= 48 17
imp 15312 89
all 15313
imp 15314 89
spec 3873 5 4576
subst 273 1 0 4576 4576
mp 15315 15316 15317
mp 285 15311 15318
subst 258 1 5 15319 12611
mp 119 4576 15320
intro 15321
mp 207 15308 15322
intro 15323
dne 15324
mp 119 4576 15325
intro 15326
subst 258 1 0 4576 12611
subst 2507 0 1 15328 4576
intro 15329
spec 3873 1 4576
subst 255 5 0 4576 4576
mp 3872 15331 15332
mp 206 15330 15333
mp 119 4576 15334
intro 15335
mp 1501 15327 15336
intro 15337
dne 15338
intro 15339
intro 15340
gen 15341
gen 15342
mp 3878 15290 15343
intro 15344
spec 49 1 4576
* 0 5
= 1 15347
refl 48
law 15349
subst 15348 48 5 4576 15350
subst 2507 48 0 15346 15351
mp 285 4576 15352
intro 15353
gen 15354
mp 3871 4576 15355
intro 15356
dne 15357
intro 15358
gen 15359
mp 3874 15345 15360
intro 15361
imp 2710 2256
+ 2020 5
= 15364 350
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 12197 15369
imp 15370 89
imp 8763 15371
imp 15372 89
imp 15363 15373
imp 15374 89
imp 15375 89
all 15376
imp 285 3044
= 1552 476
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
imp 425 15383
imp 15384 89
imp 682 15385
imp 15386 89
imp 15378 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
spec 1567 127 4576
spec 15392 142 15393
= 17 7174
* 2719 532
= 184 15396
imp 15397 89
all 15398
imp 15399 89
imp 15400 498
all 15401
all 15402
* 532 324
s 15404
* 15405 5
s 15406
= 349 15407
imp 15408 89
all 15409
imp 15410 89
* 1 15407
+ 15412 127
= 17 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15411 15418
imp 15419 89
imp 15420 89
imp 15403 15421
imp 15422 89
imp 15423 89
imp 303 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 12331
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
* 4104 478
= 184 15440
imp 15441 89
all 15442
imp 15443 89
imp 15444 498
all 15445
all 15446
* 478 503
s 15448
* 15449 5
s 15450
= 349 15451
imp 15452 89
all 15453
imp 15454 89
* 1 15451
+ 15456 127
= 17 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15455 15462
imp 15463 89
imp 15464 89
imp 15447 15465
imp 15466 89
imp 15467 89
imp 303 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 1522
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
spec 1531 1717 4576
spec 15484 350 15485
= 127 14608
imp 5106 1976
imp 536 5123
all 15489
all 15490
imp 15491 3032
imp 15492 89
imp 15493 89
imp 303 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 1495
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 12314
imp 15508 89
imp 15509 89
imp 3052 15510
imp 15511 89
imp 15512 89
imp 15488 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 5101 15518
imp 5168 287
imp 15520 89
imp 15519 15521
imp 15522 89
imp 15523 89
imp 3043 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15476 12746
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 10817 12378
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
= 5 12066
imp 15539 15540
imp 15534 15541
* 4133 2719
= 184 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 498
all 15548
all 15549
s 15396
* 15551 5
s 15552
= 349 15553
imp 15554 89
all 15555
imp 15556 89
* 1 15553
+ 15558 127
= 17 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15557 15564
imp 15565 89
imp 15566 89
imp 15550 15567
imp 15568 89
imp 15569 89
imp 303 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 12799
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 10949 12841
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
= 5 11378
imp 15588 15589
imp 15583 15590
all 15591
* 4096 324
= 184 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 498
all 15598
all 15599
* 4104 476
s 15601
* 15602 5
s 15603
= 349 15604
imp 15605 89
all 15606
imp 15607 89
* 1 15604
+ 15609 127
= 17 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15608 15615
imp 15616 89
imp 15617 89
imp 15600 15618
imp 15619 89
imp 15620 89
imp 303 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 12903
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15634 12951
all 15635
all 15636
spec 3835 476 4576
mp 2709 15638 4576
spec 15637 142 15639
spec 15592 1 15640
spec 15542 17 15641
mp 15437 15642 4576
mp 15529 15643 4576
+ 15396 304
= 184 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 498
all 15650
all 15651
+ 15404 350
s 15653
* 15654 5
s 15655
= 349 15656
imp 15657 89
all 15658
imp 15659 89
* 1 15656
+ 15661 127
= 17 15662
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 15660 15667
imp 15668 89
imp 15669 89
imp 15652 15670
imp 15671 89
imp 15672 89
imp 303 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 12696
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
+ 15440 324
= 184 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 498
all 15692
all 15693
+ 15448 476
s 15695
* 15696 5
s 15697
= 349 15698
imp 15699 89
all 15700
imp 15701 89
* 1 15698
+ 15703 127
= 17 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15702 15709
imp 15710 89
imp 15711 89
imp 15694 15712
imp 15713 89
imp 15714 89
imp 303 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 5317 5934
imp 285 5934
imp 4475 5334
all 15726
all 15727
imp 15728 8498
imp 15729 89
imp 15730 89
imp 303 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 1495
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 12361
imp 15745 89
imp 15746 89
imp 15725 15747
imp 15748 89
imp 15749 89
imp 15724 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 5312 15755
imp 5379 2710
imp 15757 89
imp 15756 15758
imp 15759 89
imp 15760 89
imp 15723 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15476 12378
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 7173
imp 15766 15772
+ 15543 503
= 184 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 498
all 15779
all 15780
s 15645
* 15782 5
s 15783
= 349 15784
imp 15785 89
all 15786
imp 15787 89
* 1 15784
+ 15789 127
= 17 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15788 15795
imp 15796 89
imp 15797 89
imp 15781 15798
imp 15799 89
imp 15800 89
imp 303 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 12799
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15578 12841
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15819 119
imp 15814 15820
all 15821
* 4096 4104
+ 15823 324
= 184 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 498
all 15829
all 15830
+ 15440 476
s 15832
* 15833 5
s 15834
= 349 15835
imp 15836 89
all 15837
imp 15838 89
* 1 15835
+ 15840 127
= 17 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15839 15846
imp 15847 89
imp 15848 89
imp 15831 15849
imp 15850 89
imp 15851 89
imp 303 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 12903
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
= 184 15823
imp 15866 89
all 15867
imp 15868 89
imp 15869 498
all 15870
all 15871
s 15440
* 15873 5
s 15874
= 349 15875
imp 15876 89
all 15877
imp 15878 89
* 1 15875
+ 15880 127
= 17 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15879 15886
imp 15887 89
imp 15888 89
imp 15872 15889
imp 15890 89
imp 15891 89
imp 303 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 12945
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 119
imp 15865 15906
all 15907
all 15908
imp 12480 15909
* 5218 503
+ 15911 324
= 184 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 498
all 15917
all 15918
* 4133 304
+ 15920 476
s 15921
* 15922 5
s 15923
= 349 15924
imp 15925 89
all 15926
imp 15927 89
* 1 15924
+ 15929 127
= 17 15930
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15928 15935
imp 15936 89
imp 15937 89
imp 15919 15938
imp 15939 89
imp 15940 89
imp 303 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 5863 287
imp 1843 5881
all 15951
all 15952
imp 15953 1863
imp 15954 89
imp 15955 89
imp 303 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 1495
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 1501 5910
imp 5904 15970
imp 15971 89
imp 15969 15972
imp 15973 89
imp 15974 89
imp 2264 15975
imp 15976 89
imp 15977 89
imp 15950 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 5858 15983
imp 5926 1347
imp 15985 89
imp 15984 15986
imp 15987 89
imp 15988 89
imp 15949 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
= 184 15911
imp 15995 89
all 15996
imp 15997 89
imp 15998 498
all 15999
all 16000
s 15920
* 16002 5
s 16003
= 349 16004
imp 16005 89
all 16006
imp 16007 89
* 1 16004
+ 16009 127
= 17 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
imp 16017 89
imp 16001 16018
imp 16019 89
imp 16020 89
imp 303 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 5863 1347
imp 573 5881
all 16031
all 16032
imp 16033 593
imp 16034 89
imp 16035 89
imp 303 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 1495
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 15972
imp 16050 89
imp 16051 89
imp 1479 16052
imp 16053 89
imp 16054 89
imp 16030 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 5858 16060
imp 5926 285
imp 16062 89
imp 16061 16063
imp 16064 89
imp 16065 89
imp 16029 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 119
imp 15994 16072
all 16073
all 16074
imp 12517 16075
all 16076
spec 3381 476 4576
spec 16077 142 16078
spec 15910 5 16079
+ 2757 17
= 16081 476
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 308 16086
= 5 350
imp 5934 16088
imp 16087 89
imp 12464 16090
imp 16091 89
imp 16089 16092
mp 16091 4576 4576
intro 16094
intro 16095
mp 16093 4576 16096
intro 16097
dne 16098
spec 12580 476 12585
mp 12578 16100 14088
mp 2698 4576 4576
intro 16102
intro 16103
mp 2708 4576 16104
intro 16105
dne 16106
mp 2698 16101 16107
mp 12464 16099 16108
mp 308 4576 4576
intro 16110
intro 16111
mp 16087 16109 16112
intro 16113
dne 16114
mp 308 16080 16115
spec 15822 127 16116
spec 15773 1 16117
imp 1184 15761
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
+ 12455 5
+ 12465 17
= 1 16125
imp 16093 89
imp 5934 1976
imp 12480 12468
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 12464 16133
imp 16134 89
imp 16128 16135
imp 16136 89
imp 6061 2710
* 324 476
+ 16139 1
= 16140 304
imp 16141 89
imp 12517 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 12501 16147
imp 16148 89
imp 16138 16149
imp 16150 89
imp 6061 2983
+ 5038 5
= 16153 304
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 12480 16158
imp 16159 89
imp 12501 16160
imp 16161 89
imp 16152 16162
imp 16163 89
imp 16164 12467
imp 16151 16165
= 12537 324
imp 16167 89
imp 12551 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 8016 16173
imp 16174 89
imp 7672 16175
imp 16176 89
imp 7281 2703
+ 5147 5
= 16179 324
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 12517 16184
imp 16185 89
imp 8016 16186
imp 16187 89
imp 16178 16188
imp 16189 89
imp 16190 12520
imp 16177 16191
all 16192
= 1444 503
imp 16194 89
imp 1443 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 916 16200
imp 16201 89
imp 1348 16202
imp 16203 89
imp 1347 5095
= 1534 503
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 846 16210
imp 16211 89
imp 916 16212
imp 16213 89
imp 16205 16214
imp 16215 89
= 1426 324
imp 16216 16217
imp 16204 16218
all 16219
all 16220
spec 2530 350 4576
spec 16221 476 16222
spec 16193 142 16223
spec 16166 5 16224
mp 16137 16225 4576
mp 16127 16226 4576
refl 16124
law 16228
subst 16126 16124 350 16227 16229
subst 16123 350 16124 16230 4576
mp 15686 16118 16231
mp 15437 16232 4576
subst 7173 1 14608 15644 16233
mp 15487 4576 16234
intro 16235
gen 16236
mp 15439 15486 16237
intro 16238
dne 16239
mp 15395 4576 16240
intro 16241
gen 16242
mp 15377 15394 16243
intro 16244
dne 16245
intro 16246
intro 16247
gen 16248
gen 16249
intro 16250
intro 16251
gen 16252
gen 16253
gen 16254
mp 3868 15362 16255
intro 16256
* 503 542
= 184 16258
imp 16259 89
all 16260
imp 16261 89
imp 16262 498
all 16263
all 16264
* 304 577
s 16266
* 16267 5
s 16268
= 349 16269
imp 16270 89
all 16271
imp 16272 89
* 1 16269
+ 16274 127
= 17 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16273 16280
imp 16281 89
imp 16282 89
imp 16265 16283
imp 16284 89
imp 16285 89
imp 303 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 3155
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
= 184 542
imp 16300 89
all 16301
imp 16302 89
imp 16303 498
all 16304
all 16305
s 577
* 16307 5
s 16308
= 349 16309
imp 16310 89
all 16311
imp 16312 89
* 1 16309
+ 16314 127
= 17 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16313 16320
imp 16321 89
imp 16322 89
imp 16306 16323
imp 16324 89
imp 16325 89
imp 303 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16334 3823
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
+ 1 183
= 5 16340
imp 16339 16341
imp 16299 16342
all 16343
all 16344
imp 3833 16345
all 16346
* 324 0
= 184 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 498
all 16353
all 16354
* 476 0
s 16356
* 16357 5
s 16358
= 349 16359
imp 16360 89
all 16361
imp 16362 89
* 1 16359
+ 16364 127
= 17 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
imp 16372 89
imp 16355 16373
imp 16374 89
imp 16375 89
imp 303 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 2290
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
imp 2187 2317
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
+ 1 0
= 5 16395
imp 16394 16396
imp 16389 16397
all 16398
all 16399
ind 3833
= 1 13547
add0 1
law 16403
refl 16395
law 16405
subst 16402 16395 1 16404 16406
imp 2187 2290
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 2187 3092
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 2187 3823
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 2507
imp 16417 16423
imp 2187 3309
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 2187 3369
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 119
imp 16429 16435
all 16436
imp 16394 119
imp 16412 16438
all 16439
all 16440
spec 2327 0 4576
spec 16441 17 16442
spec 16437 5 16443
spec 16424 1 16444
imp 1184 3092
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
* 17 0
mul0 17
law 16452
subst 16450 16451 0 16453 4576
mp 16412 16445 16454
mp 16394 16455 4576
subst 2507 1 16395 16407 16456
intro 16457
intro 16458
gen 16459
gen 16460
mp 16400 16401 16461
imp 3374 89
all 16463
* 478 532
= 184 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 498
all 16470
all 16471
s 3745
* 16473 5
s 16474
= 349 16475
imp 16476 89
all 16477
imp 16478 89
* 1 16475
+ 16480 127
= 17 16481
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 16479 16486
imp 16487 89
imp 16488 89
imp 16472 16489
imp 16490 89
imp 16491 89
imp 303 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 1522
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
spec 1531 784 4576
spec 16508 127 16509
+ 5 348
= 17 16511
imp 3043 12267
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 10817 1522
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
spec 1531 127 4576
spec 16527 142 16528
+ 17 540
= 127 16530
= 577 0
imp 16532 285
= 64 1847
imp 16534 89
imp 5028 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16532 89
imp 16541 5043
imp 5037 16542
imp 16543 89
imp 16540 16544
imp 16545 89
imp 16546 89
imp 16533 16547
imp 16548 89
imp 16549 89
imp 4998 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 2709 16555
imp 16556 5061
imp 16557 89
imp 16558 89
all 16559
= 1847 0
imp 16561 285
= 64 542
imp 16563 89
imp 378 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16561 89
imp 16570 396
imp 389 16571
imp 16572 89
imp 16569 16573
imp 16574 89
imp 16575 89
imp 16562 16576
imp 16577 89
imp 16578 89
imp 286 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 280 16584
imp 16585 414
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
spec 1419 540 4576
spec 16590 350 16591
+ 127 351
= 142 16593
+ 25 51
+ 13 51
+ 142 577
= 16596 16597
+ 5 350
imp 10817 12427
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
* 2719 478
= 184 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 498
all 16610
all 16611
s 3248
* 16613 5
s 16614
= 349 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 127
= 17 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
imp 16628 89
imp 16612 16629
imp 16630 89
imp 16631 89
imp 303 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16640 15524
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
* 4104 2719
= 184 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 498
all 16651
all 16652
s 16465
* 16654 5
s 16655
= 349 16656
imp 16657 89
all 16658
imp 16659 89
* 1 16656
+ 16661 127
= 17 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16660 16667
imp 16668 89
imp 16669 89
imp 16653 16670
imp 16671 89
imp 16672 89
imp 303 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 5317 2710
imp 482 5334
all 16683
all 16684
imp 16685 6242
imp 16686 89
imp 16687 89
imp 303 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 1495
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16701 12361
imp 16702 89
imp 16703 89
imp 6209 16704
imp 16705 89
imp 16706 89
imp 16682 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 5312 16712
imp 5379 1976
imp 16714 89
imp 16713 16715
imp 16716 89
imp 16717 89
imp 16681 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 10949 12378
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
= 127 11378
imp 16728 16729
imp 16723 16730
* 4133 4104
= 184 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 498
all 16737
all 16738
s 16605
* 16740 5
s 16741
= 349 16742
imp 16743 89
all 16744
imp 16745 89
* 1 16742
+ 16747 127
= 17 16748
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
imp 16746 16753
imp 16754 89
imp 16755 89
imp 16739 16756
imp 16757 89
imp 16758 89
imp 303 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 12799
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 11118 12841
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
+ 1 304
= 5 16778
imp 16777 16779
imp 16772 16780
all 16781
spec 16782 17 4576
spec 16731 5 16783
mp 16645 16784 4576
mp 16604 16785 4576
subst 1471 17 16599 16786 10219
+ 17 476
+ 16788 5
+ 16789 51
+ 1 577
= 16790 16791
= 184 4274
imp 16793 89
all 16794
imp 16795 89
imp 16796 498
all 16797
all 16798
s 504
* 16800 5
s 16801
= 349 16802
imp 16803 89
all 16804
imp 16805 89
* 1 16802
+ 16807 127
= 17 16808
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 16806 16813
imp 16814 89
imp 16815 89
imp 16799 16816
imp 16817 89
imp 16818 89
imp 303 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 12696
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 5317 1976
imp 536 5334
all 16834
all 16835
imp 16836 3032
imp 16837 89
imp 16838 89
imp 303 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 1495
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 16852 12361
imp 16853 89
imp 16854 89
imp 3052 16855
imp 16856 89
imp 16857 89
imp 16833 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 5312 16863
imp 5379 287
imp 16865 89
imp 16864 16866
imp 16867 89
imp 16868 89
imp 10949 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
= 184 4141
imp 16875 89
all 16876
imp 16877 89
imp 16878 498
all 16879
all 16880
s 3098
* 16882 5
s 16883
= 349 16884
imp 16885 89
all 16886
imp 16887 89
* 1 16884
+ 16889 127
= 17 16890
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
imp 16888 16895
imp 16896 89
imp 16897 89
imp 16881 16898
imp 16899 89
imp 16900 89
imp 303 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 16909 15761
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 5137 16564
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16570 5152
imp 5146 16920
imp 16921 89
imp 16919 16922
imp 16923 89
imp 16924 89
imp 16562 16925
imp 16926 89
imp 16927 89
imp 5107 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 5101 16933
imp 16934 5170
imp 16935 89
= 142 25
imp 16936 16937
imp 16914 16938
imp 16874 16939
imp 5493 2710
imp 482 5510
all 16942
all 16943
imp 16944 6242
imp 16945 89
imp 16946 89
imp 303 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 1495
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 12782
imp 16961 89
imp 16962 89
imp 6209 16963
imp 16964 89
imp 16965 89
imp 16941 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 5488 16971
imp 5555 1976
imp 16973 89
imp 16972 16974
imp 16975 89
imp 16976 89
imp 11118 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
= 184 4105
imp 16983 89
all 16984
imp 16985 89
imp 16986 498
all 16987
all 16988
s 4274
* 16990 5
s 16991
= 349 16992
imp 16993 89
all 16994
imp 16995 89
* 1 16992
+ 16997 127
= 17 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16996 17003
imp 17004 89
imp 17005 89
imp 16989 17006
imp 17007 89
imp 17008 89
imp 303 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 12799
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
= 542 0
imp 17023 285
= 64 504
imp 17025 89
imp 5348 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17023 89
imp 17032 5363
imp 5357 17033
imp 17034 89
imp 17031 17035
imp 17036 89
imp 17037 89
imp 17024 17038
imp 17039 89
imp 17040 89
imp 5318 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 5312 17046
imp 17047 5381
imp 17048 89
= 5 128
imp 17049 17050
imp 17022 17051
imp 16982 17052
all 17053
imp 5601 1976
imp 536 5618
all 17056
all 17057
imp 17058 3032
imp 17059 89
imp 17060 89
imp 303 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 1495
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 12886
imp 17075 89
imp 17076 89
imp 3052 17077
imp 17078 89
imp 17079 89
imp 17055 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 5596 17085
imp 5663 287
imp 17087 89
imp 17086 17088
imp 17089 89
imp 17090 89
imp 12029 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
= 184 5226
imp 17097 89
all 17098
imp 17099 89
imp 17100 498
all 17101
all 17102
s 4141
* 17104 5
s 17105
= 349 17106
imp 17107 89
all 17108
imp 17109 89
* 1 17106
+ 17111 127
= 17 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
imp 17119 89
imp 17103 17120
imp 17121 89
imp 17122 89
imp 303 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 12903
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
= 504 0
imp 17137 285
= 64 3098
imp 17139 89
imp 5524 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17137 89
imp 17146 5539
imp 5533 17147
imp 17148 89
imp 17145 17149
imp 17150 89
imp 17151 89
imp 17138 17152
imp 17153 89
imp 17154 89
imp 5494 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 5488 17160
imp 17161 5557
imp 17162 89
imp 17163 3190
imp 17136 17164
imp 17096 17165
all 17166
all 17167
imp 8335 3092
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
= 184 5429
imp 17174 89
all 17175
imp 17176 89
imp 17177 498
all 17178
all 17179
s 4105
* 17181 5
s 17182
= 349 17183
imp 17184 89
all 17185
imp 17186 89
* 1 17183
+ 17188 127
= 17 17189
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 17187 17194
imp 17195 89
imp 17196 89
imp 17180 17197
imp 17198 89
imp 17199 89
imp 303 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 3155
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
= 3098 0
imp 17214 285
= 64 4274
imp 17216 89
imp 1831 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17214 89
imp 17223 1839
imp 1801 17224
imp 17225 89
imp 17222 17226
imp 17227 89
imp 17228 89
imp 17215 17229
imp 17230 89
imp 17231 89
imp 2104 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 2262 17237
imp 17238 3187
imp 17239 89
imp 17240 3190
imp 17213 17241
imp 17173 17242
all 17243
all 17244
all 17245
spec 3197 350 4576
spec 17246 476 17247
spec 17168 5 17248
spec 17054 127 17249
spec 16940 1 17250
mp 16604 17251 4576
mp 16832 17252 4576
mp 16558 17253 4576
subst 2256 127 8 17254 9818
= 16790 1
+ 1 16599
+ 51 17257
+ 8 351
+ 18 577
= 1 17260
= 17260 1
+ 51 350
+ 13 17263
+ 51 476
+ 7184 17265
= 17266 1
+ 51 16599
+ 1 17268
+ 5 673
= 17270 6997
spec 34 1 4576
spec 33 51 17272
spec 17271 16599 17273
+ 5 17263
+ 1 17275
+ 17 17265
+ 5 17277
= 17278 8
spec 14615 350 14620
refl 17276
law 17281
subst 17279 17275 17268 17280 17282
+ 7184 1
= 17284 31
spec 23 1 4576
spec 22 5 17286
spec 17285 17263 17287
subst 17267 17276 17269 17283 17288
subst 17267 17269 17258 17274 17289
+ 13 351
+ 7184 577
= 17292 17284
= 577 1
spec 11379 51 11380
+ 476 51
= 1 17296
= 17296 1
+ 476 0
s 17299
= 17300 208
add0 350
law 17302
refl 14413
law 17304
subst 17301 14412 350 17303 17305
addS 350 0
law 17307
subst 17298 14413 351 17306 17308
refl 14781
law 17310
subst 17297 14781 351 17309 17311
subst 17294 14781 17263 17295 17312
refl 17291
law 17314
subst 17293 351 17263 17313 17315
= 17260 16791
spec 13541 1 13542
refl 17259
law 17319
subst 17317 8 13 17318 17320
subst 17262 17291 17264 17316 17321
subst 17262 17264 17258 17290 17322
subst 17261 17259 17258 17323 17320
+ 17257 51
+ 5 16788
+ 17326 51
= 17327 1
+ 16599 51
+ 1 17329
+ 16788 51
+ 5 17331
= 17332 8
= 17331 1
+ 5 14781
+ 17 17296
= 17336 25
refl 17335
law 17338
subst 17337 14781 17263 17295 17339
+ 16788 1
+ 17 1970
= 17341 17342
spec 7229 350 7230
spec 17343 51 17344
subst 17334 17335 17275 17340 17345
subst 17334 17275 17268 17280 17346
refl 17330
law 17348
subst 17333 17329 17268 17347 17349
+ 17326 1
+ 5 17341
= 17351 17352
spec 22 16599 17286
spec 17353 51 17354
subst 17328 17330 17269 17350 17355
subst 17328 17269 17258 17274 17356
= 16790 3611
+ 16599 1
= 16789 1
+ 5 12066
spec 14618 1 14619
spec 32 350 17362
+ 476 5
+ 17 17364
= 17365 25
spec 11379 1 11380
refl 14679
law 17368
subst 17366 1895 12066 17367 17369
spec 17343 1 17344
subst 17360 14679 17361 17370 17371
subst 17360 17361 17257 17363 17372
+ 17359 51
refl 17374
law 17375
subst 17358 17359 17257 17373 17376
subst 17256 17325 17258 17357 17377
subst 17256 17258 17259 17324 17378
subst 16792 8 127 17255 17379
subst 16598 16599 17 16787 17380
* 2719 4274
= 184 17382
imp 17383 89
all 17384
imp 17385 89
imp 17386 498
all 17387
all 17388
s 3621
* 17390 5
s 17391
= 349 17392
imp 17393 89
all 17394
imp 17395 89
* 1 17392
+ 17397 127
= 17 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17396 17403
imp 17404 89
imp 17405 89
imp 17389 17406
imp 17407 89
imp 17408 89
imp 303 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 5106 5934
imp 4475 5123
all 17419
all 17420
imp 17421 8498
imp 17422 89
imp 17423 89
imp 303 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 1495
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 12314
imp 17438 89
imp 17439 89
imp 15725 17440
imp 17441 89
imp 17442 89
imp 17418 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 5101 17448
imp 5168 2710
imp 17450 89
imp 17449 17451
imp 17452 89
imp 17453 89
imp 17417 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
* 4104 4141
= 184 17460
imp 17461 89
all 17462
imp 17463 89
imp 17464 498
all 17465
all 17466
* 478 3098
s 17468
* 17469 5
s 17470
= 349 17471
imp 17472 89
all 17473
imp 17474 89
* 1 17471
+ 17476 127
= 17 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 17475 17482
imp 17483 89
imp 17484 89
imp 17467 17485
imp 17486 89
imp 17487 89
imp 303 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 5317 6061
imp 285 6061
imp 4270 5334
all 17499
all 17500
imp 17501 11107
imp 17502 89
imp 17503 89
imp 303 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 1495
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 12361
imp 17518 89
imp 17519 89
imp 17498 17520
imp 17521 89
imp 17522 89
imp 17497 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 5312 17528
imp 5379 5934
imp 17530 89
imp 17529 17531
imp 17532 89
imp 17533 89
imp 17496 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
+ 128 51
= 350 17540
imp 16936 17541
imp 16723 17542
imp 17539 17543
* 4133 4105
= 184 17545
imp 17546 89
all 17547
imp 17548 89
imp 17549 498
all 17550
all 17551
s 17382
* 17553 5
s 17554
= 349 17555
imp 17556 89
all 17557
imp 17558 89
* 1 17555
+ 17560 127
= 17 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17559 17566
imp 17567 89
imp 17568 89
imp 17552 17569
imp 17570 89
imp 17571 89
imp 303 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 5493 7281
imp 285 7281
imp 4137 5510
all 17583
all 17584
imp 17585 7300
imp 17586 89
imp 17587 89
imp 303 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 1495
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 17601 12782
imp 17602 89
imp 17603 89
imp 17582 17604
imp 17605 89
imp 17606 89
imp 17581 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 5488 17612
imp 5555 6061
imp 17614 89
imp 17613 17615
imp 17616 89
imp 17617 89
imp 17580 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
= 476 3734
imp 17049 17624
imp 16772 17625
imp 17623 17626
all 17627
* 4096 5226
= 184 17629
imp 17630 89
all 17631
imp 17632 89
imp 17633 498
all 17634
all 17635
s 17460
* 17637 5
s 17638
= 349 17639
imp 17640 89
all 17641
imp 17642 89
* 1 17639
+ 17644 127
= 17 17645
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 17643 17650
imp 17651 89
imp 17652 89
imp 17636 17653
imp 17654 89
imp 17655 89
imp 303 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17664 17091
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
* 4096 4133
= 184 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 498
all 17675
all 17676
s 16646
* 17678 5
s 17679
= 349 17680
imp 17681 89
all 17682
imp 17683 89
* 1 17680
+ 17685 127
= 17 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17684 17691
imp 17692 89
imp 17693 89
imp 17677 17694
imp 17695 89
imp 17696 89
imp 303 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 12903
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
imp 17163 3735
imp 17710 17711
imp 17669 17712
all 17713
all 17714
* 5218 504
= 184 17716
imp 17717 89
all 17718
imp 17719 89
imp 17720 498
all 17721
all 17722
* 4133 1847
s 17724
* 17725 5
s 17726
= 349 17727
imp 17728 89
all 17729
imp 17730 89
* 1 17727
+ 17732 127
= 17 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17731 17738
imp 17739 89
imp 17740 89
imp 17723 17741
imp 17742 89
imp 17743 89
imp 303 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 5863 1976
imp 536 5881
all 17754
all 17755
imp 17756 3032
imp 17757 89
imp 17758 89
imp 303 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 1495
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 15972
imp 17773 89
imp 17774 89
imp 3052 17775
imp 17776 89
imp 17777 89
imp 17753 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 5858 17783
imp 5926 287
imp 17785 89
imp 17784 17786
imp 17787 89
imp 17788 89
imp 17752 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 16029 15989
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
imp 5632 3708
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 3714 5647
imp 5641 17805
imp 17806 89
imp 17804 17807
imp 17808 89
imp 17809 89
imp 3706 17810
imp 17811 89
imp 17812 89
imp 5602 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 5596 17818
imp 17819 5665
imp 17820 89
imp 17821 3735
imp 17799 17822
imp 17794 17823
all 17824
all 17825
all 17826
imp 5101 17827
spec 3743 476 4576
spec 17828 350 17829
mp 2709 17830 4576
spec 17715 142 17831
spec 17628 17 17832
spec 17544 1 17833
mp 17459 17834 4576
mp 16645 17835 4576
mp 16558 17836 4576
subst 12016 16595 16593 17381 17837
mp 16594 4576 17838
intro 17839
gen 17840
mp 16560 16592 17841
intro 17842
dne 17843
mp 16531 4576 17844
intro 17845
gen 17846
mp 16519 16529 17847
intro 17848
dne 17849
mp 16512 4576 17850
intro 17851
gen 17852
mp 16464 16510 17853
intro 17854
dne 17855
intro 17856
intro 17857
gen 17858
gen 17859
intro 17860
gen 17861
mp 16347 16462 17862
intro 17863
gen 17864
mp 3836 16257 17865
intro 17866
= 350 208
imp 17868 89
all 17869
spec 773 142 4576
spec 12580 142 12585
mp 12578 17872 14088
mp 1801 4576 4576
intro 17874
intro 17875
mp 3049 4576 17876
intro 17877
dne 17878
mp 1801 17873 17879
mp 8299 17871 17880
+ 18 51
= 127 17882
+ 16605 304
= 184 17884
imp 17885 89
all 17886
imp 17887 89
imp 17888 498
all 17889
all 17890
+ 3248 350
s 17892
* 17893 5
s 17894
= 349 17895
imp 17896 89
all 17897
imp 17898 89
* 1 17895
+ 17900 127
= 17 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17899 17906
imp 17907 89
imp 17908 89
imp 17891 17909
imp 17910 89
imp 17911 89
imp 303 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 12331
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
+ 16646 324
= 184 17928
imp 17929 89
all 17930
imp 17931 89
imp 17932 498
all 17933
all 17934
+ 16465 476
s 17936
* 17937 5
s 17938
= 349 17939
imp 17940 89
all 17941
imp 17942 89
* 1 17939
+ 17944 127
= 17 17945
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
imp 17943 17950
imp 17951 89
imp 17952 89
imp 17935 17953
imp 17954 89
imp 17955 89
imp 303 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 1522
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
+ 2813 1
spec 1531 17973 4576
spec 17972 350 17974
+ 2810 51
= 142 17976
= 3629 0
imp 17978 285
= 64 16258
imp 17980 89
imp 5137 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17978 89
imp 17987 5152
imp 5146 17988
imp 17989 89
imp 17986 17990
imp 17991 89
imp 17992 89
imp 17979 17993
imp 17994 89
imp 17995 89
imp 5107 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 5101 18001
imp 18002 5170
imp 18003 89
imp 18004 89
all 18005
= 16258 0
imp 18007 285
= 64 3621
imp 18009 89
imp 378 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18007 89
imp 18016 396
imp 389 18017
imp 18018 89
imp 18015 18019
imp 18020 89
imp 18021 89
imp 18008 18022
imp 18023 89
imp 18024 89
imp 286 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 280 18030
imp 18031 414
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
* 476 351
spec 1419 18037 4576
spec 18036 476 18038
+ 142 127
+ 18040 51
= 350 18041
+ 10699 51
= 13 18043
imp 16681 15761
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 17964 12746
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
+ 16732 503
= 184 18055
imp 18056 89
all 18057
imp 18058 89
imp 18059 498
all 18060
all 18061
s 17884
* 18063 5
s 18064
= 349 18065
imp 18066 89
all 18067
imp 18068 89
* 1 18065
+ 18070 127
= 17 18071
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
imp 18069 18076
imp 18077 89
imp 18078 89
imp 18062 18079
imp 18080 89
imp 18081 89
imp 303 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 5493 1976
imp 536 5510
all 18092
all 18093
imp 18094 3032
imp 18095 89
imp 18096 89
imp 303 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 1495
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 12782
imp 18111 89
imp 18112 89
imp 3052 18113
imp 18114 89
imp 18115 89
imp 18091 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 5488 18121
imp 5555 287
imp 18123 89
imp 18122 18124
imp 18125 89
imp 18126 89
imp 18090 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 16767 12841
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 18137 2507
imp 18132 18138
+ 17670 532
= 184 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 498
all 18145
all 18146
s 17928
* 18148 5
s 18149
= 349 18150
imp 18151 89
all 18152
imp 18153 89
* 1 18150
+ 18155 127
= 17 18156
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
imp 18154 18161
imp 18162 89
imp 18163 89
imp 18147 18164
imp 18165 89
imp 18166 89
imp 303 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 12903
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 17705 12945
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 119
imp 18180 18186
all 18187
= 349 324
imp 18189 89
all 18190
imp 18191 89
* 5218 4096
+ 18193 324
= 184 18194
imp 18195 89
all 18196
imp 18197 89
imp 18198 498
all 18199
all 18200
+ 16732 476
s 18202
* 18203 5
s 18204
= 349 18205
imp 18206 89
all 18207
imp 18208 89
* 1 18205
+ 18210 127
= 17 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18209 18216
imp 18217 89
imp 18218 89
imp 18201 18219
imp 18220 89
imp 18221 89
imp 303 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 15989
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
= 184 18193
imp 18236 89
all 18237
imp 18238 89
imp 18239 498
all 18240
all 18241
s 16732
* 18243 5
s 18244
= 349 18245
imp 18246 89
all 18247
imp 18248 89
* 1 18245
+ 18250 127
= 17 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18249 18256
imp 18257 89
imp 18258 89
imp 18242 18259
imp 18260 89
imp 18261 89
imp 303 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 16066
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18275 119
imp 18235 18276
all 18277
all 18278
imp 12517 18279
* 5421 503
+ 18281 324
= 184 18282
imp 18283 89
all 18284
imp 18285 89
imp 18286 498
all 18287
all 18288
* 4096 304
+ 18290 476
s 18291
* 18292 5
s 18293
= 349 18294
imp 18295 89
all 18296
imp 18297 89
* 1 18294
+ 18299 127
= 17 18300
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 18298 18305
imp 18306 89
imp 18307 89
imp 18289 18308
imp 18309 89
imp 18310 89
imp 303 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 8372 1495
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 1501 6004
imp 5997 18325
imp 18326 89
imp 18324 18327
imp 18328 89
imp 18329 89
imp 2264 18330
imp 18331 89
imp 18332 89
imp 8357 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 5945 18338
imp 18339 8394
imp 18340 89
imp 18341 89
imp 18319 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
= 184 18281
imp 18348 89
all 18349
imp 18350 89
imp 18351 498
all 18352
all 18353
s 18290
* 18355 5
s 18356
= 349 18357
imp 18358 89
all 18359
imp 18360 89
* 1 18357
+ 18362 127
= 17 18363
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 18361 18368
imp 18369 89
imp 18370 89
imp 18354 18371
imp 18372 89
imp 18373 89
imp 303 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 7256 1495
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18387 18327
imp 18388 89
imp 18389 89
imp 1479 18390
imp 18391 89
imp 18392 89
imp 7242 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 5945 18398
imp 18399 7278
imp 18400 89
imp 18401 89
imp 18382 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18407 119
imp 18347 18408
all 18409
all 18410
imp 12551 18411
all 18412
spec 3381 304 4576
spec 18413 476 18414
spec 18280 17 18415
refl 304
law 18417
subst 5095 304 183 4576 18418
spec 107 183 4576
subst 13024 183 304 18419 18420
mp 18192 18416 18421
spec 18188 5 18422
spec 18139 142 18423
mp 18054 18424 4576
mp 18049 18425 4576
subst 274 5 142 18426 10447
= 1895 18043
imp 16561 1976
imp 15502 16564
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
imp 18434 16922
imp 18435 89
imp 18436 89
imp 18429 18437
imp 18438 89
imp 18439 89
imp 15488 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18007 1347
imp 12353 18010
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18016 5363
imp 5357 18452
imp 18453 89
imp 18451 18454
imp 18455 89
imp 18456 89
imp 18446 18457
imp 18458 89
imp 18459 89
imp 12339 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 17046 3612
imp 18465 18466
= 3621 0
imp 18468 1347
= 64 17468
imp 18470 89
imp 12819 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 18468 89
imp 18477 5539
imp 5533 18478
imp 18479 89
imp 18476 18480
imp 18481 89
imp 18482 89
imp 18469 18483
imp 18484 89
imp 18485 89
imp 12805 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 17160 3612
imp 18491 18492
all 18493
* 478 127
= 18495 0
imp 18496 1347
* 2719 142
= 64 18498
imp 18499 89
imp 12923 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18496 89
imp 18506 5647
imp 5641 18507
imp 18508 89
imp 18505 18509
imp 18510 89
imp 18511 89
imp 18497 18512
imp 18513 89
imp 18514 89
imp 12909 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 5632 380
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 390 5647
imp 5641 18526
imp 18527 89
imp 18525 18528
imp 18529 89
imp 18530 89
imp 288 18531
imp 18532 89
imp 18533 89
imp 5602 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 18539 3612
imp 18520 18540
all 18541
all 18542
imp 207 18543
imp 5146 18544
spec 3619 304 4576
spec 18545 577 18546
mp 5037 4576 4576
intro 18548
intro 18549
mp 5100 4576 18550
intro 18551
dne 18552
mp 5037 18547 18553
= 0 577
= 673 1847
imp 18556 89
all 18557
imp 18558 89
spec 8019 577 8020
spec 677 476 4576
mp 18559 18560 18561
= 1 1847
refl 577
law 18564
subst 18563 577 0 4576 18565
mp 18555 18562 18566
intro 18567
mp 16541 18554 18568
spec 18494 1 18569
spec 18467 127 18570
mp 18002 4576 4576
intro 18572
intro 18573
mp 18003 4576 18574
intro 18575
dne 18576
mp 5101 18577 4576
mp 18001 18571 18578
imp 5101 18445
imp 18580 15521
mp 18580 4576 4576
intro 18582
intro 18583
mp 18581 4576 18584
intro 18585
dne 18586
mp 5101 18587 4576
mp 18445 18579 18588
subst 258 1 14622 18589 12611
+ 350 14624
= 18591 1
+ 127 142
+ 51 18593
= 1 18043
= 18043 1
+ 18593 51
+ 10698 51
= 18598 1
+ 127 14769
spec 14677 142 14683
+ 127 14624
+ 142 14781
= 18603 143
refl 18602
law 18605
subst 18604 14624 14769 14786 18606
+ 10698 1
+ 142 1895
= 18608 18609
+ 898 1
= 18611 14678
all 18612
spec 23 127 4576
spec 18613 142 18614
spec 18610 51 18615
subst 18599 18602 18600 18607 18616
subst 18599 18600 18594 18601 18617
= 18043 3611
spec 14784 127 14785
refl 18041
law 18621
subst 18619 18040 18593 18620 18622
subst 18596 18597 18594 18618 18623
subst 18595 18041 18594 18624 18622
+ 142 14611
+ 350 14769
= 18627 1
+ 51 18040
+ 51 10699
= 18630 673
refl 18629
law 18632
subst 18631 18040 18593 18620 18633
+ 350 673
+ 51 1895
= 18635 18636
+ 476 8
+ 5 1970
= 18638 18639
all 18640
spec 34 142 4576
spec 18641 51 18642
spec 18637 127 18643
subst 18628 18629 18594 18634 18644
= 18591 1895
+ 142 14622
refl 18647
law 18648
subst 18646 14622 14611 14629 18649
subst 18592 18626 18594 18645 18650
subst 18592 18594 18041 18625 18651
subst 18428 14622 1 18590 18652
subst 18044 142 5 18427 18653
+ 3257 127
s 18655
= 18656 0
imp 18657 285
+ 3745 142
s 18659
= 64 18660
imp 18661 89
imp 5137 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
imp 18657 89
imp 18668 5152
imp 5146 18669
imp 18670 89
imp 18667 18671
imp 18672 89
imp 18673 89
imp 18658 18674
imp 18675 89
imp 18676 89
imp 5107 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
imp 5101 18682
imp 18683 5170
imp 18684 89
= 184 18148
imp 18686 89
all 18687
imp 18688 89
imp 18689 498
all 18690
all 18691
s 17937
* 18693 5
s 18694
= 349 18695
imp 18696 89
all 18697
imp 18698 89
* 1 18695
+ 18700 127
= 17 18701
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 18699 18706
imp 18707 89
imp 18708 89
imp 18692 18709
imp 18710 89
imp 18711 89
imp 303 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 18720 17534
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
s 18055
= 184 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 498
all 18731
all 18732
s 18063
* 18734 5
s 18735
= 349 18736
imp 18737 89
all 18738
imp 18739 89
* 1 18736
+ 18741 127
= 17 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18740 18747
imp 18748 89
imp 18749 89
imp 18733 18750
imp 18751 89
imp 18752 89
imp 303 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 17618
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
= 18660 0
imp 18767 285
= 64 17893
imp 18769 89
imp 5348 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
imp 18767 89
imp 18776 5363
imp 5357 18777
imp 18778 89
imp 18775 18779
imp 18780 89
imp 18781 89
imp 18768 18782
imp 18783 89
imp 18784 89
imp 5318 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
imp 5312 18790
imp 18791 5381
imp 18792 89
= 476 25
imp 18793 18794
imp 18766 18795
imp 18132 18796
imp 5601 2710
imp 482 5618
all 18799
all 18800
imp 18801 6242
imp 18802 89
imp 18803 89
imp 303 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 1495
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 12886
imp 18818 89
imp 18819 89
imp 6209 18820
imp 18821 89
imp 18822 89
imp 18798 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 5596 18828
imp 5663 1976
imp 18830 89
imp 18829 18831
imp 18832 89
imp 18833 89
imp 18175 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
s 18140
= 184 18840
imp 18841 89
all 18842
imp 18843 89
imp 18844 498
all 18845
all 18846
s 18148
* 18848 5
s 18849
= 349 18850
imp 18851 89
all 18852
imp 18853 89
* 1 18850
+ 18855 127
= 17 18856
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 18854 18861
imp 18862 89
imp 18863 89
imp 18847 18864
imp 18865 89
imp 18866 89
imp 303 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 12903
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
= 17893 0
imp 18881 285
= 64 17937
imp 18883 89
imp 5524 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
imp 18881 89
imp 18890 5539
imp 5533 18891
imp 18892 89
imp 18889 18893
imp 18894 89
imp 18895 89
imp 18882 18896
imp 18897 89
imp 18898 89
imp 5494 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 5488 18904
imp 18905 5557
imp 18906 89
imp 18907 17050
imp 18880 18908
imp 18839 18909
all 18910
+ 18193 478
= 184 18912
imp 18913 89
all 18914
imp 18915 89
imp 18916 498
all 18917
all 18918
* 18726 5
s 18920
= 349 18921
imp 18922 89
all 18923
imp 18924 89
* 1 18921
+ 18926 127
= 17 18927
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 18925 18932
imp 18933 89
imp 18934 89
imp 18919 18935
imp 18936 89
imp 18937 89
imp 303 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 17789
imp 18947 89
imp 18948 89
all 18949
imp 18950 89
s 18912
= 184 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 498
all 18957
all 18958
s 18726
* 18960 5
s 18961
= 349 18962
imp 18963 89
all 18964
imp 18965 89
* 1 18962
+ 18967 127
= 17 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 18966 18973
imp 18974 89
imp 18975 89
imp 18959 18976
imp 18977 89
imp 18978 89
imp 303 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 15989
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
= 17937 0
imp 18993 285
= 64 18063
imp 18995 89
imp 5632 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 18993 89
imp 19002 5647
imp 5641 19003
imp 19004 89
imp 19001 19005
imp 19006 89
imp 19007 89
imp 18994 19008
imp 19009 89
imp 19010 89
imp 5602 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 5596 19016
imp 19017 5665
imp 19018 89
imp 19019 3190
imp 18992 19020
imp 18951 19021
all 19022
all 19023
* 5421 5218
+ 19025 2719
= 184 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 498
all 19031
all 19032
* 18840 5
s 19034
= 349 19035
imp 19036 89
all 19037
imp 19038 89
* 1 19035
+ 19040 127
= 17 19041
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 19039 19046
imp 19047 89
imp 19048 89
imp 19033 19049
imp 19050 89
imp 19051 89
imp 303 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 3092
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
s 19026
= 184 19066
imp 19067 89
all 19068
imp 19069 89
imp 19070 498
all 19071
all 19072
s 18840
* 19074 5
s 19075
= 349 19076
imp 19077 89
all 19078
imp 19079 89
* 1 19076
+ 19081 127
= 17 19082
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
imp 19080 19087
imp 19088 89
imp 19089 89
imp 19073 19090
imp 19091 89
imp 19092 89
imp 303 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 3155
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
= 18063 0
imp 19107 285
= 64 18148
imp 19109 89
imp 1831 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19107 89
imp 19116 1839
imp 1801 19117
imp 19118 89
imp 19115 19119
imp 19120 89
imp 19121 89
imp 19108 19122
imp 19123 89
imp 19124 89
imp 2104 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 2262 19130
imp 19131 3187
imp 19132 89
imp 19133 3190
imp 19106 19134
imp 19065 19135
all 19136
all 19137
all 19138
+ 3753 17
spec 3197 19140 4576
spec 19139 304 19141
spec 19024 5 19142
spec 18911 350 19143
spec 18797 1 19144
mp 18054 19145 4576
imp 1184 17618
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
s 19140
= 1 18656
* 1 304
+ 19154 127
s 19155
* 1 1847
= 19156 19157
* 348 304
+ 19159 127
s 19160
= 19161 1
* 17 476
+ 19163 476
+ 17 19164
+ 51 19165
* 183 577
* 348 1847
= 1 19168
= 19168 1
* 13505 17265
* 14611 10449
= 19172 1
+ 17 19163
+ 17265 19174
* 127 304
+ 127 19176
+ 10449 19177
= 19178 1
+ 476 19174
+ 51 19180
+ 304 19177
+ 51 19182
= 19183 673
= 19182 1
+ 476 19163
+ 17 19186
+ 304 19176
+ 127 19188
= 19189 128
= 2712 16778
spec 15 476 4576
spec 19191 19163 19192
refl 19187
law 19194
subst 19190 19186 19164 19193 19195
+ 304 128
+ 127 2712
= 19197 19198
+ 324 8
+ 5 4993
= 19200 19201
all 19202
spec 34 476 4576
spec 19203 17 19204
spec 19199 19163 19205
subst 19185 19187 19165 19196 19206
refl 19181
law 19208
subst 19184 19180 19165 19207 19209
+ 10449 1
+ 51 2712
= 19211 19212
spec 6999 476 7000
spec 19213 19174 19214
subst 19179 19181 19166 19210 19215
* 51 17265
* 17 17265
+ 19217 19218
* 51 10449
* 127 10449
+ 19220 19221
= 19222 1
+ 17265 19218
+ 10449 19221
= 19225 19211
= 19221 1
+ 13510 19163
+ 13512 19176
+ 1 19176
= 19229 19230
refl 19228
law 19232
subst 19231 13510 17 13521 19233
spec 13528 476 13534
subst 19227 19228 19174 19234 19235
refl 19224
law 19237
subst 19226 19218 19174 19236 19238
+ 1 19221
= 19222 19240
= 19220 1
* 51 51
* 51 476
+ 19243 19244
* 51 304
+ 19243 19246
= 19247 1
+ 51 19244
+ 51 19246
= 19250 673
spec 56 476 4576
refl 19249
law 19253
subst 19251 19244 476 19252 19254
+ 1 19246
= 19247 19256
spec 56 51 4576
refl 19245
law 19259
subst 19257 19243 51 19258 19260
subst 19248 19249 17265 19255 19261
* 51 673
+ 19243 55
= 19263 19264
* 51 8
+ 289 55
= 19266 19267
all 19268
spec 74 51 4576
spec 19269 51 19270
spec 19265 476 19271
subst 19242 19245 17265 19262 19272
refl 19219
law 19274
subst 19241 19217 17265 19273 19275
subst 19223 19224 19175 19239 19276
* 14611 1
+ 55 391
= 19278 19279
spec 7067 17 7068
spec 19280 17265 19281
subst 19173 19219 19175 19277 19282
subst 19173 19175 19166 19216 19283
* 13505 577
* 14611 1847
= 19286 19278
= 1847 1
spec 19191 51 19192
= 1 10455
= 10455 1
s 14404
= 19292 208
add0 476
law 19294
refl 17300
law 19296
subst 19293 17299 476 19295 19297
addS 476 0
law 19299
subst 19291 17300 577 19298 19300
refl 17296
law 19302
subst 19290 17296 577 19301 19303
subst 19288 17296 17265 19289 19304
refl 19285
law 19306
subst 19287 577 17265 19305 19307
= 19168 19157
= 348 1
spec 7212 51 7213
= 1 14622
= 14622 1
+ 127 0
s 19314
= 19315 208
refl 13550
law 19317
subst 19316 13549 17 14457 19318
addS 17 0
law 19320
subst 19313 13550 183 19319 19321
refl 13544
law 19323
subst 19312 13544 183 19322 19324
subst 19310 13544 13505 19311 19325
refl 19167
law 19327
subst 19309 183 13505 19326 19328
subst 19170 19285 19171 19308 19329
subst 19170 19171 19166 19284 19330
subst 19169 19167 19166 19331 19328
+ 19165 51
+ 19176 304
+ 127 19334
+ 19335 51
= 19336 1
+ 51 19164
+ 17 19338
spec 14773 19164 14779
+ 19164 51
+ 17 19341
+ 19334 51
+ 127 19343
= 19344 128
= 19343 1
+ 19163 17265
+ 19176 673
+ 19176 1
+ 51 19349
= 19348 19350
* 142 324
+ 19352 8
+ 19352 1
+ 5 19354
= 19353 19355
all 19356
spec 34 19163 4576
spec 19357 51 19358
spec 19351 476 19359
+ 19163 17296
+ 19176 10455
= 19362 19349
refl 19361
law 19364
subst 19363 17296 17265 19289 19365
+ 19334 1
+ 19176 2712
= 19367 19368
+ 19352 5
+ 19370 1
= 19371 19353
all 19372
spec 23 19163 4576
spec 19373 476 19374
spec 19369 51 19375
subst 19346 19361 19347 19366 19376
subst 19346 19347 19338 19360 19377
refl 19342
law 19379
subst 19345 19341 19338 19378 19380
+ 19335 1
+ 127 19367
= 19382 19383
spec 14795 19164 14796
spec 19384 51 19385
subst 19337 19342 19339 19381 19386
subst 19337 19339 19166 19340 19387
s 19165
= 1 19336
+ 19165 0
s 19391
+ 19335 0
s 19393
= 19394 208
add0 19165
law 19396
refl 19392
law 19398
subst 19395 19391 19165 19397 19399
addS 19165 0
law 19401
subst 19337 19392 19389 19400 19402
refl 19333
law 19404
subst 19390 19333 19389 19403 19405
= 19161 208
+ 935 17
= 19160 1
+ 19164 17
+ 19334 127
= 19411 1
+ 19163 16788
+ 19176 128
+ 127 19349
= 19414 19415
spec 19357 17 19358
spec 19416 476 19417
+ 476 17
+ 19163 19419
+ 19176 4446
= 19421 19349
spec 19191 17 19192
refl 19420
law 19424
subst 19422 19419 16788 19423 19425
spec 19369 17 19375
subst 19412 19420 19413 19426 19427
subst 19412 19413 19165 19418 19428
= 19160 3539
= 19159 1
* 13505 476
* 14611 304
= 19433 1
+ 19244 19163
+ 19246 19176
= 19436 19230
refl 19435
law 19438
subst 19437 19244 476 19252 19439
spec 19280 476 19281
subst 19434 19435 19186 19440 19441
subst 19434 19186 19164 19193 19442
= 19159 19154
refl 935
law 19445
subst 19444 183 13505 19326 19446
subst 19431 19432 19164 19443 19447
refl 19408
law 19449
subst 19430 935 19164 19448 19450
subst 19409 19410 19165 19429 19451
s 19408
refl 19453
law 19454
subst 19407 19408 19165 19452 19455
subst 19162 19389 19333 19406 19456
subst 19162 19333 19166 19388 19457
subst 19162 19166 19167 19332 19458
subst 19158 183 304 18419 19459
refl 19152
law 19461
subst 19153 19152 16266 19460 19462
subst 19151 16266 19152 19463 4576
mp 18725 19146 19464
subst 12377 16266 19152 19463 4576
mp 18685 19465 19466
subst 11954 8 18041 18654 19467
mp 18042 4576 19468
intro 19469
gen 19470
mp 18006 18039 19471
intro 19472
dne 19473
mp 17977 4576 19474
intro 19475
gen 19476
mp 17927 17975 19477
intro 19478
dne 19479
mp 17883 4576 19480
intro 19481
gen 19482
mp 17870 17881 19483
intro 19484
dne 19485
intro 19486
intro 19487
intro 19488
gen 19489
gen 19490
gen 19491
intro 19492
gen 19493
gen 19494
mp 3744 17867 19495
intro 19496
imp 3555 344
all 19498
all 19499
= 4811 3560
imp 19501 89
all 19502
imp 19503 89
+ 3565 476
= 17 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19504 19510
imp 19511 89
imp 19512 89
imp 19500 19513
imp 19514 89
imp 19515 89
imp 303 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 3555 1364
all 19525
all 19526
= 4084 3560
imp 19528 89
all 19529
imp 19530 89
+ 3565 304
= 17 19532
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 19531 19537
imp 19538 89
imp 19539 89
imp 19527 19540
imp 19541 89
imp 19542 89
imp 303 19543
imp 19544 89
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
all 19549
imp 19550 89
imp 2007 2893
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 2862 2064
imp 2018 19557
imp 19558 89
imp 19556 19559
imp 19560 89
imp 19561 89
imp 2891 19562
imp 19563 89
imp 19564 89
imp 1975 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
= 17 3611
imp 2331 19571
imp 19570 19572
imp 19551 19573
imp 3555 1817
all 19575
all 19576
= 5206 3560
imp 19578 89
all 19579
imp 19580 89
+ 3565 324
= 17 19582
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 19581 19587
imp 19588 89
imp 19589 89
imp 19577 19590
imp 19591 89
imp 19592 89
imp 303 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
= 2854 0
imp 19602 1347
= 64 3753
imp 19604 89
imp 2788 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19602 89
imp 19611 2798
imp 2698 19612
imp 19613 89
imp 19610 19614
imp 19615 89
imp 19616 89
imp 19603 19617
imp 19618 89
imp 19619 89
imp 2774 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 3538 3612
imp 19625 19626
imp 19601 19627
all 19628
imp 3555 1993
all 19630
all 19631
= 502 3560
imp 19633 89
all 19634
imp 19635 89
+ 3565 350
= 17 19637
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
imp 19636 19642
imp 19643 89
imp 19644 89
imp 19632 19645
imp 19646 89
imp 19647 89
imp 303 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
* 127 476
= 19657 0
imp 19658 1347
* 142 304
= 64 19660
imp 19661 89
imp 12242 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19658 89
imp 19668 5043
imp 5037 19669
imp 19670 89
imp 19667 19671
imp 19672 89
imp 19673 89
imp 19659 19674
imp 19675 89
imp 19676 89
imp 12228 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 5028 7453
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 7459 5043
imp 5037 19688
imp 19689 89
imp 19687 19690
imp 19691 89
imp 19692 89
imp 7437 19693
imp 19694 89
imp 19695 89
imp 4998 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
imp 19701 3612
imp 19682 19702
imp 19656 19703
all 19704
all 19705
imp 2777 3485
imp 19707 89
imp 19708 89
imp 303 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
= 19176 0
imp 19718 1347
= 64 19352
imp 19720 89
imp 12306 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19718 89
imp 19727 5152
imp 5146 19728
imp 19729 89
imp 19726 19730
imp 19731 89
imp 19732 89
imp 19719 19733
imp 19734 89
imp 19735 89
imp 12292 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 5137 7137
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 7143 5152
imp 5146 19747
imp 19748 89
imp 19746 19749
imp 19750 89
imp 19751 89
imp 7556 19752
imp 19753 89
imp 19754 89
imp 5107 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 19760 3540
imp 19741 19761
imp 19717 19762
all 19763
all 19764
all 19765
imp 390 19766
imp 1801 19767
imp 12231 3485
imp 19769 89
imp 19770 89
imp 303 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 12353 3501
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 3507 5363
imp 5357 19785
imp 19786 89
imp 19784 19787
imp 19788 89
imp 19789 89
imp 3498 19790
imp 19791 89
imp 19792 89
imp 12339 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 5348 2915
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 2711 5363
imp 5357 19804
imp 19805 89
imp 19803 19806
imp 19807 89
imp 19808 89
imp 3522 19809
imp 19810 89
imp 19811 89
imp 5318 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 3540
imp 19798 19818
imp 19779 19819
all 19820
all 19821
all 19822
imp 1501 19823
imp 2018 19824
all 19825
spec 3550 127 4576
spec 19826 17 19827
spec 19768 51 19828
mp 1389 19829 4576
mp 1390 19830 4576
spec 19706 127 19831
spec 19629 5 19832
spec 19574 1 19833
spec 3585 127 4576
mp 19524 19834 19835
mp 3610 19836 4576
mp 2120 19837 4576
intro 19838
intro 19839
gen 19840
gen 19841
intro 19842
intro 19843
gen 19844
gen 19845
mp 3620 19497 19846
intro 19847
imp 3555 1598
all 19849
all 19850
imp 19851 3574
imp 19852 89
imp 19853 89
imp 303 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
s 11418
+ 19863 1
= 19864 3560
imp 19865 89
all 19866
imp 19867 89
+ 3565 11418
= 17 19869
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19868 19874
imp 19875 89
imp 19876 89
imp 19851 19877
imp 19878 89
imp 19879 89
imp 303 19880
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 1625 19888
spec 1340 1 4576
spec 1339 0 19890
spec 19889 51 19891
spec 1259 1 4576
mp 1259 19892 19893
subst 19862 55 1 14754 19894
gen 19895
mp 3586 19848 19896
intro 19897
+ 5 142
= 17 19899
imp 4997 287
= 3499 0
imp 19902 287
imp 1843 5014
all 19904
all 19905
imp 19906 1863
imp 19907 89
imp 19908 89
imp 303 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
* 350 304
= 64 19918
imp 19919 89
imp 19917 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19902 89
imp 19926 5043
imp 5037 19927
imp 19928 89
imp 19925 19929
imp 19930 89
imp 19931 89
imp 19903 19932
imp 19933 89
imp 19934 89
imp 19901 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
= 19918 0
imp 19941 285
* 476 324
= 64 19943
imp 19944 89
imp 5137 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19941 89
imp 19951 5152
imp 5146 19952
imp 19953 89
imp 19950 19954
imp 19955 89
imp 19956 89
imp 19942 19957
imp 19958 89
imp 19959 89
imp 5107 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
+ 17 350
= 1 19966
imp 19965 19967
= 19899 0
imp 2716 19969
imp 3497 19969
+ 304 532
= 184 19972
imp 19973 89
all 19974
imp 19975 89
imp 19976 2735
all 19977
all 19978
+ 350 324
s 19980
* 19981 5
s 19982
= 349 19983
imp 19984 89
all 19985
imp 19986 89
* 1 19983
+ 19988 127
= 17 19989
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
imp 19987 19994
imp 19995 89
imp 19996 89
imp 19979 19997
imp 19998 89
imp 19999 89
imp 303 20000
imp 20001 89
imp 20002 89
all 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 20008 3501
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
imp 20013 3510
imp 20014 89
imp 20015 89
imp 19971 20016
imp 20017 89
imp 20018 89
imp 19970 20019
imp 20020 89
= 19966 0
imp 4997 20022
imp 19902 20022
+ 324 478
= 184 20025
imp 20026 89
all 20027
imp 20028 89
imp 20029 5014
all 20030
all 20031
+ 476 503
s 20033
* 20034 5
s 20035
= 349 20036
imp 20037 89
all 20038
imp 20039 89
* 1 20036
+ 20041 127
= 17 20042
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 20040 20047
imp 20048 89
imp 20049 89
imp 20032 20050
imp 20051 89
imp 20052 89
imp 303 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 19920
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 19929
imp 20067 89
imp 20068 89
imp 20024 20069
imp 20070 89
imp 20071 89
imp 20023 20072
imp 20073 89
= 19943 0
imp 20075 285
* 304 503
= 64 20077
imp 20078 89
imp 5348 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20075 89
imp 20085 5363
imp 5357 20086
imp 20087 89
imp 20084 20088
imp 20089 89
imp 20090 89
imp 20076 20091
imp 20092 89
imp 20093 89
imp 5318 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
+ 127 476
= 1 20100
imp 20099 20101
all 20102
imp 20074 20103
= 20077 0
imp 20105 285
* 324 532
= 64 20107
imp 20108 89
imp 5524 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20105 89
imp 20115 5539
imp 5533 20116
imp 20117 89
imp 20114 20118
imp 20119 89
imp 20120 89
imp 20106 20121
imp 20122 89
imp 20123 89
imp 5494 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 20129 274
all 20130
imp 19962 20131
all 20132
imp 5841 274
all 20134
imp 5374 20135
all 20136
all 20137
spec 2337 476 4576
spec 20138 1311 20139
spec 20133 19899 20140
spec 20104 1 20141
imp 1996 14010
imp 20143 89
imp 20144 89
imp 303 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 5934 1347
= 1916 304
imp 20155 89
imp 12242 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
= 5038 17
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
imp 7459 20166
imp 5037 20167
imp 20168 89
imp 20161 20169
imp 20170 89
imp 20171 89
imp 20154 20172
imp 20173 89
imp 20174 89
imp 12228 20175
imp 20176 89
* 1 476
= 20178 0
imp 20179 20022
= 1916 1278
imp 20181 89
imp 20061 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20179 89
imp 20188 20166
imp 5037 20189
imp 20190 89
imp 20187 20191
imp 20192 89
imp 20193 89
imp 20180 20194
imp 20195 89
imp 20196 89
imp 20023 20197
imp 20198 89
imp 3672 20199
imp 20177 20200
imp 7459 20201
imp 5037 20202
imp 6061 287
= 1653 324
imp 20205 89
imp 12405 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
= 5147 127
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
imp 7143 20216
imp 5146 20217
imp 20218 89
imp 20211 20219
imp 20220 89
imp 20221 89
imp 20204 20222
imp 20223 89
imp 20224 89
imp 12391 20225
imp 20226 89
imp 1097 5014
all 20228
all 20229
imp 20230 1173
imp 20231 89
imp 20232 89
imp 303 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 5106 3402
= 19154 0
imp 20243 3402
imp 3411 5123
all 20245
all 20246
imp 20247 3432
imp 20248 89
imp 20249 89
imp 303 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
= 1653 325
imp 20259 89
imp 20258 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20243 89
imp 20266 20216
imp 5146 20267
imp 20268 89
imp 20265 20269
imp 20270 89
imp 20271 89
imp 20244 20272
imp 20273 89
imp 20274 89
imp 20242 20275
imp 20276 89
imp 20241 20277
imp 20227 20278
imp 7143 20279
imp 5146 20280
all 20281
imp 7281 1976
= 1653 503
imp 20284 89
imp 16847 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
= 5358 127
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 7694 20295
imp 5357 20296
imp 20297 89
imp 20290 20298
imp 20299 89
imp 20300 89
imp 20283 20301
imp 20302 89
imp 20303 89
imp 16833 20304
imp 20305 89
imp 1097 5123
all 20307
all 20308
imp 20309 1173
imp 20310 89
imp 20311 89
imp 303 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
= 13472 0
imp 5317 20321
* 1 324
= 20323 0
imp 20324 20321
+ 532 304
= 184 20326
imp 20327 89
all 20328
imp 20329 89
imp 20330 5334
all 20331
all 20332
+ 324 350
s 20334
* 20335 5
s 20336
= 349 20337
imp 20338 89
all 20339
imp 20340 89
* 1 20337
+ 20342 127
= 17 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20341 20348
imp 20349 89
imp 20350 89
imp 20333 20351
imp 20352 89
imp 20353 89
imp 303 20354
imp 20355 89
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
= 1653 1349
imp 20363 89
imp 20362 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20324 89
imp 20370 20295
imp 5357 20371
imp 20372 89
imp 20369 20373
imp 20374 89
imp 20375 89
imp 20325 20376
imp 20377 89
imp 20378 89
imp 20322 20379
imp 20380 89
imp 20320 20381
imp 20306 20382
imp 7694 20383
imp 5357 20384
all 20385
all 20386
imp 7283 287
= 1653 532
imp 20389 89
imp 12774 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
= 5534 127
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 7319 20400
imp 5533 20401
imp 20402 89
imp 20395 20403
imp 20404 89
imp 20405 89
imp 20388 20406
imp 20407 89
imp 20408 89
imp 12760 20409
imp 20410 89
imp 1097 5334
all 20412
all 20413
imp 20414 1173
imp 20415 89
imp 20416 89
imp 303 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 5493 3402
* 1 503
= 20427 0
imp 20428 3402
imp 3411 5510
all 20430
all 20431
imp 20432 3432
imp 20433 89
imp 20434 89
imp 303 20435
imp 20436 89
imp 20437 89
all 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
= 1653 1802
imp 20444 89
imp 20443 20445
imp 20446 89
imp 20447 89
all 20448
imp 20449 89
imp 20428 89
imp 20451 20400
imp 5533 20452
imp 20453 89
imp 20450 20454
imp 20455 89
imp 20456 89
imp 20429 20457
imp 20458 89
imp 20459 89
imp 20426 20460
imp 20461 89
imp 20425 20462
imp 20411 20463
imp 7319 20464
imp 5533 20465
all 20466
all 20467
all 20468
imp 12878 2009
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
= 5642 127
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
imp 2019 20479
imp 5641 20480
imp 20481 89
imp 20474 20482
imp 20483 89
imp 20484 89
imp 1977 20485
imp 20486 89
imp 20487 89
imp 12864 20488
imp 20489 89
imp 1097 5510
all 20491
all 20492
imp 20493 1173
imp 20494 89
imp 20495 89
imp 303 20496
imp 20497 89
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 5601 3402
imp 3411 5618
all 20506
all 20507
imp 20508 3432
imp 20509 89
imp 20510 89
imp 303 20511
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 20519 3445
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 3451 20479
imp 5641 20525
imp 20526 89
imp 20524 20527
imp 20528 89
imp 20529 89
imp 3406 20530
imp 20531 89
imp 20532 89
imp 20505 20533
imp 20534 89
imp 20504 20535
imp 20490 20536
imp 2019 20537
imp 5641 20538
all 20539
all 20540
all 20541
all 20542
spec 3471 476 4576
spec 20543 350 20544
spec 20469 5 20545
spec 20387 1 20546
spec 20282 142 20547
spec 20203 127 20548
mp 2698 20549 4576
mp 2711 20550 4576
mp 3535 20551 4576
mp 20153 20552 4576
mp 20021 20142 20553
spec 19968 17 20554
mp 19940 20555 4576
mp 19900 4576 20556
intro 20557
gen 20558
mp 3537 4576 20559
intro 20560
dne 20561
intro 20562
intro 20563
intro 20564
gen 20565
gen 20566
gen 20567
intro 20568
intro 20569
gen 20570
gen 20571
gen 20572
mp 3551 19898 20573
intro 20574
= 148 0
imp 2716 20576
= 1230 0
imp 20578 20576
imp 14560 2735
all 20580
all 20581
imp 20582 14579
imp 20583 89
imp 20584 89
imp 303 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
= 3404 19163
imp 20594 89
imp 20593 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20578 89
= 2757 142
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
imp 20601 20606
imp 2698 20607
imp 20608 89
imp 20600 20609
imp 20610 89
imp 20611 89
imp 20579 20612
imp 20613 89
imp 20614 89
imp 20577 20615
imp 20616 89
= 247 51
imp 20618 89
all 20619
imp 20620 89
spec 196 51 4576
imp 5403 251
imp 5037 20623
imp 123 251
imp 269 20625
all 20626
spec 140 246 4576
spec 20627 476 20628
spec 20624 51 20629
mp 2698 20630 4576
mp 2716 20631 4576
mp 20621 20622 20632
intro 20633
dne 20634
intro 20635
mp 20577 4576 20636
= 0 1230
= 673 19163
imp 20639 89
all 20640
imp 20641 89
spec 8019 1230 8020
= 673 163
imp 20644 89
all 20645
imp 20646 89
imp 686 20647
imp 916 20648
spec 693 5 4576
spec 20649 350 20650
imp 2041 1677
imp 20652 89
imp 20653 89
imp 303 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 2788 686
imp 20241 686
all 20664
spec 3386 476 4576
mp 2698 16101 4576
mp 12464 20666 20667
spec 20665 17 20668
spec 20663 5 20669
mp 20662 20670 4576
mp 682 20651 20671
imp 8759 89
= 2 476
imp 20674 89
all 20675
imp 20676 89
spec 11485 350 11486
spec 112 350 4576
mp 20677 20678 20679
subst 206 0 350 4576 11810
mp 2710 4576 20681
intro 20682
mp 20673 20680 20683
mp 8763 20672 20684
mp 20642 20643 20685
= 1 19163
refl 1230
law 20688
subst 20687 1230 0 4576 20689
mp 20638 20686 20690
intro 20691
mp 20578 20692 4576
intro 20693
dne 20694
intro 20695
mp 20579 4576 20696
= 19864 3418
imp 20698 89
all 20699
imp 20700 89
+ 3423 11418
= 17 20702
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 20701 20707
imp 20708 89
imp 20709 89
imp 3414 20710
imp 20711 89
imp 20712 89
imp 303 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
* 64 127
= 20722 1230
imp 20723 89
imp 20721 20724
imp 20725 89
spec 20598 64 4576
s 2492
+ 20728 1
= 20729 14565
imp 20730 89
all 20731
imp 20732 89
+ 14570 2492
= 17 20734
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
imp 20733 20739
imp 20740 89
imp 20741 89
imp 20582 20742
imp 20743 89
imp 20744 89
imp 303 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 2788 20753
imp 14238 5014
all 20755
all 20756
= 1719 14245
imp 20758 89
all 20759
imp 20760 89
+ 14250 1717
= 17 20762
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
imp 20761 20767
imp 20768 89
imp 20769 89
imp 20757 20770
imp 20771 89
imp 20772 89
imp 303 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20241 20781
all 20782
imp 14277 5123
all 20784
all 20785
= 1719 14283
imp 20787 89
all 20788
imp 20789 89
+ 14288 1717
= 17 20791
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
imp 20790 20796
imp 20797 89
imp 20798 89
imp 20786 20799
imp 20800 89
imp 20801 89
imp 303 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20320 20810
all 20811
all 20812
imp 3672 20813
imp 1713 5334
all 20815
all 20816
imp 20817 1737
imp 20818 89
imp 20819 89
imp 303 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
imp 20825 89
all 20826
imp 20827 89
imp 20425 20828
all 20829
all 20830
imp 20241 20831
all 20832
spec 1754 476 4576
spec 20833 142 20834
spec 20814 1 20835
mp 2007 20836 4576
spec 20783 17 20837
spec 20754 5 20838
mp 20662 20839 4576
mp 20721 4576 20840
* 10696 142
= 20842 1
* 5 1653
* 5 142
* 17 20845
= 20846 70
refl 20844
law 20848
subst 20847 1653 350 4576 20849
* 1 11421
= 1 20846
= 20846 1
* 10696 1
* 5 70
= 20854 20855
spec 86 1 4576
spec 85 5 20857
spec 20856 127 20858
* 59 127
* 69 142
= 20861 3404
refl 20860
law 20863
subst 20862 59 64 11511 20864
= 1 20861
spec 11398 1 11399
spec 84 127 20867
subst 20866 20860 20844 20868 20864
subst 20853 20860 20722 20865 20869
subst 20853 20722 20851 20859 20870
subst 20852 20844 20851 20871 20849
subst 20843 20851 20844 20872 20859
subst 20843 20844 1230 20850 20873
mp 20723 20841 20874
intro 20875
mp 20726 20727 20876
intro 20877
mp 20600 4576 20878
imp 2710 1976
= 3404 476
imp 20881 89
imp 3672 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 2711 20606
imp 2698 20888
imp 20889 89
imp 20887 20890
imp 20891 89
imp 20892 89
imp 20880 20893
imp 20894 89
imp 20895 89
imp 3658 20896
imp 20897 89
imp 4997 2710
imp 5934 2710
imp 482 5014
all 20901
all 20902
imp 20903 6242
imp 20904 89
imp 20905 89
imp 303 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 7453
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 20919 19690
imp 20920 89
imp 20921 89
imp 20900 20922
imp 20923 89
imp 20924 89
imp 20899 20925
imp 20926 89
imp 20927 19689
imp 19757 19748
all 20929
imp 5374 5365
all 20931
all 20932
spec 1956 476 4576
spec 20933 350 20934
spec 20930 142 20935
spec 20928 127 20936
mp 20898 20937 4576
mp 2698 20938 4576
mp 2711 20939 4576
intro 20940
intro 20941
mp 20608 20879 20942
intro 20943
mp 20611 20697 20944
intro 20945
mp 20614 20637 20946
intro 20947
intro 20948
mp 2008 4576 4576
intro 20950
intro 20951
mp 2010 4576 20952
intro 20953
dne 20954
mp 2008 20949 20955
intro 20956
mp 2007 4576 4576
intro 20958
intro 20959
mp 2010 4576 20960
intro 20961
dne 20962
mp 2007 20957 20963
intro 20964
mp 2011 20965 4576
mp 20617 4576 20966
intro 20967
gen 20968
mp 2013 4576 20969
intro 20970
dne 20971
intro 20972
mp 2027 4576 4576
intro 20974
intro 20975
mp 2029 4576 20976
intro 20977
dne 20978
mp 2027 20973 20979
intro 20980
mp 2014 4576 4576
intro 20982
intro 20983
mp 2029 4576 20984
intro 20985
dne 20986
mp 2014 20981 20987
intro 20988
mp 2030 4576 4576
intro 20990
intro 20991
mp 2032 4576 20992
intro 20993
dne 20994
mp 2030 20989 20995
intro 20996
mp 1977 4576 4576
intro 20998
intro 20999
mp 2032 4576 21000
intro 21001
dne 21002
mp 1977 20997 21003
intro 21004
mp 2033 4576 4576
intro 21006
intro 21007
mp 2035 4576 21008
intro 21009
dne 21010
mp 2033 21005 21011
intro 21012
mp 1975 4576 4576
intro 21014
intro 21015
mp 2035 4576 21016
intro 21017
dne 21018
mp 1975 21013 21019
intro 21020
mp 2036 21021 4576
intro 21022
intro 21023
intro 21024
intro 21025
gen 21026
gen 21027
gen 21028
gen 21029
gen 21030
gen 21031
mp 3472 20575 21032
intro 21033
imp 1652 686
all 21035
imp 3384 21036
all 21037
imp 1625 686
all 21039
ind 3384
imp 657 1293
all 21042
all 21043
imp 21044 1614
imp 21045 89
imp 21046 89
imp 303 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
imp 21055 256
spec 1627 5 4576
spec 21056 1 21057
mp 1625 21058 4576
subst 258 1 51 21059 12611
spec 107 51 4576
subst 686 51 1 21060 21061
intro 21062
gen 21063
mp 21040 21041 21064
imp 15055 344
all 21066
all 21067
imp 21068 15075
imp 21069 89
imp 21070 89
imp 303 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
= 5 3404
imp 21080 89
imp 1493 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21079 21086
imp 1188 1364
all 21088
all 21089
imp 21090 1641
imp 21091 89
imp 21092 89
imp 303 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
= 5 11927
imp 21102 89
imp 1831 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21101 21108
all 21109
spec 1663 17 4576
spec 21110 5 21111
spec 21087 1 21112
mp 1652 21113 4576
mp 1654 4576 4576
intro 21115
intro 21116
mp 1656 4576 21117
intro 21118
dne 21119
subst 274 5 1653 21120 10447
spec 693 1 4576
spec 692 127 21122
imp 1493 686
spec 21124 1 4576
mp 378 4576 4576
intro 21126
intro 21127
mp 1656 4576 21128
intro 21129
dne 21130
mp 378 21125 21131
mp 686 21123 21132
mp 795 21133 4576
subst 686 1653 5 21121 21134
mp 682 4576 21135
intro 21136
gen 21137
mp 1659 21114 21138
intro 21139
dne 21140
intro 21141
gen 21142
intro 21143
gen 21144
mp 21038 21065 21145
intro 21146
gen 21147
mp 3387 21034 21148
intro 21149
s 6
+ 21151 1
= 21152 127
imp 21153 89
all 21154
imp 21155 89
+ 3248 542
= 184 21157
imp 21158 89
all 21159
imp 21160 89
imp 21161 498
all 21162
all 21163
+ 3257 577
s 21165
* 21166 5
s 21167
= 349 21168
imp 21169 89
all 21170
imp 21171 89
* 1 21168
+ 21173 127
= 17 21174
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
imp 21172 21179
imp 21180 89
imp 21181 89
imp 21164 21182
imp 21183 89
imp 21184 89
imp 303 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 21193 3309
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21198 3375
all 21199
all 21200
imp 21156 21201
imp 3379 21202
all 21203
+ 3745 0
= 184 21205
imp 21206 89
all 21207
imp 21208 89
imp 21209 498
all 21210
all 21211
+ 3753 0
s 21213
* 21214 5
s 21215
= 349 21216
imp 21217 89
all 21218
imp 21219 89
* 1 21216
+ 21221 127
= 17 21222
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 21220 21227
imp 21228 89
imp 21229 89
imp 21212 21230
imp 21231 89
imp 21232 89
imp 303 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 21241 3155
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 3781 3823
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 119
imp 21246 21252
all 21253
all 21254
imp 682 21255
ind 3379
imp 3349 3694
imp 21258 89
imp 21259 89
all 21260
imp 21261 89
imp 3374 2507
imp 21262 21263
imp 19917 1495
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
imp 21269 12250
imp 21270 89
imp 21271 89
imp 2264 21272
imp 21273 89
imp 21274 89
imp 19901 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 2709 21280
imp 5059 1347
imp 21282 89
imp 21281 21283
imp 21284 89
imp 21285 89
imp 16500 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 16500 12267
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 119
imp 21291 21297
all 21298
imp 16640 2290
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 16640 2317
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 119
imp 21304 21310
all 21311
all 21312
spec 2327 784 4576
spec 21313 127 21314
spec 21299 5 21315
spec 21264 1 21316
imp 1184 3694
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
+ 784 0
+ 2492 0
= 21324 1
= 1 2492
refl 784
law 21327
subst 21326 784 2620 11454 21328
+ 2620 0
add0 2620
law 21331
= 21324 16395
refl 21323
law 21334
subst 21333 784 2620 11454 21335
subst 21325 21330 2620 21332 21336
subst 21325 2620 784 21329 21337
subst 21322 21323 784 21338 4576
mp 3786 21317 21339
mp 21251 21340 4576
intro 21341
intro 21342
gen 21343
gen 21344
intro 21345
mp 21256 21257 21346
+ 16465 503
= 184 21348
imp 21349 89
all 21350
imp 21351 89
imp 21352 498
all 21353
all 21354
+ 3745 304
s 21356
* 21357 5
s 21358
= 349 21359
imp 21360 89
all 21361
imp 21362 89
* 1 21359
+ 21364 127
= 17 21365
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
imp 21363 21370
imp 21371 89
imp 21372 89
imp 21355 21373
imp 21374 89
imp 21375 89
imp 303 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 12267
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
+ 16605 532
= 184 21392
imp 21393 89
all 21394
imp 21395 89
imp 21396 498
all 21397
all 21398
s 3249
* 21400 5
s 21401
= 349 21402
imp 21403 89
all 21404
imp 21405 89
* 1 21402
+ 21407 127
= 17 21408
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 21406 21413
imp 21414 89
imp 21415 89
imp 21399 21416
imp 21417 89
imp 21418 89
imp 303 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 21427 1522
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
spec 1531 2493 4576
spec 21435 142 21436
+ 3753 351
= 21438 0
imp 21439 285
= 64 21165
imp 21441 89
imp 5028 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
imp 21439 89
imp 21448 5043
imp 5037 21449
imp 21450 89
imp 21447 21451
imp 21452 89
imp 21453 89
imp 21440 21454
imp 21455 89
imp 21456 89
imp 4998 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
imp 2709 21462
imp 21463 5061
imp 21464 89
imp 21465 89
all 21466
= 21165 0
imp 21468 285
+ 3745 1847
= 64 21470
imp 21471 89
imp 378 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21468 89
imp 21478 396
imp 389 21479
imp 21480 89
imp 21477 21481
imp 21482 89
imp 21483 89
imp 21469 21484
imp 21485 89
imp 21486 89
imp 286 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 280 21492
imp 21493 414
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
+ 2813 348
spec 1419 21499 4576
spec 21498 350 21500
= 127 17
= 13 127
imp 21427 12427
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
+ 16646 478
= 184 21509
imp 21510 89
all 21511
imp 21512 89
imp 21513 498
all 21514
all 21515
s 21348
* 21517 5
s 21518
= 349 21519
imp 21520 89
all 21521
imp 21522 89
* 1 21519
+ 21524 127
= 17 21525
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 21523 21530
imp 21531 89
imp 21532 89
imp 21516 21533
imp 21534 89
imp 21535 89
imp 303 21536
imp 21537 89
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 21544 16869
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 16681 12378
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 2507
imp 21549 21555
+ 16732 2719
= 184 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 498
all 21562
all 21563
s 21392
* 21565 5
s 21566
= 349 21567
imp 21568 89
all 21569
imp 21570 89
* 1 21567
+ 21572 127
= 17 21573
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
imp 21571 21578
imp 21579 89
imp 21580 89
imp 21564 21581
imp 21582 89
imp 21583 89
imp 303 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
imp 21592 12799
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 18137 119
imp 21597 21598
all 21599
= 502 351
imp 21601 89
all 21602
imp 21603 89
= 4811 577
imp 21605 89
all 21606
imp 21607 89
imp 13277 13277
imp 21608 21609
= 4084 17
imp 21611 89
all 21612
imp 21613 89
= 4084 5
imp 21615 89
all 21616
imp 21617 89
imp 123 21618
imp 21614 21619
all 21620
spec 140 540 4576
spec 21621 540 21622
spec 21610 476 21623
spec 107 540 4576
mp 21604 21624 21625
+ 15059 1
= 21627 304
imp 21628 89
all 21629
imp 21630 89
= 502 15059
imp 21632 89
all 21633
imp 21634 89
= 4811 16307
imp 21636 89
all 21637
imp 21638 89
+ 16307 1
= 21640 5
imp 21641 89
all 21642
imp 21643 89
imp 21644 13277
imp 21639 21645
spec 21621 1195 21622
spec 21646 476 21647
spec 117 540 4576
mp 21635 21648 21649
mp 21631 21650 4576
mp 12291 21626 21651
mp 12291 4576 21652
spec 21600 5 21653
spec 21556 17 21654
mp 21508 21655 4576
mp 16645 21656 4576
subst 274 5 17 21657 10447
imp 5137 21472
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 21478 5152
imp 5146 21664
imp 21665 89
imp 21663 21666
imp 21667 89
imp 21668 89
imp 21469 21669
imp 21670 89
imp 21671 89
imp 5107 21672
imp 21673 89
imp 21674 89
all 21675
imp 21676 89
imp 5101 21677
imp 21678 5170
imp 21679 89
imp 21680 206
= 673 351
imp 21682 89
all 21683
imp 21684 89
+ 3745 17
= 21686 0
imp 21687 285
+ 3248 127
= 64 21689
imp 21690 89
imp 5348 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21687 89
imp 21697 5363
imp 5357 21698
imp 21699 89
imp 21696 21700
imp 21701 89
imp 21702 89
imp 21688 21703
imp 21704 89
imp 21705 89
imp 5318 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 5312 21711
imp 21712 5381
imp 21713 89
imp 21714 206
all 21715
imp 12480 21716
imp 686 21717
* 532 127
+ 21719 17
= 21720 0
imp 21721 285
* 478 142
+ 21723 127
= 64 21724
imp 21725 89
imp 5524 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21721 89
imp 21732 5539
imp 5533 21733
imp 21734 89
imp 21731 21735
imp 21736 89
imp 21737 89
imp 21722 21738
imp 21739 89
imp 21740 89
imp 5494 21741
imp 21742 89
imp 21743 89
all 21744
imp 21745 89
imp 5488 21746
imp 21747 5557
imp 21748 89
imp 21749 206
all 21750
imp 12517 21751
imp 686 21752
all 21753
spec 3246 476 4576
spec 21754 350 21755
spec 21718 540 21756
spec 677 142 4576
mp 21685 21757 21758
mp 21631 21759 4576
spec 21681 1 21760
mp 21465 21761 4576
subst 258 1 0 21762 12611
subst 13182 0 1 21763 14457
subst 21503 17 5 21658 21764
+ 3753 350
s 21766
= 21767 0
imp 21768 285
= 64 3259
imp 21770 89
imp 5028 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21768 89
imp 21777 5043
imp 5037 21778
imp 21779 89
imp 21776 21780
imp 21781 89
imp 21782 89
imp 21769 21783
imp 21784 89
imp 21785 89
imp 4998 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 2709 21791
imp 21792 5061
imp 21793 89
= 184 21565
imp 21795 89
all 21796
imp 21797 89
imp 21798 498
all 21799
all 21800
s 21400
* 21802 5
s 21803
= 349 21804
imp 21805 89
all 21806
imp 21807 89
* 1 21804
+ 21809 127
= 17 21810
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
imp 21808 21815
imp 21816 89
imp 21817 89
imp 21801 21818
imp 21819 89
imp 21820 89
imp 303 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21829 12696
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
s 21509
= 184 21835
imp 21836 89
all 21837
imp 21838 89
imp 21839 498
all 21840
all 21841
s 21517
* 21843 5
s 21844
= 349 21845
imp 21846 89
all 21847
imp 21848 89
* 1 21845
+ 21850 127
= 17 21851
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
imp 21849 21856
imp 21857 89
imp 21858 89
imp 21842 21859
imp 21860 89
imp 21861 89
imp 303 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 15761
imp 21871 89
imp 21872 89
all 21873
imp 21874 89
= 3259 0
imp 21876 285
= 64 21357
imp 21878 89
imp 5137 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21876 89
imp 21885 5152
imp 5146 21886
imp 21887 89
imp 21884 21888
imp 21889 89
imp 21890 89
imp 21877 21891
imp 21892 89
imp 21893 89
imp 5107 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 5101 21899
imp 21900 5170
imp 21901 89
imp 21902 16937
imp 21875 21903
imp 21549 21904
imp 21592 16977
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
s 21557
= 184 21911
imp 21912 89
all 21913
imp 21914 89
imp 21915 498
all 21916
all 21917
s 21565
* 21919 5
s 21920
= 349 21921
imp 21922 89
all 21923
imp 21924 89
* 1 21921
+ 21926 127
= 17 21927
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 21925 21932
imp 21933 89
imp 21934 89
imp 21918 21935
imp 21936 89
imp 21937 89
imp 303 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 12799
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
= 21357 0
imp 21952 285
= 64 21400
imp 21954 89
imp 5348 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
imp 21952 89
imp 21961 5363
imp 5357 21962
imp 21963 89
imp 21960 21964
imp 21965 89
imp 21966 89
imp 21953 21967
imp 21968 89
imp 21969 89
imp 5318 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 5312 21975
imp 21976 5381
imp 21977 89
imp 21978 17050
imp 21951 21979
imp 21910 21980
all 21981
+ 17670 4104
= 184 21983
imp 21984 89
all 21985
imp 21986 89
imp 21987 498
all 21988
all 21989
* 21835 5
s 21991
= 349 21992
imp 21993 89
all 21994
imp 21995 89
* 1 21992
+ 21997 127
= 17 21998
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
imp 21996 22003
imp 22004 89
imp 22005 89
imp 21990 22006
imp 22007 89
imp 22008 89
imp 303 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 22017 17091
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
s 21983
= 184 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 498
all 22028
all 22029
s 21835
* 22031 5
s 22032
= 349 22033
imp 22034 89
all 22035
imp 22036 89
* 1 22033
+ 22038 127
= 17 22039
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
imp 22037 22044
imp 22045 89
imp 22046 89
imp 22030 22047
imp 22048 89
imp 22049 89
imp 303 22050
imp 22051 89
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 22058 12903
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
= 21400 0
imp 22064 285
= 64 21517
imp 22066 89
imp 5524 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
imp 22064 89
imp 22073 5539
imp 5533 22074
imp 22075 89
imp 22072 22076
imp 22077 89
imp 22078 89
imp 22065 22079
imp 22080 89
imp 22081 89
imp 5494 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 5488 22087
imp 22088 5557
imp 22089 89
imp 22090 3190
imp 22063 22091
imp 22022 22092
all 22093
all 22094
+ 18193 4133
= 184 22096
imp 22097 89
all 22098
imp 22099 89
imp 22100 498
all 22101
all 22102
* 21911 5
s 22104
= 349 22105
imp 22106 89
all 22107
imp 22108 89
* 1 22105
+ 22110 127
= 17 22111
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
imp 22109 22116
imp 22117 89
imp 22118 89
imp 22103 22119
imp 22120 89
imp 22121 89
imp 303 22122
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
imp 22130 3092
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
s 22096
= 184 22136
imp 22137 89
all 22138
imp 22139 89
imp 22140 498
all 22141
all 22142
s 21911
* 22144 5
s 22145
= 349 22146
imp 22147 89
all 22148
imp 22149 89
* 1 22146
+ 22151 127
= 17 22152
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
imp 22150 22157
imp 22158 89
imp 22159 89
imp 22143 22160
imp 22161 89
imp 22162 89
imp 303 22163
imp 22164 89
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 3155
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
= 21517 0
imp 22177 285
= 64 21565
imp 22179 89
imp 1831 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
imp 22177 89
imp 22186 1839
imp 1801 22187
imp 22188 89
imp 22185 22189
imp 22190 89
imp 22191 89
imp 22178 22192
imp 22193 89
imp 22194 89
imp 2104 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
imp 2262 22200
imp 22201 3187
imp 22202 89
imp 22203 3190
imp 22176 22204
imp 22135 22205
all 22206
all 22207
all 22208
+ 2854 142
spec 3197 22210 4576
spec 22209 476 22211
spec 22095 5 22212
spec 21982 127 22213
spec 21905 1 22214
mp 21508 22215 4576
+ 2854 540
s 22210
= 21438 1
* 350 476
+ 142 22220
+ 51 22221
= 1 21767
= 21767 1
+ 22221 51
* 476 304
+ 350 22226
+ 22227 51
= 22228 1
+ 51 22220
+ 142 22230
spec 18637 22220 18643
+ 22220 51
+ 142 22233
+ 22226 51
+ 350 22235
= 22236 1895
+ 22226 1
+ 1 22226
= 22238 22239
spec 15 22220 4576
spec 22240 51 22241
refl 22234
law 22243
subst 22237 22233 22230 22242 22244
+ 22227 1
+ 350 22238
= 22246 22247
+ 17364 1
= 22249 18638
all 22250
spec 23 142 4576
spec 22251 22220 22252
spec 22248 51 22253
subst 22229 22234 22231 22245 22254
subst 22229 22231 22222 22232 22255
s 22221
= 1 22228
+ 22221 0
s 22259
+ 22227 0
s 22261
= 22262 208
add0 22221
law 22264
refl 22260
law 22266
subst 22263 22259 22221 22265 22267
addS 22221 0
law 22269
subst 22229 22260 22257 22268 22270
refl 22225
law 22272
subst 22258 22225 22257 22271 22273
= 21767 208
= 21766 1
+ 22220 142
spec 22240 142 22241
= 21766 12066
= 2757 19154
spec 66 476 4576
spec 22280 350 22281
refl 22210
law 22283
subst 22279 2854 22220 22282 22284
subst 22276 22277 22221 22278 22285
refl 22218
law 22287
subst 22275 22210 22221 22286 22288
subst 22224 22257 22225 22274 22289
subst 22224 22225 22222 22256 22290
subst 22223 22218 22222 22291 22288
+ 22220 14769
+ 22226 17263
= 22294 1
+ 51 22277
+ 22226 350
+ 51 22297
= 22298 673
refl 22296
law 22300
subst 22299 22277 22221 22278 22301
+ 22226 673
+ 51 22238
= 22303 22304
* 304 324
+ 22306 8
+ 22306 1
+ 5 22308
= 22307 22309
all 22310
spec 34 22220 4576
spec 22311 51 22312
spec 22305 142 22313
subst 22295 22296 22222 22302 22314
+ 22220 540
+ 22226 351
= 22317 22238
= 351 1
= 1 14781
= 14781 1
+ 142 0
s 22322
= 14413 208
add0 142
law 22325
refl 22323
law 22327
subst 22324 22322 142 22326 22328
addS 142 0
law 22330
subst 22321 22323 540 22329 22331
refl 14624
law 22333
subst 22320 14624 540 22332 22334
subst 22319 14624 14769 14786 22335
refl 22316
law 22337
subst 22318 540 14769 22336 22338
+ 1 351
= 21438 22340
refl 22217
law 22342
subst 22341 2854 22220 22282 22343
subst 22219 22316 22293 22339 22344
subst 22219 22293 22222 22315 22345
subst 22219 22222 22218 22292 22346
subst 16123 22217 22218 22347 4576
mp 21834 22216 22348
subst 12330 22217 22218 22347 4576
mp 21794 22349 22350
subst 7173 8 17 21765 22351
mp 21502 4576 22352
intro 22353
gen 22354
mp 21467 21501 22355
intro 22356
dne 22357
mp 37 4576 22358
intro 22359
gen 22360
mp 21391 21437 22361
intro 22362
dne 22363
intro 22364
intro 22365
gen 22366
gen 22367
intro 22368
intro 22369
gen 22370
mp 21204 21347 22371
gen 22372
gen 22373
mp 3382 21150 22374
intro 22375
= 391 868
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
= 59 2493
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
= 3215 0
imp 22387 285
= 64 22210
imp 22389 89
imp 378 22390
imp 22391 89
imp 22392 89
all 22393
imp 22394 89
imp 22387 89
imp 22396 396
imp 389 22397
imp 22398 89
imp 22395 22399
imp 22400 89
imp 22401 89
imp 22388 22402
imp 22403 89
imp 22404 89
imp 286 22405
imp 22406 89
imp 22407 89
all 22408
imp 22409 89
imp 280 22410
imp 22411 414
imp 22412 89
imp 22413 206
all 22414
imp 22386 22415
spec 3207 1426 4576
spec 22416 17 22417
spec 196 1 4576
imp 1050 201
imp 2549 22420
imp 123 12996
imp 469 22422
all 22423
spec 140 208 4576
spec 22424 17 22425
spec 22421 1 22426
mp 846 22427 4576
imp 207 1050
imp 1395 22429
spec 3211 17 4576
spec 22430 1 22431
= 391 784
imp 22433 89
all 22434
imp 22435 89
= 1391 2492
imp 22437 89
all 22438
imp 22439 89
+ 2492 5
= 1391 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 1395
imp 22440 22446
= 1834 18
imp 22448 89
all 22449
imp 22450 89
imp 22451 1838
imp 1927 22452
all 22453
spec 2378 17 4576
spec 22454 69 22455
spec 22447 1 22456
= 69 69
spec 22434 5 4576
refl 69
law 22460
mp 22458 22459 22461
intro 22462
mp 22436 22457 22463
mp 22380 22464 4576
mp 395 22432 22465
spec 8019 1 8020
mp 686 22467 4576
mp 8017 22468 15328
intro 22469
mp 207 22466 22470
mp 136 22428 22471
mp 195 22419 22472
intro 22473
mp 22381 22418 22474
intro 22475
intro 22476
gen 22477
gen 22478
gen 22479
mp 3247 22376 22480
intro 22481
all 3840
imp 22483 89
= 128 163
imp 22485 89
all 22486
imp 22487 89
= 143 161
imp 22489 89
all 22490
imp 22491 89
imp 13164 1050
imp 22492 22493
= 1895 17
imp 22495 89
all 22496
imp 22497 89
imp 123 13958
imp 22498 22499
all 22500
spec 140 17 4576
spec 22501 70 22502
spec 22494 5 22503
= 143 2429
imp 22505 89
all 22506
imp 22507 89
imp 686 22508
spec 715 17 4576
spec 22509 1 22510
spec 11485 1 11486
spec 112 1 4576
mp 112 22512 22513
subst 206 0 1 4576 11810
mp 206 4576 22515
intro 22516
mp 8018 22514 22517
mp 686 22511 22518
mp 22488 22504 22519
= 163 1
imp 22521 13164
spec 125 70 4576
spec 22522 5 22523
mp 1574 22524 4576
mp 22484 22520 22525
intro 22526
= 163 391
refl 70
law 22529
subst 22528 1 0 4576 22530
subst 22521 16451 0 16453 22531
= 1 163
subst 22533 70 5 4576 22530
subst 2507 70 0 22532 22534
mp 285 4576 22535
intro 22536
mp 207 22527 22537
mp 132 4576 22538
intro 22539
gen 22540
mp 1576 4576 22541
intro 22542
dne 22543
intro 22544
intro 22545
gen 22546
gen 22547
mp 3212 22482 22548
intro 22549
mp 413 4576 4576
intro 22551
intro 22552
mp 415 4576 22553
intro 22554
dne 22555
mp 412 22556 4576
mp 206 4576 22557
intro 22558
imp 2165 206
= 70 127
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
imp 3978 206
all 22566
imp 396 22567
spec 3203 5 4576
spec 22568 17 22569
mp 22565 22570 4576
spec 22560 1 22571
mp 411 4576 4576
intro 22573
intro 22574
mp 415 4576 22575
intro 22576
dne 22577
mp 280 22578 4576
mp 410 22572 22579
mp 206 4576 22580
intro 22581
mp 412 22559 22582
intro 22583
dne 22584
intro 22585
gen 22586
intro 22587
gen 22588
gen 22589
mp 3208 22550 22590
intro 22591
imp 1345 429
imp 1347 429
imp 657 1364
all 22595
all 22596
imp 22597 1614
imp 22598 89
imp 22599 89
imp 303 22600
imp 22601 89
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
= 1653 127
imp 22609 89
imp 22608 22610
imp 22611 89
imp 22612 89
all 22613
imp 22614 89
imp 2455 89
imp 1390 22616
imp 1389 22617
imp 22618 89
imp 22615 22619
imp 22620 89
imp 22621 89
imp 22594 22622
imp 22623 89
imp 22624 89
imp 22593 22625
imp 22626 89
imp 1899 429
imp 287 429
imp 657 1817
all 22630
all 22631
imp 22632 1614
imp 22633 89
imp 22634 89
imp 303 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 22643 380
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 2092
imp 22649 89
imp 22650 89
imp 22629 22651
imp 22652 89
imp 22653 89
imp 22628 22654
imp 22655 89
imp 22656 1347
imp 1939 22657
= 1653 476
imp 22659 89
imp 3672 22660
imp 22661 89
imp 22662 89
all 22663
imp 22664 89
= 2757 127
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 2711 22670
imp 2698 22671
imp 22672 89
imp 22665 22673
imp 22674 89
imp 22675 89
imp 20880 22676
imp 22677 89
imp 22678 89
imp 3658 22679
imp 22680 89
= 142 5
imp 3535 22682
imp 22681 22683
all 22684
all 22685
= 1653 304
imp 22687 89
imp 19917 22688
imp 22689 89
imp 22690 89
all 22691
imp 22692 89
= 5038 127
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
imp 7459 22698
imp 5037 22699
imp 22700 89
imp 22693 22701
imp 22702 89
imp 22703 89
imp 8358 22704
imp 22705 89
imp 22706 89
imp 19901 22707
imp 22708 89
imp 19698 2076
imp 22709 22710
all 22711
all 22712
all 22713
imp 12405 2009
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
imp 2019 20216
imp 5146 22720
imp 22721 89
imp 22719 22722
imp 22723 89
imp 22724 89
imp 1977 22725
imp 22726 89
imp 22727 89
imp 12391 22728
imp 22729 89
imp 5137 2054
imp 22731 89
imp 22732 89
all 22733
imp 22734 89
imp 2019 5152
imp 5146 22736
imp 22737 89
imp 22735 22738
imp 22739 89
imp 22740 89
imp 2038 22741
imp 22742 89
imp 22743 89
imp 5107 22744
imp 22745 89
imp 22746 2076
imp 22730 22747
all 22748
all 22749
all 22750
all 22751
spec 2083 127 4576
spec 22752 17 22753
spec 22714 5 22754
spec 22686 1 22755
spec 2079 0 22756
spec 22658 17 22757
mp 1407 22758 4576
intro 11810
mp 22593 4576 22760
mp 22594 4576 22760
imp 657 344
all 22763
all 22764
imp 22765 661
imp 22766 89
imp 22767 89
imp 303 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
* 51 17
= 22777 17
imp 22778 89
imp 22776 22779
imp 22780 89
spec 22613 51 4576
spec 1259 127 4576
mp 22776 4576 22783
spec 56 17 4576
mp 22778 22784 22785
intro 22786
mp 22781 22782 22787
intro 22788
mp 22615 4576 22789
intro 4576
intro 22791
mp 22618 22790 22792
intro 22793
mp 22621 22762 22794
intro 22795
mp 22624 22761 22796
intro 22797
mp 22627 22759 22798
mp 285 4576 22799
intro 22800
gen 22801
mp 1409 4576 22802
intro 22803
dne 22804
intro 22805
gen 22806
intro 22807
gen 22808
gen 22809
mp 3204 22592 22810
intro 22811
= 17 150
imp 16827 3694
imp 22814 89
imp 22815 89
all 22816
= 127 148
= 1 475
refl 148
law 22820
subst 22819 148 14608 14818 22821
imp 2716 2710
imp 1347 2710
imp 482 2735
all 22825
all 22826
imp 22827 6242
imp 22828 89
imp 22829 89
imp 303 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 1380
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
imp 22843 4543
imp 22844 89
imp 22845 89
imp 22824 22846
imp 22847 89
imp 22848 89
imp 22823 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 2989 22854
imp 2991 1976
imp 22856 89
imp 22855 22857
imp 22858 89
imp 16561 287
imp 2749 16564
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 16570 2798
imp 2698 22866
imp 22867 89
imp 22865 22868
imp 22869 89
imp 22870 89
imp 22860 22871
imp 22872 89
imp 22873 89
imp 2717 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 2989 22879
imp 22880 2993
imp 22881 89
* 1847 17
= 22883 0
imp 22884 1976
* 542 127
= 64 22886
imp 22887 89
imp 3672 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
imp 22884 89
imp 22894 2798
imp 2698 22895
imp 22896 89
imp 22893 22897
imp 22898 89
imp 22899 89
imp 22885 22900
imp 22901 89
imp 22902 89
imp 3658 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 2989 22908
imp 22909 3691
imp 22910 89
= 22886 0
imp 22912 2710
* 504 142
= 64 22914
imp 22915 89
imp 20914 22916
imp 22917 89
imp 22918 89
all 22919
imp 22920 89
imp 22912 89
imp 22922 5043
imp 5037 22923
imp 22924 89
imp 22921 22925
imp 22926 89
imp 22927 89
imp 22913 22928
imp 22929 89
imp 22930 89
imp 20899 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 2709 22936
imp 5059 1976
imp 22938 89
imp 22937 22939
imp 22940 89
imp 17023 1976
imp 12632 17026
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 17032 5043
imp 5037 22948
imp 22949 89
imp 22947 22950
imp 22951 89
imp 22952 89
imp 22942 22953
imp 22954 89
imp 22955 89
imp 12618 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 2709 22961
imp 22962 12651
imp 22963 89
imp 5028 380
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 390 5043
imp 5037 22970
imp 22971 89
imp 22969 22972
imp 22973 89
imp 22974 89
imp 288 22975
imp 22976 89
imp 22977 89
imp 4998 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 2709 22983
imp 22984 5061
imp 22985 89
= 142 128
imp 22986 22987
imp 22964 22988
imp 22941 22989
= 22914 0
imp 22991 5934
* 3098 350
= 64 22993
imp 22994 89
imp 17432 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 22991 89
imp 23001 5152
imp 5146 23002
imp 23003 89
imp 23000 23004
imp 23005 89
imp 23006 89
imp 22992 23007
imp 23008 89
imp 23009 89
imp 17418 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
imp 5101 23015
imp 23016 17451
imp 23017 89
imp 17137 1347
imp 12306 17140
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 17146 5152
imp 5146 23025
imp 23026 89
imp 23024 23027
imp 23028 89
imp 23029 89
imp 23019 23030
imp 23031 89
imp 23032 89
imp 12292 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
imp 5101 23038
imp 23039 12328
imp 23040 89
imp 22746 89
all 23042
imp 23043 89
imp 5101 23044
imp 23045 5170
imp 23046 89
imp 23047 8580
imp 23041 23048
imp 23018 23049
all 23050
= 22993 0
imp 23052 287
* 4274 476
= 64 23054
imp 23055 89
imp 12724 23056
imp 23057 89
imp 23058 89
all 23059
imp 23060 89
imp 23052 89
imp 23062 5363
imp 5357 23063
imp 23064 89
imp 23061 23065
imp 23066 89
imp 23067 89
imp 23053 23068
imp 23069 89
imp 23070 89
imp 12710 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
imp 5312 23076
imp 23077 12743
imp 23078 89
imp 17214 1347
imp 12353 17217
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
imp 17223 5363
imp 5357 23086
imp 23087 89
imp 23085 23088
imp 23089 89
imp 23090 89
imp 23080 23091
imp 23092 89
imp 23093 89
imp 12339 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 5312 23099
imp 23100 12375
imp 23101 89
imp 5312 19817
imp 23103 5381
imp 23104 89
imp 23105 2966
imp 23102 23106
imp 23079 23107
all 23108
all 23109
* 4274 142
= 23111 0
imp 23112 287
* 4141 350
= 64 23114
imp 23115 89
imp 12774 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
imp 23112 89
imp 23122 5539
imp 5533 23123
imp 23124 89
imp 23121 23125
imp 23126 89
imp 23127 89
imp 23113 23128
imp 23129 89
imp 23130 89
imp 12760 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 5488 23136
imp 23137 12796
imp 23138 89
= 4274 0
imp 23140 1347
= 64 4141
imp 23142 89
imp 12819 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 23140 89
imp 23149 5539
imp 5533 23150
imp 23151 89
imp 23148 23152
imp 23153 89
imp 23154 89
imp 23141 23155
imp 23156 89
imp 23157 89
imp 12805 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 5488 23163
imp 23164 12838
imp 23165 89
imp 5793 2966
imp 23166 23167
imp 23139 23168
all 23169
all 23170
all 23171
imp 207 23172
imp 16570 23173
imp 12878 2893
imp 23175 89
imp 23176 89
all 23177
imp 23178 89
imp 2862 5647
imp 5641 23180
imp 23181 89
imp 23179 23182
imp 23183 89
imp 23184 89
imp 2891 23185
imp 23186 89
imp 23187 89
imp 12864 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 5596 23193
imp 23194 12900
imp 23195 89
imp 12923 2915
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 2711 5647
imp 5641 23202
imp 23203 89
imp 23201 23204
imp 23205 89
imp 23206 89
imp 2913 23207
imp 23208 89
imp 23209 89
imp 12909 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 5596 23215
imp 23216 12942
imp 23217 89
imp 5844 2966
imp 23218 23219
imp 23196 23220
all 23221
all 23222
all 23223
imp 207 23224
imp 1501 23225
all 23226
spec 3015 350 4576
spec 23227 577 23228
spec 23174 5 23229
mp 16541 23230 18568
= 0 5
spec 8019 5 8020
spec 11492 5 11493
mp 4756 23234 4576
mp 682 23233 23235
mp 23232 23236 15309
intro 23237
mp 1501 23231 23238
spec 23110 127 23239
spec 23051 17 23240
spec 22990 142 23241
imp 20914 1495
imp 23243 89
imp 23244 89
all 23245
imp 23246 89
imp 23247 12250
imp 23248 89
imp 23249 89
imp 6209 23250
imp 23251 89
imp 23252 89
imp 20899 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
imp 2709 23258
imp 23259 22939
imp 23260 89
s 22914
+ 23262 1
= 23263 16802
imp 23264 89
all 23265
imp 23266 89
+ 16807 22914
= 17 23268
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
imp 23267 23273
imp 23274 89
imp 23275 89
imp 16799 23276
imp 23277 89
imp 23278 89
imp 303 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
= 541 16884
imp 23288 89
all 23289
imp 23290 89
+ 16889 142
= 17 23292
imp 23293 89
all 23294
imp 23295 89
imp 23296 89
imp 23291 23297
imp 23298 89
imp 23299 89
imp 16881 23300
imp 23301 89
imp 23302 89
imp 303 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 16909 119
imp 23311 23312
= 541 16992
imp 23314 89
all 23315
imp 23316 89
+ 16997 142
= 17 23318
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
imp 23317 23323
imp 23324 89
imp 23325 89
imp 16989 23326
imp 23327 89
imp 23328 89
imp 303 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 17017 119
imp 23337 23338
all 23339
spec 2240 577 4576
spec 23340 1 23341
spec 23313 578 23342
mp 16827 23343 4576
* 3098 127
s 23345
+ 23346 1
= 23347 16884
imp 23348 89
all 23349
imp 23350 89
+ 16889 23345
= 17 23352
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
imp 23351 23357
imp 23358 89
imp 23359 89
imp 16881 23360
imp 23361 89
imp 23362 89
imp 303 23363
imp 23364 89
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
all 23369
imp 23370 89
imp 10949 23371
spec 1224 476 4576
spec 23372 5 23373
mp 4756 23374 4576
mp 23287 23344 23375
subst 23261 1 578 23376 4576
mp 22911 23242 23377
mp 22882 23378 4576
mp 22859 23379 4576
subst 7173 14608 148 22822 23380
intro 23381
mp 3693 4576 4576
intro 23383
intro 23384
mp 22814 4576 23385
intro 23386
dne 23387
mp 3693 23382 23388
intro 23389
mp 16827 4576 4576
intro 23391
intro 23392
mp 22814 4576 23393
intro 23394
dne 23395
mp 16827 23390 23396
intro 23397
mp 22815 23398 4576
mp 22818 4576 23399
intro 23400
gen 23401
mp 22817 4576 23402
intro 23403
dne 23404
intro 23405
mp 3091 4576 4576
intro 23407
intro 23408
mp 3093 4576 23409
intro 23410
dne 23411
mp 3091 23406 23412
intro 23413
mp 3043 4576 4576
intro 23415
intro 23416
mp 3093 4576 23417
intro 23418
dne 23419
mp 3043 23414 23420
intro 23421
mp 3094 23422 4576
mp 22813 4576 23423
intro 23424
gen 23425
mp 3096 4576 23426
intro 23427
dne 23428
intro 23429
intro 23430
intro 23431
gen 23432
gen 23433
gen 23434
gen 23435
gen 23436
mp 3198 22812 23437
intro 23438
imp 2200 686
all 23440
imp 3018 23441
all 23442
imp 2187 686
all 23444
ind 3018
subst 258 1 51 15043 12611
spec 677 0 4576
subst 686 51 1 23447 23448
intro 23449
gen 23450
mp 23445 23446 23451
subst 274 5 2215 4576 10447
= 673 348
imp 23454 89
all 23455
imp 23456 89
= 673 540
imp 23458 89
all 23459
imp 23460 89
= 673 983
imp 23462 89
all 23463
imp 23464 89
imp 686 23465
imp 23461 23466
spec 693 183 4576
spec 23467 1 23468
spec 677 17 4576
mp 23457 23469 23470
imp 604 686
spec 23472 1 4576
mp 2214 23473 4576
mp 686 23471 23474
subst 686 2215 5 23453 23475
intro 23476
mp 2216 23477 15234
intro 23478
mp 2214 23479 15239
intro 23480
mp 2219 23481 4576
mp 682 4576 23482
intro 23483
gen 23484
mp 2221 15097 23485
intro 23486
dne 23487
intro 23488
gen 23489
intro 23490
gen 23491
mp 23443 23452 23492
mp 3019 23439 23493
intro 23494
= 1 18
= 13 0
mp 2997 4576 4576
intro 23498
intro 23499
mp 2999 4576 23500
intro 23501
dne 23502
mp 2991 23503 4576
subst 274 5 0 23504 10447
= 2 0
mp 3002 4576 4576
intro 23507
intro 23508
mp 3004 4576 23509
intro 23510
dne 23511
mp 2991 23512 4576
subst 258 1 0 23513 12611
add0 0
law 23515
subst 23506 0 1 23514 23516
subst 23497 0 5 23505 23517
refl 8
law 23519
subst 23496 8 0 23518 23520
mp 2992 4576 4576
intro 23522
intro 23523
mp 2994 4576 23524
intro 23525
dne 23526
mp 2991 23527 4576
subst 11500 0 8 23521 23528
mp 2966 4576 23529
intro 23530
imp 19602 1976
imp 12632 19605
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 19611 5043
imp 5037 23538
imp 23539 89
imp 23537 23540
imp 23541 89
imp 23542 89
imp 23532 23543
imp 23544 89
imp 23545 89
imp 12618 23546
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
imp 19917 7453
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 23556 19690
imp 23557 89
imp 23558 89
imp 8358 23559
imp 23560 89
imp 23561 89
imp 19901 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 5028 2915
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 2711 5043
imp 5037 23573
imp 23574 89
imp 23572 23575
imp 23576 89
imp 23577 89
imp 3522 23578
imp 23579 89
imp 23580 89
imp 4998 23581
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
= 127 25
imp 23586 23587
imp 23567 23588
imp 23551 23589
= 3753 0
imp 23591 2710
= 64 3257
imp 23593 89
imp 12674 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23591 89
imp 23600 5152
imp 5146 23601
imp 23602 89
imp 23599 23603
imp 23604 89
imp 23605 89
imp 23592 23606
imp 23607 89
imp 23608 89
imp 12660 23609
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 6061 1347
imp 12306 7137
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 19749
imp 23621 89
imp 23622 89
imp 23615 23623
imp 23624 89
imp 23625 89
imp 12292 23626
imp 23627 89
imp 23628 89
all 23629
imp 23630 89
imp 5137 7453
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 7459 5152
imp 5146 23637
imp 23638 89
imp 23636 23639
imp 23640 89
imp 23641 89
imp 7437 23642
imp 23643 89
imp 23644 89
imp 5107 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23650 8476
imp 23631 23651
imp 23614 23652
all 23653
= 3257 0
imp 23655 287
= 64 3745
imp 23657 89
imp 12724 23658
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
imp 23655 89
imp 23664 5363
imp 5357 23665
imp 23666 89
imp 23663 23667
imp 23668 89
imp 23669 89
imp 23656 23670
imp 23671 89
imp 23672 89
imp 12710 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 7281 1347
imp 12353 7688
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 7694 5363
imp 5357 23685
imp 23686 89
imp 23684 23687
imp 23688 89
imp 23689 89
imp 23679 23690
imp 23691 89
imp 23692 89
imp 12339 23693
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 5348 7137
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 7143 5363
imp 5357 23704
imp 23705 89
imp 23703 23706
imp 23707 89
imp 23708 89
imp 7556 23709
imp 23710 89
imp 23711 89
imp 5318 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
imp 23717 2966
imp 23698 23718
imp 23678 23719
all 23720
all 23721
* 503 142
= 23723 0
imp 23724 287
* 532 350
= 64 23726
imp 23727 89
imp 12774 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 23724 89
imp 23734 5539
imp 5533 23735
imp 23736 89
imp 23733 23737
imp 23738 89
imp 23739 89
imp 23725 23740
imp 23741 89
imp 23742 89
imp 12760 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
imp 7283 1347
imp 12819 7313
imp 23750 89
imp 23751 89
all 23752
imp 23753 89
imp 7319 5539
imp 5533 23755
imp 23756 89
imp 23754 23757
imp 23758 89
imp 23759 89
imp 23749 23760
imp 23761 89
imp 23762 89
imp 12805 23763
imp 23764 89
imp 23765 89
all 23766
imp 23767 89
imp 5790 2966
imp 23768 23769
imp 23748 23770
all 23771
all 23772
all 23773
imp 207 23774
imp 2711 23775
imp 2709 23776
imp 5841 2966
imp 23215 23778
imp 23193 23779
all 23780
all 23781
all 23782
imp 207 23783
imp 1501 23784
imp 5101 23785
all 23786
spec 2977 350 4576
spec 23787 142 23788
spec 23777 127 23789
mp 2989 23790 4576
mp 2019 23791 4576
mp 390 23792 4576
spec 23722 17 23793
spec 23654 5 23794
spec 23590 1 23795
mp 2990 4576 4576
intro 23797
intro 23798
mp 2994 4576 23799
intro 23800
dne 23801
mp 2989 23802 4576
mp 2912 23796 23803
mp 2996 4576 4576
intro 23805
intro 23806
mp 2999 4576 23807
intro 23808
dne 23809
mp 2989 23810 4576
mp 2934 23804 23811
mp 3001 4576 4576
intro 23813
intro 23814
mp 3004 4576 23815
intro 23816
dne 23817
mp 2989 23818 4576
mp 2965 23812 23819
mp 2966 4576 23820
intro 23821
mp 2991 23531 23822
intro 23823
dne 23824
intro 23825
intro 23826
intro 23827
gen 23828
gen 23829
gen 23830
intro 23831
intro 23832
gen 23833
gen 23834
gen 23835
mp 3016 23495 23836
intro 23837
= 127 18
imp 12242 2915
imp 23840 89
imp 23841 89
all 23842
imp 23843 89
imp 23844 23575
imp 23845 89
imp 23846 89
imp 2913 23847
imp 23848 89
imp 23849 89
imp 12228 23850
imp 23851 89
imp 23852 89
all 23853
= 142 2810
imp 23655 285
imp 5348 23658
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 23861 23667
imp 23862 89
imp 23863 89
imp 23856 23864
imp 23865 89
imp 23866 89
imp 5318 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
= 1 18040
imp 23872 23873
imp 4997 2811
imp 19602 2811
imp 2820 5014
all 23877
all 23878
imp 23879 2841
imp 23880 89
imp 23881 89
imp 303 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
= 2853 3753
imp 23891 89
imp 23890 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
= 5038 69
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 19611 23902
imp 5037 23903
imp 23904 89
imp 23897 23905
imp 23906 89
imp 23907 89
imp 23876 23908
imp 23909 89
imp 23910 89
imp 23875 23911
imp 23912 89
= 18040 0
imp 5106 23914
imp 23591 23914
imp 4384 5123
all 23917
all 23918
imp 23919 4405
imp 23920 89
imp 23921 89
imp 303 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 23594
imp 23931 89
imp 23932 89
all 23933
imp 23934 89
imp 23935 23603
imp 23936 89
imp 23937 89
imp 23916 23938
imp 23939 89
imp 23940 89
imp 23915 23941
imp 23942 89
= 3745 0
imp 23944 285
= 64 3248
imp 23946 89
imp 5524 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23944 89
imp 23953 5539
imp 5533 23954
imp 23955 89
imp 23952 23956
imp 23957 89
imp 23958 89
imp 23945 23959
imp 23960 89
imp 23961 89
imp 5494 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
= 1 10699
imp 23967 23968
all 23969
imp 23943 23970
= 3248 0
imp 23972 285
= 64 16465
imp 23974 89
imp 5632 23975
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
imp 23972 89
imp 23981 5647
imp 5641 23982
imp 23983 89
imp 23980 23984
imp 23985 89
imp 23986 89
imp 23973 23987
imp 23988 89
imp 23989 89
imp 5602 23990
imp 23991 89
imp 23992 89
all 23993
imp 23994 89
imp 23995 274
all 23996
imp 23869 23997
all 23998
imp 5924 274
all 24000
imp 5550 24001
all 24002
all 24003
spec 2337 304 4576
spec 24004 2854 24005
spec 23999 2810 24006
spec 23971 59 24007
imp 19917 20156
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
imp 24013 20169
imp 24014 89
imp 24015 89
imp 8358 24016
imp 24017 89
imp 24018 89
imp 19901 24019
imp 24020 89
imp 15502 20206
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 24026 20219
imp 24027 89
imp 24028 89
imp 7121 24029
imp 24030 89
imp 24031 89
imp 15488 24032
imp 24033 89
imp 12405 7453
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 24039 23639
imp 24040 89
imp 24041 89
imp 8358 24042
imp 24043 89
imp 24044 89
imp 12391 24045
imp 24046 89
* 1 163
= 24048 3257
imp 24049 89
imp 23930 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
= 5147 163
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
imp 23600 24060
imp 5146 24061
imp 24062 89
imp 24055 24063
imp 24064 89
imp 24065 89
imp 23916 24066
imp 24067 89
imp 24068 89
imp 23915 24069
imp 24070 89
imp 24047 24071
imp 24034 24072
imp 7459 24073
imp 7143 24074
imp 5312 24075
imp 7281 2710
= 1916 503
imp 24078 89
imp 16696 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
= 5358 17
imp 24085 89
all 24086
imp 24087 89
imp 24088 89
imp 7694 24089
imp 5357 24090
imp 24091 89
imp 24084 24092
imp 24093 89
imp 24094 89
imp 24077 24095
imp 24096 89
imp 24097 89
imp 16682 24098
imp 24099 89
imp 16847 7137
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 23706
imp 24106 89
imp 24107 89
imp 7121 24108
imp 24109 89
imp 24110 89
imp 16833 24111
imp 24112 89
= 10699 0
imp 5317 24114
imp 23655 24114
imp 10775 5334
all 24117
all 24118
= 349 10781
imp 24120 89
all 24121
imp 24122 89
+ 10786 127
= 17 24124
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
imp 24123 24129
imp 24130 89
imp 24131 89
imp 24119 24132
imp 24133 89
imp 24134 89
imp 303 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
all 24141
imp 24142 89
= 2853 3745
imp 24144 89
imp 24143 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
= 5358 69
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
imp 23664 24155
imp 5357 24156
imp 24157 89
imp 24150 24158
imp 24159 89
imp 24160 89
imp 24116 24161
imp 24162 89
imp 24163 89
imp 24115 24164
imp 24165 89
imp 24113 24166
imp 24100 24167
imp 7143 24168
imp 7694 24169
imp 5488 24170
all 24171
imp 5493 5934
imp 7283 5934
imp 4475 5510
all 24175
all 24176
imp 24177 8498
imp 24178 89
imp 24179 89
imp 303 24180
imp 24181 89
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
= 1916 532
imp 24189 89
imp 24188 24190
imp 24191 89
imp 24192 89
all 24193
imp 24194 89
= 5534 17
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 7319 24200
imp 5533 24201
imp 24202 89
imp 24195 24203
imp 24204 89
imp 24205 89
imp 24174 24206
imp 24207 89
imp 24208 89
imp 24173 24209
imp 24210 89
imp 12819 7688
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
imp 7694 5539
imp 5533 24217
imp 24218 89
imp 24216 24219
imp 24220 89
imp 24221 89
imp 23679 24222
imp 24223 89
imp 24224 89
imp 12805 24225
imp 24226 89
= 19419 0
imp 5493 24228
imp 23944 24228
+ 2719 324
= 184 24231
imp 24232 89
all 24233
imp 24234 89
imp 24235 5510
all 24236
all 24237
s 14196
* 24239 5
s 24240
= 349 24241
imp 24242 89
all 24243
imp 24244 89
* 1 24241
+ 24246 127
= 17 24247
imp 24248 89
all 24249
imp 24250 89
imp 24251 89
imp 24245 24252
imp 24253 89
imp 24254 89
imp 24238 24255
imp 24256 89
imp 24257 89
imp 303 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
= 2853 3248
imp 24267 89
imp 24266 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
= 5534 69
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
imp 23953 24278
imp 5533 24279
imp 24280 89
imp 24273 24281
imp 24282 89
imp 24283 89
imp 24230 24284
imp 24285 89
imp 24286 89
imp 24229 24287
imp 24288 89
imp 24227 24289
imp 24211 24290
imp 7694 24291
imp 7319 24292
imp 5596 24293
all 24294
all 24295
imp 7380 287
= 1916 478
imp 24298 89
imp 12878 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
= 5642 17
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 7416 24309
imp 5641 24310
imp 24311 89
imp 24304 24312
imp 24313 89
imp 24314 89
imp 24297 24315
imp 24316 89
imp 24317 89
imp 12864 24318
imp 24319 89
imp 12923 7313
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
imp 7319 5647
imp 5641 24326
imp 24327 89
imp 24325 24328
imp 24329 89
imp 24330 89
imp 23749 24331
imp 24332 89
imp 24333 89
imp 12909 24334
imp 24335 89
imp 5601 2811
imp 23972 2811
imp 2820 5618
all 24339
all 24340
imp 24341 2841
imp 24342 89
imp 24343 89
imp 303 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
= 2853 16465
imp 24353 89
imp 24352 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
= 5642 69
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
imp 23981 24364
imp 5641 24365
imp 24366 89
imp 24359 24367
imp 24368 89
imp 24369 89
imp 24338 24370
imp 24371 89
imp 24372 89
imp 24337 24373
imp 24374 89
imp 24336 24375
imp 24320 24376
imp 7319 24377
imp 7416 24378
imp 5858 24379
all 24380
all 24381
all 24382
imp 7528 287
= 1916 2719
imp 24385 89
imp 15964 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
= 5905 17
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
imp 7537 24396
imp 5904 24397
imp 24398 89
imp 24391 24399
imp 24400 89
imp 24401 89
imp 24384 24402
imp 24403 89
imp 24404 89
imp 15950 24405
imp 24406 89
imp 16044 2054
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 5913
imp 24413 89
imp 24414 89
imp 2127 24415
imp 24416 89
imp 24417 89
imp 16030 24418
imp 24419 89
imp 5863 2811
= 21723 0
imp 24422 2811
imp 2820 5881
all 24424
all 24425
imp 24426 2841
imp 24427 89
imp 24428 89
imp 303 24429
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
* 2719 350
= 2853 24438
imp 24439 89
imp 24437 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
imp 24422 89
= 5905 69
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
imp 24446 24451
imp 5904 24452
imp 24453 89
imp 24445 24454
imp 24455 89
imp 24456 89
imp 24423 24457
imp 24458 89
imp 24459 89
imp 24421 24460
imp 24461 89
imp 24420 24462
imp 24407 24463
imp 2019 24464
imp 7537 24465
imp 5945 24466
all 24467
all 24468
all 24469
all 24470
imp 8372 2751
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
= 5999 17
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
imp 2711 24481
imp 5997 24482
imp 24483 89
imp 24476 24484
imp 24485 89
imp 24486 89
imp 2718 24487
imp 24488 89
imp 24489 89
imp 8357 24490
imp 24491 89
imp 7256 2054
imp 24493 89
imp 24494 89
all 24495
imp 24496 89
imp 2019 6004
imp 5997 24498
imp 24499 89
imp 24497 24500
imp 24501 89
imp 24502 89
imp 2127 24503
imp 24504 89
imp 24505 89
imp 7242 24506
imp 24507 89
imp 5950 2811
imp 2820 5971
all 24510
all 24511
imp 24512 2841
imp 24513 89
imp 24514 89
imp 303 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24523 2856
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
= 5999 69
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
imp 2862 24533
imp 5997 24534
imp 24535 89
imp 24528 24536
imp 24537 89
imp 24538 89
imp 2815 24539
imp 24540 89
imp 24541 89
imp 24509 24542
imp 24543 89
imp 24508 24544
imp 24492 24545
imp 2019 24546
imp 2711 24547
imp 6202 24548
all 24549
all 24550
all 24551
all 24552
all 24553
spec 2889 304 4576
spec 24554 476 24555
spec 24471 350 24556
spec 24383 127 24557
spec 24296 17 24558
spec 24172 5 24559
spec 24076 1 24560
mp 5101 24561 4576
mp 7459 24562 4576
mp 2711 24563 4576
mp 24021 24564 4576
mp 23852 24565 4576
mp 23913 24008 24566
spec 23874 142 24567
mp 23614 24568 4576
mp 23855 4576 24569
intro 24570
gen 24571
mp 23854 4576 24572
intro 24573
dne 24574
mp 23839 4576 24575
intro 24576
gen 24577
mp 2933 4576 24578
intro 24579
dne 24580
intro 24581
intro 24582
intro 24583
gen 24584
gen 24585
gen 24586
intro 24587
intro 24588
intro 24589
gen 24590
gen 24591
gen 24592
mp 2978 23838 24593
intro 24594
imp 4997 23914
imp 19602 23914
imp 4384 5014
all 24598
all 24599
imp 24600 4405
imp 24601 89
imp 24602 89
imp 303 24603
imp 24604 89
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
* 1 784
= 24612 3753
imp 24613 89
imp 24611 24614
imp 24615 89
imp 24616 89
all 24617
imp 24618 89
= 5038 784
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 19611 24624
imp 5037 24625
imp 24626 89
imp 24619 24627
imp 24628 89
imp 24629 89
imp 24597 24630
imp 24631 89
imp 24632 89
imp 24596 24633
imp 24634 89
imp 19917 2751
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
imp 2711 20166
imp 5037 24641
imp 24642 89
imp 24640 24643
imp 24644 89
imp 24645 89
imp 2718 24646
imp 24647 89
imp 24648 89
imp 19901 24649
imp 24650 89
imp 5106 24114
imp 23591 24114
imp 10775 5123
all 24654
all 24655
imp 24656 24132
imp 24657 89
imp 24658 89
imp 303 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
* 1 2492
= 24668 3257
imp 24669 89
imp 24667 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
= 5147 2492
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
imp 23600 24680
imp 5146 24681
imp 24682 89
imp 24675 24683
imp 24684 89
imp 24685 89
imp 24653 24686
imp 24687 89
imp 24688 89
imp 24652 24689
imp 24690 89
= 5313 5
imp 24692 89
all 24693
imp 24694 89
imp 24695 251
imp 5357 24696
spec 20627 324 20628
spec 24697 51 24698
mp 5146 4576 4576
intro 24700
intro 24701
mp 5311 4576 24702
intro 24703
dne 24704
mp 5146 24699 24705
mp 5106 24706 4576
mp 20621 20622 24707
intro 24708
dne 24709
intro 24710
mp 24652 4576 24711
= 0 3753
= 673 3257
imp 24714 89
all 24715
imp 24716 89
spec 8019 3753 8020
= 673 12552
imp 24719 89
all 24720
imp 24721 89
imp 686 24722
imp 8016 24723
spec 693 304 4576
spec 24724 476 24725
= 0 304
imp 24727 89
= 2 324
imp 24729 89
all 24730
imp 24731 89
spec 11485 304 11486
spec 112 304 4576
mp 24732 24733 24734
subst 206 0 304 4576 11810
mp 6061 4576 24736
intro 24737
mp 24728 24735 24738
mp 12501 24726 24739
= 0 476
imp 24741 89
= 2 304
imp 24743 89
all 24744
imp 24745 89
spec 11485 476 11486
spec 112 476 4576
mp 24746 24747 24748
subst 206 0 476 4576 11810
mp 5934 4576 24750
intro 24751
mp 24742 24749 24752
mp 12464 24740 24753
mp 24717 24718 24754
= 1 3257
refl 3753
law 24757
subst 24756 3753 0 4576 24758
mp 24713 24755 24759
intro 24760
mp 23591 24761 4576
intro 24762
dne 24763
intro 24764
mp 24653 4576 24765
= 20729 4391
imp 24767 89
all 24768
imp 24769 89
+ 4396 2492
= 17 24771
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
imp 24770 24776
imp 24777 89
imp 24778 89
imp 24600 24779
imp 24780 89
imp 24781 89
imp 303 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
* 59 784
= 24791 3753
imp 24792 89
imp 24790 24793
imp 24794 89
spec 24673 59 4576
= 1719 10781
imp 24797 89
all 24798
imp 24799 89
+ 10786 1717
= 17 24801
imp 24802 89
all 24803
imp 24804 89
imp 24805 89
imp 24800 24806
imp 24807 89
imp 24808 89
imp 24656 24809
imp 24810 89
imp 24811 89
imp 303 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 15502 24820
imp 14277 5334
all 24822
all 24823
* 476 127
s 24825
+ 24826 1
= 24827 14283
imp 24828 89
all 24829
imp 24830 89
+ 14288 24825
= 17 24832
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 24831 24837
imp 24838 89
imp 24839 89
imp 24824 24840
imp 24841 89
imp 24842 89
imp 303 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
imp 20425 24851
all 24852
imp 12621 558
imp 24854 89
imp 24855 89
imp 303 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
+ 4104 476
= 184 24865
imp 24866 89
all 24867
imp 24868 89
imp 24869 5510
all 24870
all 24871
+ 478 142
s 24873
* 24874 5
s 24875
= 1719 24876
imp 24877 89
all 24878
imp 24879 89
* 1 24876
+ 24881 1717
= 17 24882
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
imp 24880 24887
imp 24888 89
imp 24889 89
imp 24872 24890
imp 24891 89
imp 24892 89
imp 303 24893
imp 24894 89
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 20504 24901
all 24902
all 24903
imp 12674 24904
imp 1097 5618
all 24906
all 24907
imp 24908 1173
imp 24909 89
imp 24910 89
imp 303 24911
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
imp 1713 5618
all 24920
all 24921
imp 24922 1737
imp 24923 89
imp 24924 89
imp 303 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
imp 24930 89
all 24931
imp 24932 89
imp 24919 24933
all 24934
all 24935
imp 20425 24936
all 24937
spec 1754 324 4576
spec 24938 350 24939
spec 24905 5 24940
mp 24864 24941 4576
spec 24853 142 24942
spec 24821 1 24943
mp 19917 24944 4576
mp 24790 4576 24945
* 69 2492
= 24947 1
* 11421 1916
* 2615 11421
= 24950 1
* 304 1916
* 324 11421
= 24953 5038
refl 24952
law 24955
subst 24954 1916 476 4576 24956
= 24950 20851
refl 24949
law 24959
subst 24958 11421 304 4576 24960
subst 24951 24952 3753 24957 24961
* 1 11389
= 1 24950
* 1 2620
* 5 24965
* 5 11418
* 17 24967
= 24968 1
* 64 2620
spec 20856 2620 20858
* 59 2620
* 69 11418
* 1 11418
= 24973 24974
refl 24972
law 24976
subst 24975 59 64 11511 24977
= 1 24973
spec 84 2620 20867
subst 24979 24972 24966 24980 24977
subst 24969 24972 24970 24978 24981
subst 24969 24970 24963 24971 24982
* 127 1916
* 5 24984
* 142 11421
* 17 24986
= 24987 70
= 24986 1
* 5 2492
= 24990 59
refl 24612
law 24992
subst 24991 784 2620 11454 24993
* 1653 17
* 20845 1
* 5 1391
= 24996 24997
spec 85 127 20857
spec 24998 17 24999
* 391 17
* 2429 127
= 25002 1653
spec 11440 1 11441
refl 25001
law 25005
subst 25003 391 1653 25004 25006
= 1 25002
* 2397 1
* 350 59
= 25009 25010
all 25011
spec 86 127 4576
spec 25012 1 25013
spec 11429 17 25014
subst 25008 25001 24984 25015 25006
subst 24989 25001 24995 25007 25016
subst 24989 24995 24612 25000 25017
subst 24989 24612 24965 24994 25018
refl 24985
law 25020
subst 24988 24984 24965 25019 25021
* 2615 1
* 17 1391
= 25023 25024
spec 11398 127 11399
spec 25025 1916 25026
subst 24951 24985 24966 25022 25027
subst 24951 24966 24963 24983 25028
subst 24964 24949 24963 25029 24960
* 64 784
* 10696 2492
= 25032 20854
refl 25031
law 25034
subst 25033 784 2620 11454 25035
= 24947 24668
refl 24791
law 25038
subst 25037 59 64 11511 25039
subst 24948 25031 24970 25036 25040
subst 24948 24970 24963 24971 25041
subst 24948 24963 24949 25030 25042
subst 24948 24949 3753 24962 25043
mp 24792 24946 25044
intro 25045
mp 24795 24796 25046
intro 25047
mp 24675 4576 25048
= 5147 142
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
= 5358 350
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
= 5358 2397
imp 25060 89
all 25061
imp 25062 89
imp 25063 89
imp 5363 25064
imp 25059 25065
imp 5488 25066
imp 5539 24278
imp 24200 25068
imp 5596 25069
all 25070
spec 2693 324 4576
spec 25071 127 25072
spec 25067 17 25073
mp 5312 25074 4576
= 3404 324
imp 25076 89
imp 12674 25077
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 7143 25054
imp 5146 25083
imp 25084 89
imp 25082 25085
imp 25086 89
imp 25087 89
imp 16138 25088
imp 25089 89
imp 25090 89
imp 12660 25091
imp 25092 89
imp 7281 5934
imp 15739 7688
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
imp 25099 23687
imp 25100 89
imp 25101 89
imp 25094 25102
imp 25103 89
imp 25104 89
imp 15724 25105
imp 25106 89
imp 25107 23686
imp 5524 7313
imp 25109 89
imp 25110 89
all 25111
imp 25112 89
imp 25113 23757
imp 25114 89
imp 25115 89
imp 8633 25116
imp 25117 89
imp 25118 89
imp 5494 25119
imp 25120 89
imp 25121 23756
all 25122
imp 5658 5649
all 25124
all 25125
spec 1956 324 4576
spec 25126 304 25127
spec 25123 350 25128
spec 25108 127 25129
mp 25093 25130 4576
mp 5146 25131 24705
mp 7143 25132 4576
mp 25054 25075 25133
imp 15502 22688
imp 25135 89
imp 25136 89
all 25137
imp 25138 89
imp 7459 20216
imp 5146 25140
imp 25141 89
imp 25139 25142
imp 25143 89
imp 25144 89
imp 16128 25145
imp 25146 89
imp 25147 89
imp 15488 25148
imp 25149 89
imp 16696 7137
imp 25151 89
imp 25152 89
all 25153
imp 25154 89
imp 25155 23706
imp 25156 89
imp 25157 89
imp 16138 25158
imp 25159 89
imp 25160 89
imp 16682 25161
imp 25162 89
imp 25163 23705
imp 5524 7688
imp 25165 89
imp 25166 89
all 25167
imp 25168 89
imp 25169 24219
imp 25170 89
imp 25171 89
imp 7672 25172
imp 25173 89
imp 25174 89
imp 5494 25175
imp 25176 89
imp 25177 24218
all 25178
spec 25126 476 25127
spec 25179 142 25180
spec 25164 17 25181
mp 25150 25182 4576
mp 5146 25183 24705
mp 7459 25184 4576
mp 20216 25134 25185
intro 25186
intro 25187
mp 24682 25049 25188
intro 25189
mp 24685 24766 25190
intro 25191
mp 24688 24712 25192
intro 25193
intro 25194
mp 2750 4576 4576
intro 25196
intro 25197
mp 24636 4576 25198
intro 25199
dne 25200
mp 2750 25195 25201
intro 25202
mp 19917 4576 4576
intro 25204
intro 25205
mp 24636 4576 25206
intro 25207
dne 25208
mp 19917 25203 25209
intro 25210
mp 24637 25211 4576
mp 24691 4576 25212
intro 25213
gen 25214
mp 24639 4576 25215
intro 25216
dne 25217
intro 25218
mp 24642 4576 4576
intro 25220
intro 25221
mp 24644 4576 25222
intro 25223
dne 25224
mp 24642 25219 25225
intro 25226
mp 24640 4576 4576
intro 25228
intro 25229
mp 24644 4576 25230
intro 25231
dne 25232
mp 24640 25227 25233
intro 25234
mp 24645 4576 4576
intro 25236
intro 25237
mp 24647 4576 25238
intro 25239
dne 25240
mp 24645 25235 25241
intro 25242
mp 2718 4576 4576
intro 25244
intro 25245
mp 24647 4576 25246
intro 25247
dne 25248
mp 2718 25243 25249
intro 25250
mp 24648 4576 4576
intro 25252
intro 25253
mp 24650 4576 25254
intro 25255
dne 25256
mp 24648 25251 25257
intro 25258
mp 19901 4576 4576
intro 25260
intro 25261
mp 24650 4576 25262
intro 25263
dne 25264
mp 19901 25259 25265
intro 25266
mp 24651 25267 4576
intro 25268
mp 2752 4576 25198
intro 25270
dne 25271
mp 2750 25269 25272
intro 25273
mp 2749 4576 4576
intro 25275
intro 25276
mp 2752 4576 25277
intro 25278
dne 25279
mp 2749 25274 25280
intro 25281
mp 2753 25282 4576
mp 24635 4576 25283
intro 25284
gen 25285
mp 2755 4576 25286
intro 25287
dne 25288
intro 25289
mp 2764 4576 4576
intro 25291
intro 25292
mp 2766 4576 25293
intro 25294
dne 25295
mp 2764 25290 25296
intro 25297
mp 2756 4576 4576
intro 25299
intro 25300
mp 2766 4576 25301
intro 25302
dne 25303
mp 2756 25298 25304
intro 25305
mp 2767 4576 4576
intro 25307
intro 25308
mp 2769 4576 25309
intro 25310
dne 25311
mp 2767 25306 25312
intro 25313
mp 2769 4576 25246
intro 25315
dne 25316
mp 2718 25314 25317
intro 25318
mp 2770 4576 4576
intro 25320
intro 25321
mp 2772 4576 25322
intro 25323
dne 25324
mp 2770 25319 25325
intro 25326
mp 2717 4576 4576
intro 25328
intro 25329
mp 2772 4576 25330
intro 25331
dne 25332
mp 2717 25327 25333
intro 25334
mp 2773 25335 4576
intro 25336
intro 25337
intro 25338
intro 25339
intro 25340
gen 25341
gen 25342
gen 25343
gen 25344
gen 25345
gen 25346
gen 25347
mp 2890 24595 25348
intro 25349
imp 702 395
imp 395 702
imp 25352 89
imp 25351 25353
imp 920 2659
all 25355
imp 803 256
imp 255 25357
all 25358
= 59 161
imp 25360 89
all 25361
imp 25362 89
imp 25363 255
imp 255 25363
imp 25365 89
imp 25364 25366
imp 25367 89
imp 25359 25368
all 25369
spec 2685 5 4576
spec 25370 1 25371
spec 2683 17 25372
mp 2259 4576 4576
intro 25374
intro 25375
mp 2261 4576 25376
intro 25377
dne 25378
spec 2258 1 25379
mp 920 25380 4576
mp 257 25381 4576
subst 920 1 127 25382 4576
mp 2455 4576 25383
intro 25384
dne 25385
intro 25386
intro 25387
gen 25388
mp 25356 25373 25389
mp 25351 4576 4576
intro 25391
intro 25392
mp 25354 25390 25393
intro 25394
dne 25395
mp 702 25396 4576
mp 395 4576 25397
intro 25398
intro 25399
intro 25400
intro 25401
gen 25402
gen 25403
gen 25404
mp 2694 25350 25405
intro 25406
imp 2624 255
imp 255 2624
imp 25409 89
imp 25408 25410
= 59 11418
imp 25412 89
all 25413
imp 25414 89
imp 25415 273
imp 273 25415
imp 25417 89
imp 25416 25418
imp 25419 89
imp 25359 25420
imp 25363 920
imp 920 25363
imp 25423 89
imp 25422 25424
imp 25425 89
imp 2661 25426
all 25427
spec 2673 5 4576
spec 25428 17 25429
spec 25421 1 25430
mp 2677 25431 4576
mp 25408 4576 4576
intro 25433
intro 25434
mp 25411 25432 25435
intro 25436
dne 25437
subst 1577 69 10696 11408 4576
mp 2624 25438 25439
intro 25440
mp 2678 4576 25441
= 1 784
subst 25443 69 10696 11408 22461
= 70 163
imp 25445 89
all 25446
imp 25447 89
imp 22564 25448
spec 705 1 4576
spec 704 5 25450
spec 25449 17 25451
mp 255 25452 4576
subst 1577 10696 69 25444 25453
intro 25454
mp 2679 25442 25455
intro 25456
intro 25457
gen 25458
gen 25459
gen 25460
mp 2686 25407 25461
intro 25462
= 59 163
imp 25464 89
all 25465
imp 25466 89
imp 273 2646
imp 255 25468
all 25469
imp 25470 89
imp 2642 25471
imp 25472 89
imp 25473 89
imp 97 25474
imp 25475 89
= 55 127
imp 25477 89
all 25478
imp 25479 89
imp 920 2646
imp 273 25481
all 25482
imp 25483 89
imp 25480 25484
imp 25485 89
imp 25486 89
imp 2642 25487
imp 25488 89
= 59 2492
imp 25490 89
all 25491
imp 25492 89
* 142 51
= 59 25494
imp 25495 89
all 25496
imp 25497 89
imp 25493 25498
imp 25363 25499
imp 25489 25500
= 55 142
imp 25502 89
all 25503
imp 25504 89
imp 803 2646
imp 920 25506
all 25507
imp 25508 89
imp 25505 25509
imp 25510 89
imp 25511 89
imp 25480 25512
imp 25513 89
= 59 13510
imp 25515 89
all 25516
imp 25517 89
imp 2619 25518
imp 2624 25519
imp 25514 25520
all 25521
imp 2600 920
imp 803 25523
all 25524
imp 25525 89
imp 2592 25526
imp 25527 89
imp 25528 89
imp 2596 25529
imp 25530 89
imp 2614 2624
imp 2619 25532
imp 25531 25533
all 25534
all 25535
spec 2631 1 4576
spec 2630 5 25537
spec 25536 51 25538
spec 25522 17 25539
spec 25501 1 25540
spec 2657 1 4576
spec 2656 5 25542
mp 2661 25543 4576
mp 25476 25541 25544
= 1916 70
spec 25465 17 4576
subst 22533 70 1916 14733 22530
mp 25546 25547 25548
intro 25549
mp 25467 25545 25550
mp 2665 25551 4576
subst 1577 13510 17 13521 25552
intro 25553
mp 2666 4576 25554
= 70 142
imp 25556 89
all 25557
imp 25558 89
= 70 2429
imp 25560 89
all 25561
imp 25562 89
imp 25559 25563
spec 704 17 25450
spec 25564 5 25565
mp 273 25566 4576
intro 25567
mp 2667 25555 25568
intro 25569
intro 25570
gen 25571
gen 25572
gen 25573
mp 2674 25463 25574
intro 25575
spec 97 5 4576
mp 2642 4576 25577
mp 97 4576 15285
spec 2634 1 4576
spec 2633 51 25580
spec 25355 1 4576
mp 273 25582 4576
mp 255 25583 4576
mp 256 25581 25584
intro 25585
intro 25586
gen 25587
mp 2649 25579 25588
intro 25589
mp 2652 25578 25590
intro 25591
intro 25592
gen 25593
gen 25594
mp 2658 25576 25595
intro 25596
spec 92 5 4576
subst 395 5 1 4576 25598
intro 25599
gen 25600
gen 25601
mp 2635 25597 25602
intro 25603
= 59 19657
imp 25605 89
all 25606
imp 25607 89
= 59 1311
imp 25609 89
all 25610
imp 25611 89
= 59 19660
imp 25613 89
all 25614
imp 25615 89
= 59 3499
imp 25617 89
all 25618
imp 25619 89
imp 25620 255
imp 25616 25621
all 25622
imp 25623 89
imp 25612 25624
imp 25625 89
imp 25626 89
imp 25608 25627
imp 25628 89
imp 25629 89
all 25630
* 350 324
= 59 25632
imp 25633 89
all 25634
imp 25635 89
imp 25636 2349
all 25637
imp 25638 89
imp 255 25639
imp 25640 89
imp 25641 89
imp 25616 25642
imp 25643 89
imp 25644 89
all 25645
imp 25646 89
spec 2583 20845 4576
spec 25647 11421 25648
= 70 11418
imp 25650 89
all 25651
imp 25652 89
= 391 1311
imp 25654 89
all 25655
imp 25656 89
= 391 19657
imp 25658 89
all 25659
imp 25660 89
mp 25626 4576 4576
intro 25662
intro 25663
mp 25628 4576 25664
intro 25665
dne 25666
mp 25623 4576 4576
intro 25668
intro 25669
mp 25625 25667 25670
intro 25671
dne 25672
spec 25622 17 25673
= 2610 2610
spec 25659 350 4576
refl 2610
law 25677
mp 25675 25676 25678
intro 25679
mp 25661 25674 25680
= 2615 2615
spec 25655 142 4576
refl 2615
law 25684
mp 25682 25683 25685
intro 25686
mp 25657 25681 25687
* 142 350
= 391 25689
imp 25690 89
all 25691
imp 25692 89
= 70 25689
imp 25694 89
all 25695
imp 25696 89
imp 395 1395
imp 2455 25698
all 14112
spec 1581 17 4576
spec 25700 5 25701
spec 25699 11418 25702
= 391 3499
imp 25704 89
all 25705
imp 25706 89
= 391 19660
imp 25708 89
all 25709
imp 25710 89
= 59 19918
imp 25712 89
all 25713
imp 25714 89
imp 25715 273
imp 25636 25716
= 70 3499
imp 25718 89
all 25719
imp 25720 89
all 25717
imp 25722 89
imp 25721 25723
= 70 19660
imp 25725 89
all 25726
imp 25727 89
imp 25724 89
imp 25729 89
imp 25728 25730
mp 25729 4576 4576
intro 25732
intro 25733
mp 25731 4576 25734
intro 25735
dne 25736
mp 25722 4576 4576
intro 25738
intro 25739
mp 25724 25737 25740
intro 25741
dne 25742
spec 25717 17 25743
mp 25711 25744 4576
mp 25707 25745 4576
mp 698 25703 25746
= 59 22220
imp 25748 89
all 25749
imp 25750 89
* 13043 1
= 25752 2397
imp 25753 89
all 25754
imp 25755 89
imp 1577 25756
* 12437 1
= 25758 13065
imp 25759 89
all 25760
imp 25761 89
imp 1577 25762
all 25763
spec 2587 127 4576
spec 25764 1 25765
spec 25757 142 25766
imp 2982 2600
imp 2702 25768
= 1834 476
imp 25770 89
all 25771
imp 25772 89
all 25769
imp 25774 89
imp 25773 25775
= 1834 304
imp 25777 89
all 25778
imp 25779 89
imp 25776 89
imp 25781 89
imp 25780 25782
mp 25781 4576 4576
intro 25784
intro 25785
mp 25783 4576 25786
intro 25787
dne 25788
mp 25774 4576 4576
intro 25790
intro 25791
mp 25776 25789 25792
intro 25793
dne 25794
spec 25769 1 25795
= 11427 19660
imp 25797 89
all 25798
imp 25799 89
imp 25756 1577
imp 2019 25801
imp 25762 1577
imp 2711 25803
all 25804
spec 1796 127 4576
spec 25805 1 25806
spec 25802 476 25807
mp 390 25808 4576
= 1 2429
subst 25810 391 5 4576 14978
mp 25728 4576 4576
intro 25812
intro 25813
mp 25731 4576 25814
intro 25815
dne 25816
subst 25636 5 391 25811 25817
mp 25800 25809 25818
mp 2982 25796 25819
= 11427 3499
imp 25821 89
all 25822
imp 25823 89
spec 25802 350 25807
mp 390 25825 4576
mp 25721 4576 4576
intro 25827
intro 25828
mp 25724 25737 25829
intro 25830
dne 25831
subst 25715 5 391 25811 25832
mp 25824 25826 25833
mp 2600 25820 25834
mp 803 25767 25835
subst 25751 391 5 4576 25836
mp 25697 25747 25837
mp 25693 4576 25838
intro 25839
gen 25840
mp 394 25688 25841
intro 25842
dne 25843
mp 25653 4576 25844
intro 25845
gen 25846
mp 25631 25649 25847
intro 25848
dne 25849
mp 2624 4576 25850
intro 25851
= 1 2620
= 1653 0
spec 49 17 4576
subst 25854 0 5 15309 25855
refl 10696
law 25857
subst 25853 10696 0 25856 25858
spec 102 1 4576
subst 1577 0 10696 25859 25860
mp 2624 4576 25861
intro 25862
mp 1501 25852 25863
intro 25864
dne 25865
intro 25866
intro 25867
intro 25868
gen 25869
gen 25870
gen 25871
gen 25872
gen 25873
mp 2632 25604 25874
intro 25875
* 2492 1
= 25877 161
imp 25878 89
all 25879
imp 25880 89
spec 25879 1 4576
* 2492 5
= 25883 1
* 142 163
= 25885 1391
refl 11425
law 25887
subst 25886 70 5 4576 25888
= 1 25885
= 25885 1
subst 25886 70 1916 14733 25888
subst 25891 24984 24965 25019 25892
subst 25890 11425 24965 25893 25888
* 11418 5
= 25895 1
* 17 1653
* 127 20845
= 25898 1
* 1916 127
* 11421 1
* 5 391
= 25901 25902
spec 85 17 20857
spec 25903 127 25904
* 70 127
* 163 142
= 25907 3404
refl 25906
law 25909
subst 25908 70 1916 14733 25910
= 1 25907
spec 11430 1 11431
spec 11397 127 25913
subst 25912 25906 25897 25914 25910
subst 25899 25906 25900 25911 25915
subst 25899 25900 24965 25905 25916
* 127 2429
= 25918 391
refl 11393
law 25920
subst 25919 391 1653 25004 25921
spec 11448 1 11449
subst 25896 11393 25897 25922 25923
subst 25896 25897 24965 25917 25924
= 25883 64
refl 1788
law 25927
subst 25926 784 2620 11454 25928
subst 25884 11392 24965 25925 25929
subst 25884 24965 11425 25894 25930
subst 25884 11425 163 25889 25931
mp 1789 25882 25932
intro 25933
mp 25881 4576 25934
intro 25935
gen 25936
mp 1576 4576 25937
intro 25938
dne 25939
intro 25940
gen 25941
gen 25942
gen 25943
mp 2588 25876 25944
intro 25945
= 25 17
imp 25947 89
all 25948
imp 25949 89
imp 803 2349
all 25951
imp 25952 89
imp 255 25953
imp 25954 89
imp 25955 89
imp 920 25956
imp 25957 89
imp 25958 89
all 25959
imp 25960 89
imp 13185 25961
= 25 142
imp 25963 89
all 25964
imp 25965 89
imp 25966 2578
all 25967
spec 2581 5 4576
spec 25968 5 25969
spec 25962 1 25970
spec 107 5 4576
mp 25950 25971 25972
gen 25973
gen 25974
mp 2584 25946 25975
intro 25976
= 25 348
imp 25978 89
all 25979
imp 25980 89
imp 25981 2578
all 25982
all 25983
imp 2581 25984
all 25985
imp 15031 2578
all 25987
all 25988
ind 2581
imp 273 2339
all 25991
imp 25992 89
imp 92 25993
imp 25994 89
imp 25995 89
imp 255 25996
imp 25997 89
spec 2576 1 4576
= 70 17
imp 26000 89
all 26001
imp 26002 89
imp 273 273
imp 255 26004
all 26005
imp 26006 89
imp 26003 26007
imp 26008 89
imp 26009 89
imp 1577 26010
imp 26011 89
spec 1424 5 4576
mp 15031 26013 4576
subst 274 5 0 26014 10447
spec 2347 1 4576
subst 26012 0 5 26015 26016
mp 25998 25999 26017
intro 26018
intro 26019
gen 26020
gen 26021
mp 25989 25990 26022
imp 1347 258
= 1534 17
imp 26025 89
all 26026
imp 26027 89
imp 26028 89
imp 846 26029
imp 26030 89
imp 916 26031
imp 26032 89
imp 26024 26033
imp 26034 89
imp 26035 89
all 26036
spec 1567 1 4576
spec 1566 5 26038
imp 2569 89
all 26040
imp 26041 89
imp 2481 89
all 26043
= 25 350
imp 26045 89
all 26046
imp 26047 89
imp 26048 2578
imp 4820 2578
all 26050
spec 26051 1 4576
spec 26049 17 26052
= 7 540
imp 26054 89
all 26055
imp 26056 89
spec 708 1 4576
spec 707 127 26058
= 128 540
imp 26060 89
all 26061
imp 26062 89
spec 22421 348 22426
mp 26032 4576 4576
intro 26065
intro 26066
mp 26034 4576 26067
intro 26068
dne 26069
imp 11490 89
= 2 127
imp 26072 89
all 26073
imp 26074 89
spec 11485 17 11486
spec 112 17 4576
mp 26075 26076 26077
subst 206 0 17 4576 11810
mp 1347 4576 26079
intro 26080
mp 26071 26078 26081
mp 916 26070 26082
mp 26030 26083 13585
intro 26084
dne 26085
mp 846 26064 26086
mp 26063 26087 4576
mp 26057 26059 26088
mp 799 26053 26089
imp 2600 2465
all 26091
imp 26092 89
imp 920 26093
imp 26094 89
imp 26095 89
imp 803 26096
imp 26097 89
imp 26098 89
all 26099
imp 26100 89
spec 26099 1 4576
imp 1976 12277
+ 1834 127
= 26104 142
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 2491 26109
imp 26110 89
imp 8299 26111
imp 26112 89
imp 26103 26113
imp 26114 89
imp 2600 255
imp 920 26116
all 26117
imp 26118 89
imp 803 26119
imp 26120 89
imp 26121 89
imp 273 26122
imp 26123 89
imp 26124 26098
imp 26115 26125
= 5 142
imp 2710 26127
+ 2020 17
= 26129 350
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
imp 1097 26134
imp 26135 89
imp 8763 26136
imp 26137 89
imp 26128 26138
imp 26139 89
imp 2982 255
imp 273 26141
all 26142
imp 26143 89
imp 2600 26144
imp 26145 89
imp 26146 89
imp 255 26147
imp 26148 89
imp 2982 26116
all 26150
imp 26151 89
imp 803 26152
imp 26153 89
imp 26154 89
imp 2600 26155
imp 26156 89
imp 26149 26157
imp 26140 26158
all 26159
imp 5934 2544
= 16081 127
imp 26162 89
all 26163
imp 26164 89
imp 26165 89
imp 308 26166
imp 26167 89
imp 12464 26168
imp 26169 89
imp 26161 26170
imp 26171 89
imp 2702 255
imp 273 26173
all 26174
imp 26175 89
imp 2982 26176
imp 26177 89
imp 26178 89
imp 255 26179
imp 26180 89
imp 2702 2358
all 26182
imp 26183 89
imp 273 26184
imp 26185 89
imp 26186 89
imp 2982 26187
imp 26188 89
imp 26181 26189
imp 26172 26190
all 26191
all 26192
spec 2574 127 4576
spec 26193 17 26194
spec 26160 5 26195
spec 26126 1 26196
mp 2561 26197 4576
mp 2481 26198 4576
mp 2569 26102 26199
intro 26200
mp 26101 4576 26201
intro 26202
gen 26203
mp 26044 26090 26204
intro 26205
dne 26206
mp 26042 4576 26207
intro 26208
gen 26209
mp 26037 26039 26210
intro 26211
dne 26212
mp 2578 4576 26213
intro 26214
subst 26012 0 5 15309 26016
mp 25998 25999 26216
intro 26217
mp 2578 4576 26218
intro 26219
mp 1501 26215 26220
intro 26221
dne 26222
intro 26223
gen 26224
gen 26225
intro 26226
gen 26227
mp 25986 26023 26228
mp 2582 25977 26229
intro 26230
imp 803 26116
all 26232
imp 26233 89
imp 803 26234
imp 26235 89
imp 26236 89
imp 920 26237
imp 26238 89
imp 26239 26098
imp 2600 2349
all 26241
imp 26242 89
imp 255 26243
imp 26244 89
imp 26245 89
imp 803 26246
imp 26247 89
imp 273 26116
all 26249
imp 26250 89
imp 803 26251
imp 26252 89
imp 26253 89
imp 255 26254
imp 26255 89
imp 26248 26256
all 26257
spec 2369 17 4576
spec 26258 127 26259
spec 26240 1 26260
+ 142 1834
= 2407 26262
imp 26263 89
all 26264
imp 26265 89
imp 26266 89
all 26267
imp 26268 89
+ 142 13065
+ 350 2020
= 26270 26271
imp 26272 89
all 26273
imp 26274 89
imp 26275 89
all 26276
imp 26277 89
imp 26124 26239
imp 26278 26279
+ 350 12481
+ 127 2757
= 26281 26282
imp 26283 89
all 26284
imp 26285 89
imp 26286 89
all 26287
imp 26288 89
imp 803 26141
all 26290
imp 26291 89
imp 2600 26292
imp 26293 89
imp 26294 89
imp 920 26295
imp 26296 89
imp 26297 26149
imp 26289 26298
all 26299
+ 142 12518
+ 127 5038
= 26301 26302
imp 26303 89
all 26304
imp 26305 89
imp 26306 89
all 26307
imp 26308 89
imp 920 26173
all 26310
imp 26311 89
imp 2982 26312
imp 26313 89
imp 26314 89
imp 273 26315
imp 26316 89
imp 26317 26181
imp 26309 26318
all 26319
all 26320
spec 2486 127 4576
spec 26321 5 26322
spec 26300 17 26323
spec 26280 1 26324
imp 1976 1471
= 13767 142
imp 26327 89
all 26328
imp 26329 89
imp 26330 89
imp 2501 26331
imp 26332 89
imp 8299 26333
imp 26334 89
imp 26326 26335
imp 26336 89
+ 17 13065
= 26338 26271
imp 26339 89
all 26340
imp 26341 89
imp 26342 89
all 26343
imp 26344 89
imp 26337 26345
+ 476 391
= 2385 26347
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
all 26352
imp 26353 89
imp 13722 26354
all 26355
spec 2542 17 4576
spec 26356 127 26357
spec 26346 5 26358
mp 2561 26359 4576
mp 26269 26325 26360
mp 2481 26361 4576
mp 2473 26261 26362
intro 26363
intro 26364
gen 26365
gen 26366
gen 26367
gen 26368
mp 2575 26231 26369
intro 26370
imp 1443 4032
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 916 26376
imp 26377 89
imp 3837 26378
imp 26379 89
imp 26380 89
all 26381
spec 12225 5 12226
+ 350 1391
= 2430 26384
imp 26385 89
all 26386
imp 26387 89
imp 26388 89
all 26389
imp 26390 89
spec 26389 1 4576
+ 5 70
+ 127 16451
= 26393 26394
spec 2534 0 4576
= 2385 1
+ 163 17
= 26398 1
* 127 0
+ 142 26400
= 1 26401
= 26401 1
add0 127
law 26404
= 26401 143
refl 26394
law 26407
subst 26406 16451 0 16453 26408
subst 26403 19314 127 26405 26409
subst 26402 26394 127 26410 26408
= 5 127
imp 1347 26412
+ 391 17
= 26414 142
imp 26415 89
all 26416
imp 26417 89
imp 26418 89
imp 1152 26419
imp 26420 89
imp 916 26421
imp 26422 89
imp 26413 26423
imp 26424 89
= 162 350
imp 26426 89
imp 2501 26427
imp 26428 89
imp 26429 89
all 26430
imp 26431 89
imp 795 26432
imp 26433 89
imp 288 26434
imp 26435 89
imp 13752 4031
imp 26436 26437
spec 13781 1 13810
spec 26438 5 26439
mp 26380 26440 4576
mp 26425 26441 4576
subst 26399 127 26394 26411 26442
+ 1916 5
= 1 26398
= 26398 42
refl 1552
law 26447
subst 26446 70 1916 14733 26448
subst 26445 1552 26444 26449 26448
+ 5 1916
spec 13541 1916 13542
= 2385 25
refl 26393
law 26454
subst 26453 70 1916 14733 26455
subst 26397 26451 26444 26452 26456
subst 26397 26444 1552 26450 26457
subst 26397 1552 26394 26443 26458
mp 26395 26396 26459
intro 26460
mp 2536 26392 26461
intro 26462
mp 26391 4576 26463
intro 26464
gen 26465
mp 26382 26383 26466
intro 26467
dne 26468
intro 26469
gen 26470
gen 26471
gen 26472
mp 2543 26371 26473
intro 26474
imp 13752 1448
imp 13739 26476
imp 795 26477
imp 13778 2506
imp 13765 26479
imp 8299 26480
all 26481
imp 13804 13240
imp 13792 26483
imp 916 26484
all 26485
all 26486
spec 2524 127 4576
spec 26487 17 26488
spec 26482 5 26489
spec 26478 1 26490
mp 916 26491 26082
mp 1455 26492 4576
mp 1545 26493 4576
mp 1429 26494 13577
intro 26495
dne 26496
mp 1427 4576 26497
intro 26498
mp 1533 4576 4576
intro 26500
intro 26501
mp 1544 4576 26502
intro 26503
dne 26504
mp 1347 26505 4576
spec 3 1 4576
= 784 1
spec 49 5 4576
= 784 1916
subst 26510 17 0 4576 22461
subst 26508 15347 0 26509 26511
subst 13414 69 0 26512 13416
subst 13400 2 1 26507 26513
subst 13400 1 127 26506 26514
mp 1427 4576 26515
intro 26516
mp 1390 26499 26517
intro 26518
dne 26519
intro 26520
intro 26521
gen 26522
gen 26523
gen 26524
gen 26525
mp 2531 26475 26526
intro 26527
mp 1452 4576 4576
intro 26529
intro 26530
mp 1454 4576 26531
intro 26532
dne 26533
mp 916 26534 4576
= 868 142
imp 26536 89
imp 2549 26537
imp 26538 89
= 2550 350
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 2549 26544
imp 26545 89
imp 2491 26541
imp 26547 89
= 17973 476
imp 26549 89
imp 12197 26550
imp 26551 89
imp 2544 89
imp 11500 26553
= 22441 350
imp 26555 89
imp 934 26556
imp 26557 89
= 349 476
imp 26559 89
all 26560
imp 26561 89
+ 2813 17
= 26563 476
imp 26564 89
imp 26562 26565
imp 26566 89
= 12198 476
imp 26568 89
imp 12197 26569
imp 26570 89
imp 22682 2508
imp 26572 89
imp 26571 26573
imp 26567 26574
= 541 304
imp 26576 89
all 26577
imp 26578 89
+ 2854 127
= 26580 304
imp 26581 89
imp 26579 26582
imp 26583 89
= 13066 304
imp 26585 89
imp 12436 26586
imp 26587 89
imp 11500 89
imp 12068 26589
imp 26590 89
imp 26588 26591
imp 26584 26592
all 26593
= 19140 324
imp 26595 89
imp 18192 26596
imp 26597 89
= 12482 324
imp 26599 89
imp 12480 26600
imp 26601 89
= 476 5
imp 26603 2508
imp 26604 89
imp 26602 26605
imp 26598 26606
all 26607
all 26608
= 349 503
imp 26610 89
all 26611
imp 26612 89
* 324 127
+ 26614 17
= 26615 503
imp 26616 89
imp 26613 26617
imp 26618 89
= 12519 503
imp 26620 89
imp 12517 26621
imp 26622 89
imp 26623 2510
imp 26619 26624
all 26625
all 26626
all 26627
= 2493 532
imp 26629 89
imp 2491 26630
imp 26631 89
= 2502 532
imp 26633 89
imp 2501 26634
imp 26635 89
imp 26636 2510
imp 26632 26637
all 26638
all 26639
all 26640
all 26641
spec 2517 350 4576
spec 26642 142 26643
spec 26628 127 26644
spec 26609 5 26645
spec 26594 1 26646
spec 26575 17 26647
mp 26558 26648 4576
mp 26548 26649 4576
mp 2544 4576 4576
intro 26651
intro 26652
mp 26554 26650 26653
intro 26654
dne 26655
subst 26552 5 17 26656 4576
intro 26657
mp 2491 4576 4576
mp 26540 26659 4576
intro 26660
mp 26548 26658 26661
mp 2497 4576 26662
intro 26663
gen 26664
mp 26542 4576 26665
intro 26666
dne 26667
intro 26668
mp 26543 4576 4576
intro 26670
intro 26671
mp 26545 4576 26672
intro 26673
dne 26674
mp 26543 26669 26675
intro 26676
mp 2549 4576 4576
intro 26678
intro 26679
mp 26545 4576 26680
intro 26681
dne 26682
mp 2549 26677 26683
intro 26684
imp 287 26127
imp 795 26546
imp 26687 89
imp 26686 26688
mp 26687 4576 4576
intro 26690
intro 26691
mp 26689 4576 26692
intro 26693
dne 26694
mp 795 26695 4576
mp 26546 26685 26696
intro 26697
mp 1445 4576 4576
intro 26699
intro 26700
mp 1447 4576 26701
intro 26702
dne 26703
mp 1445 26698 26704
intro 26705
mp 1443 4576 4576
intro 26707
intro 26708
mp 1447 4576 26709
intro 26710
dne 26711
mp 1443 26706 26712
intro 26713
mp 1448 26714 4576
mp 26539 4576 26715
intro 26716
gen 26717
mp 1450 26535 26718
intro 26719
dne 26720
intro 26721
intro 26722
intro 26723
gen 26724
gen 26725
gen 26726
gen 26727
mp 2525 26528 26728
intro 26729
imp 13024 686
imp 23461 26731
spec 12583 183 12584
spec 26732 142 26733
spec 12591 17 12592
mp 26075 26735 26077
mp 23457 26734 26736
intro 26659
intro 26738
mp 2496 4576 26739
intro 26740
dne 26741
mp 2491 26737 26742
mp 8299 17871 26743
= 142 17
imp 2076 89
imp 26745 26746
imp 26747 89
= 541 6
imp 26749 89
all 26750
imp 26751 89
* 208 142
+ 26753 127
= 26754 476
imp 26755 89
imp 26752 26756
imp 26757 89
* 208 17
+ 26759 5
= 26760 476
imp 26761 89
imp 188 26762
imp 26763 89
= 128 350
imp 26765 89
all 26766
imp 26767 89
= 1895 127
imp 26769 89
all 26770
imp 26771 89
imp 5404 89
all 26773
imp 26774 89
imp 26775 12016
imp 5184 26776
spec 229 142 4576
spec 26777 17 26778
= 349 183
imp 26780 89
all 26781
imp 26782 89
* 6 127
+ 26784 17
= 26785 304
+ 58 142
= 26787 304
imp 26788 799
imp 26786 26789
imp 26783 26790
= 541 348
imp 26792 89
all 26793
imp 26794 89
+ 483 127
= 26796 324
+ 2215 350
= 26798 324
imp 26799 219
imp 26797 26800
imp 26795 26801
all 26802
= 502 540
imp 26804 89
all 26805
imp 26806 89
+ 9780 142
= 26808 503
= 1002 503
imp 26810 219
imp 26809 26811
imp 26807 26812
all 26813
all 26814
= 984 532
= 987 532
imp 26817 219
imp 26816 26818
imp 982 26819
all 26820
all 26821
all 26822
= 984 478
= 987 478
imp 26825 219
imp 26824 26826
imp 982 26827
all 26828
all 26829
all 26830
all 26831
spec 996 476 4576
spec 26832 1 26833
spec 26823 5 26834
spec 26815 127 26835
spec 26803 17 26836
spec 26791 142 26837
mp 188 26838 4576
mp 26761 26839 4576
mp 26755 26840 4576
mp 26772 26779 26841
= 502 183
imp 26843 89
all 26844
imp 26845 89
* 6 350
+ 26847 142
= 26848 304
+ 58 17
= 26850 304
imp 26851 26775
imp 26849 26852
imp 26846 26853
= 4811 348
imp 26855 89
all 26856
imp 26857 89
+ 483 350
= 26859 324
+ 2215 127
= 26861 324
imp 26862 219
imp 26860 26863
imp 26858 26864
all 26865
= 4084 540
imp 26867 89
all 26868
imp 26869 89
+ 9780 476
= 26871 503
imp 26872 26811
imp 26870 26873
all 26874
all 26875
spec 26823 127 26834
spec 26876 5 26877
spec 26866 142 26878
spec 26854 17 26879
mp 26752 26880 4576
mp 26755 26881 4576
mp 26761 26882 4576
mp 26768 26842 26883
mp 26745 4576 26884
+ 26753 5
= 26754 26886
= 12062 42
imp 26888 26745
spec 12070 5 12071
spec 26889 26753 26890
= 26848 1
= 26785 26850
subst 3044 142 17 26884 8342
refl 26760
law 26895
subst 26893 17 142 26894 26896
= 1 26785
subst 26898 26760 476 4576 26896
subst 11913 26760 26886 26897 26899
subst 26892 476 26886 26900 4576
mp 26887 26891 26901
mp 2076 26885 26902
intro 26903
intro 26904
mp 26761 4576 4576
intro 26906
intro 26907
mp 26763 4576 26908
intro 26909
dne 26910
mp 26761 26905 26911
intro 26912
mp 188 4576 4576
intro 26914
intro 26915
mp 26763 4576 26916
intro 26917
dne 26918
mp 188 26913 26919
intro 26920
+ 1653 17
= 26922 304
imp 26923 89
imp 12996 26924
imp 26925 89
subst 26926 350 208 4576 4576
mp 26764 26921 26927
intro 26928
mp 26755 4576 4576
intro 26930
intro 26931
mp 26757 4576 26932
intro 26933
dne 26934
mp 26755 26929 26935
intro 26936
mp 26752 4576 4576
intro 26938
intro 26939
mp 26757 4576 26940
intro 26941
dne 26942
mp 26752 26937 26943
intro 26944
+ 11927 142
= 26946 304
imp 26947 89
imp 4810 26948
imp 26949 89
subst 26950 350 208 4576 4576
mp 26758 26945 26951
mp 26748 4576 26952
intro 26953
gen 26954
mp 17870 26744 26955
intro 26956
dne 26957
intro 26958
intro 26959
gen 26960
gen 26961
gen 26962
gen 26963
gen 26964
gen 26965
mp 2518 26730 26966
intro 26967
+ 127 69
+ 0 70
= 26969 26970
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
all 26975
imp 26976 89
spec 2395 1 4576
spec 2394 5 26978
+ 142 69
= 26980 26970
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
all 26985
imp 26986 89
+ 142 70
= 26969 26988
imp 26989 89
all 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
+ 142 163
+ 350 391
= 26996 26997
imp 26998 89
all 26999
imp 27000 89
imp 27001 89
all 27002
imp 27003 89
+ 350 163
+ 17 391
= 27005 27006
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
= 26996 27006
imp 27014 89
all 27015
imp 27016 89
imp 27017 89
all 27018
imp 27019 89
imp 27013 27020
imp 27004 27021
+ 350 2429
= 27023 2440
imp 27024 89
all 27025
imp 27026 89
imp 27027 89
all 27028
imp 27029 89
= 27023 2431
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
all 27035
imp 27036 89
imp 2438 27037
imp 27030 27038
all 27039
spec 2427 1 4576
spec 2426 5 27041
spec 27040 17 27042
spec 27022 0 27043
+ 127 70
= 26980 27045
imp 27046 89
all 27047
imp 27048 89
imp 27049 89
all 27050
imp 27051 89
= 2385 26997
imp 27053 89
all 27054
imp 27055 89
imp 27056 89
all 27057
imp 27058 89
imp 27013 27059
spec 2450 1 4576
spec 2449 17 27061
spec 27060 5 27062
= 70 350
imp 27064 89
all 27065
imp 27066 89
+ 350 13065
+ 17 2020
= 27068 27069
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
all 27074
imp 27075 89
imp 27076 27013
imp 27067 27077
= 391 476
imp 27079 89
all 27080
imp 27081 89
+ 127 12481
+ 17 2757
= 27083 27084
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
all 27089
imp 27090 89
imp 27091 2438
imp 27082 27092
all 27093
spec 2460 1 4576
spec 2459 127 27095
spec 27094 17 27096
spec 27078 5 27097
mp 2470 4576 4576
intro 27099
intro 27100
mp 2472 4576 27101
intro 27102
dne 27103
mp 920 4576 4576
intro 27105
intro 27106
mp 2469 27104 27107
intro 27108
dne 27109
mp 920 27098 27110
mp 2406 27111 4576
mp 27052 27063 27112
mp 26995 27044 27113
spec 2463 1 4576
spec 2462 17 27115
mp 273 4576 4576
intro 27117
intro 27118
mp 2472 4576 27119
intro 27120
dne 27121
mp 273 27116 27122
mp 26987 27114 27123
mp 26977 26979 27124
mp 255 4576 27125
mp 920 4576 27110
imp 2600 273
imp 803 27128
all 27129
imp 27130 89
imp 27067 27131
imp 27132 89
imp 27133 89
imp 25559 27134
mp 27133 4576 4576
intro 27136
intro 27137
mp 27135 4576 27138
intro 27139
dne 27140
mp 27130 4576 4576
intro 27142
intro 27143
mp 27132 27141 27144
intro 27145
dne 27146
spec 27129 1 27147
+ 350 69
= 27149 26970
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
spec 2394 127 26978
= 27149 26988
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
all 27162
imp 27163 89
+ 476 163
= 27165 26997
imp 27166 89
all 27167
imp 27168 89
imp 27169 89
all 27170
imp 27171 89
= 27165 27006
imp 27173 89
all 27174
imp 27175 89
imp 27176 89
all 27177
imp 27178 89
imp 27013 27179
imp 27172 27180
+ 304 2429
= 27182 2440
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
= 27182 2431
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
all 27194
imp 27195 89
imp 2438 27196
imp 27189 27197
all 27198
spec 2426 127 27041
spec 27199 17 27200
spec 27181 0 27201
+ 350 70
= 26980 27203
imp 27204 89
all 27205
imp 27206 89
imp 27207 89
all 27208
imp 27209 89
spec 27060 127 27062
= 70 476
imp 27212 89
all 27213
imp 27214 89
= 26281 27084
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
all 27220
imp 27221 89
imp 27222 27013
imp 27215 27223
= 391 304
imp 27225 89
all 27226
imp 27227 89
+ 127 12518
+ 17 5038
= 27229 27230
imp 27231 89
all 27232
imp 27233 89
imp 27234 89
all 27235
imp 27236 89
imp 27237 2438
imp 27228 27238
all 27239
spec 2459 142 27095
spec 27240 17 27241
spec 27224 127 27242
mp 803 27243 4576
+ 142 2020
= 27068 27245
imp 27246 89
all 27247
imp 27248 89
imp 27249 89
all 27250
imp 27251 89
+ 476 12481
= 27253 27084
imp 27254 89
all 27255
imp 27256 89
imp 27257 89
all 27258
imp 27259 89
+ 17 12481
+ 476 2757
= 27261 27262
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
all 27267
imp 27268 89
imp 27260 27269
+ 17 12518
= 27271 26302
imp 27272 89
all 27273
imp 27274 89
imp 27275 89
all 27276
imp 27277 89
imp 27237 27278
all 27279
spec 2450 142 4576
spec 27280 127 27281
spec 27270 17 27282
mp 27252 27283 4576
mp 26278 27244 27284
mp 27210 27211 27285
mp 27164 27202 27286
mp 273 27116 4576
mp 26987 27287 27288
mp 27156 27157 27289
mp 920 27148 27290
mp 803 27291 4576
intro 27292
intro 27293
gen 27294
mp 2475 27127 27295
intro 27296
mp 2478 27126 27297
intro 27298
intro 27299
intro 27300
gen 27301
gen 27302
gen 27303
gen 27304
mp 2487 26968 27305
intro 27306
+ 0 1391
= 2430 27308
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
all 27313
imp 27314 89
+ 17 26400
= 27316 2386
imp 27317 89
all 27318
imp 27319 89
spec 27313 0 4576
+ 5 16451
= 27322 26970
spec 27318 1 4576
= 27316 1
+ 0 163
= 1 27326
= 27326 1
+ 0 1916
spec 3 1916 4576
= 27326 2
refl 26970
law 27332
subst 27331 70 1916 14733 27333
subst 27328 27329 1916 27330 27334
subst 27327 26970 1916 27335 27333
subst 22521 1916 26970 27336 14733
subst 2507 70 26970 27337 22534
= 27316 25
refl 27322
law 27340
subst 27339 16451 0 16453 27341
subst 27325 13547 5 13553 27342
subst 27325 5 26970 27338 27343
mp 27323 27324 27344
intro 27345
mp 27320 27321 27346
intro 27347
mp 27315 4576 27348
intro 27349
gen 27350
mp 1576 4576 27351
intro 27352
dne 27353
intro 27354
gen 27355
gen 27356
mp 2464 27307 27357
intro 27358
+ 127 2020
= 26270 27360
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
all 27365
imp 27366 89
+ 142 2757
= 26281 27368
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
all 27373
imp 27374 89
+ 476 12518
+ 350 5038
= 27376 27377
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
all 27382
imp 27383 89
* 304 784
+ 350 27385
= 27386 27368
imp 27387 89
all 27388
imp 27389 89
spec 27382 69 4576
* 476 69
+ 142 27392
* 476 70
+ 127 27394
= 27393 27395
spec 27388 70 4576
= 27386 1
* 12437 5
+ 142 27399
* 6058 17
+ 350 27401
= 27402 1
+ 350 12437
= 27404 1
= 26270 1
+ 127 25758
* 6058 5
+ 142 27408
= 27409 1
* 1 19163
+ 27411 127
* 304 163
+ 142 27413
= 1 27414
= 27414 1
+ 127 27411
spec 14627 27411 14628
= 27414 143
= 27413 1
* 476 1916
* 304 11421
= 27422 1
* 1 12437
* 5 6058
= 27425 59
spec 22280 17 22281
refl 27424
law 27428
subst 27426 12437 19163 27427 27429
* 20178 17
* 1278 1
* 5 2757
= 27432 27433
spec 85 476 20857
spec 27434 17 27435
* 2020 17
* 12481 127
= 27438 1653
spec 22280 1 22281
refl 27437
law 27441
subst 27439 2020 20178 27440 27442
= 1 27438
* 12481 1
* 304 59
= 27445 27446
* 12518 1
* 324 59
= 27448 27449
all 27450
spec 86 476 4576
spec 27451 1 27452
spec 27447 17 27453
subst 27444 27437 27421 27454 27442
subst 27423 27437 27431 27443 27455
subst 27423 27431 27424 27436 27456
subst 27423 27424 27411 27430 27457
= 27413 2757
refl 27394
law 27460
subst 27459 70 1916 14733 27461
subst 27420 27421 27411 27458 27462
refl 27395
law 27464
subst 27419 27394 27411 27463 27465
subst 27416 27417 27412 27418 27466
subst 27415 27395 27412 27467 27465
= 27409 143
= 27408 1
* 19163 1
* 19176 5
= 27472 1
* 17 20178
* 127 1278
= 27475 1
* 1916 476
spec 25903 476 25904
* 70 476
* 163 304
= 27480 19154
refl 27479
law 27482
subst 27481 70 1916 14733 27483
= 1 27480
spec 11397 476 25913
subst 27485 27479 27474 27486 27483
subst 27476 27479 27477 27484 27487
subst 27476 27477 27411 27478 27488
* 17 2020
* 127 12481
= 27491 391
refl 27490
law 27493
subst 27492 2020 20178 27440 27494
* 19176 1
* 127 2757
= 27496 27497
spec 11430 476 11431
spec 27498 1 27499
subst 27473 27490 27474 27495 27500
subst 27473 27474 27411 27489 27501
= 27408 64
refl 25758
law 27504
subst 27503 12437 19163 27427 27505
subst 27470 27471 27411 27502 27506
refl 27407
law 27508
subst 27469 25758 27411 27507 27509
subst 27410 27417 27412 27418 27510
subst 27410 27412 27395 27468 27511
+ 142 64
= 26270 27513
= 1 6058
refl 12437
law 27516
subst 27515 12437 350 4576 27517
refl 2399
law 27519
subst 27514 350 12437 27518 27520
subst 27406 27407 27395 27512 27521
subst 27405 2399 27395 27522 4576
+ 350 1916
= 27402 27524
refl 27400
law 27526
subst 27525 12437 350 4576 27527
subst 27403 2398 27395 27523 27528
* 5 19163
+ 27530 142
= 1 27402
+ 142 27530
spec 14784 27530 14785
= 27402 1895
= 27401 1
* 19163 5
* 19176 17
= 27538 1
* 17 1583
* 17 304
* 127 27541
= 27542 1
* 10696 476
spec 11394 476 11400
* 69 476
* 784 304
= 27547 19154
refl 27546
law 27549
subst 27548 69 10696 11408 27550
= 1 27547
spec 11426 476 11432
subst 27552 27546 27540 27553 27550
subst 27543 27546 27544 27551 27554
subst 27543 27544 27530 27545 27555
* 17 13065
* 304 17
* 127 27558
= 27559 391
spec 22280 5 22281
refl 27557
law 27562
subst 27560 13065 1583 27561 27563
spec 27498 5 27499
subst 27539 27557 27540 27564 27565
subst 27539 27540 27530 27556 27566
= 27401 1916
refl 27399
law 27569
subst 27568 12437 19163 27427 27570
subst 27536 27537 27530 27567 27571
subst 27535 27399 27530 27572 27527
subst 27403 27533 27531 27534 27573
subst 27532 27400 27531 27574 27527
= 27386 1895
= 27385 1
* 476 10696
* 304 2620
= 27579 1
* 5 12437
* 17 6058
= 27582 70
refl 27581
law 27584
subst 27583 12437 19163 27427 27585
* 1583 17
* 27541 1
* 17 2757
= 27588 27589
spec 11398 476 11399
spec 27590 17 27591
* 13065 17
* 27558 127
= 27594 1653
refl 27593
law 27596
subst 27595 13065 1583 27561 27597
= 1 27594
* 27558 1
* 304 70
= 27600 27601
spec 27451 5 27452
spec 27602 17 27603
subst 27599 27593 27578 27604 27597
subst 27580 27593 27587 27598 27605
subst 27580 27587 27581 27592 27606
subst 27580 27581 27530 27586 27607
= 27385 2757
refl 27392
law 27610
subst 27609 69 10696 11408 27611
subst 27577 27578 27530 27608 27612
refl 27393
law 27614
subst 27576 27392 27530 27613 27615
subst 27398 27533 27531 27534 27616
subst 27398 27531 27400 27575 27617
subst 27398 27400 27395 27529 27618
mp 27396 27397 27619
intro 27620
mp 27390 27391 27621
intro 27622
mp 27384 4576 27623
intro 27624
gen 27625
mp 2402 4576 27626
intro 27627
dne 27628
mp 27375 4576 27629
intro 27630
gen 27631
mp 2405 4576 27632
intro 27633
dne 27634
mp 27367 4576 27635
intro 27636
gen 27637
mp 2454 4576 27638
intro 27639
dne 27640
intro 27641
intro 27642
gen 27643
gen 27644
gen 27645
gen 27646
mp 2461 27359 27647
intro 27648
spec 26276 1 4576
= 2431 2430
spec 26264 5 4576
+ 142 13043
= 1 27653
refl 2430
law 27655
subst 27654 2430 2431 4576 27656
mp 27651 27652 27657
intro 27658
mp 26266 27650 27659
intro 27660
mp 26278 4576 27661
intro 27662
gen 27663
mp 2434 4576 27664
intro 27665
dne 27666
mp 26269 4576 27667
intro 27668
gen 27669
mp 2437 4576 27670
intro 27671
dne 27672
intro 27673
gen 27674
gen 27675
gen 27676
mp 2451 27649 27677
intro 27678
= 27068 27360
imp 27680 89
all 27681
imp 27682 89
imp 27683 89
all 27684
imp 27685 89
= 27253 27368
imp 27687 89
all 27688
imp 27689 89
imp 27690 89
all 27691
imp 27692 89
+ 304 12518
= 27694 27377
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
all 27699
imp 27700 89
+ 324 12552
+ 476 5147
= 27702 27703
imp 27704 89
all 27705
imp 27706 89
imp 27707 89
all 27708
imp 27709 89
* 324 148
+ 304 27711
= 27712 27377
imp 27713 89
all 27714
imp 27715 89
spec 27708 150 4576
* 304 150
+ 476 27718
* 304 25
+ 142 27720
= 27719 27721
spec 27714 25 4576
= 27712 1
+ 476 6058
+ 27725 12481
+ 304 8661
+ 27727 12502
= 27728 1
+ 350 27558
+ 27730 12481
+ 476 26614
+ 27732 12502
= 27733 1
+ 26281 27558
+ 476 12502
+ 27736 26614
= 27737 1
+ 27368 27558
+ 350 12518
+ 27740 26614
= 27741 1
+ 27541 142
+ 19154 27743
* 324 150
+ 350 27745
= 1 27746
= 27746 1
+ 19154 27541
+ 142 27749
* 127 324
+ 325 27751
+ 350 27752
= 27753 1
+ 142 27541
+ 19154 27755
+ 350 27751
+ 325 27757
+ 325 1
= 27758 27759
spec 14784 27541 14785
refl 27756
law 27762
subst 27760 27755 27743 27761 27763
+ 350 27759
+ 325 1895
= 27765 27766
spec 18641 19154 18642
spec 27767 27541 27768
subst 27754 27756 27744 27764 27769
= 27746 1895
= 27745 1
* 304 42
* 324 7174
= 27774 1
+ 2757 27558
+ 12518 26614
= 27777 1
+ 19154 27558
+ 325 26614
= 27780 27759
= 5038 20323
spec 66 304 4576
spec 27782 17 27783
refl 27779
law 27785
subst 27781 27558 27541 27784 27786
+ 1 26614
= 27777 27788
spec 27782 1 27783
refl 27776
law 27791
subst 27789 2757 19154 27790 27792
subst 27778 27779 27749 27787 27793
* 324 8
+ 12518 5038
= 27795 27796
* 503 8
+ 12552 5147
= 27798 27799
all 27800
spec 74 304 4576
spec 27801 1 27802
spec 27797 17 27803
subst 27775 27776 27749 27794 27804
= 27745 5038
spec 7212 1 7213
refl 27720
law 27808
subst 27806 25 42 27807 27809
subst 27772 27773 27749 27805 27810
refl 27721
law 27812
subst 27771 27720 27749 27811 27813
subst 27748 27750 27744 27770 27814
subst 27747 27721 27744 27815 27813
+ 19154 142
+ 27817 27541
+ 325 350
+ 27819 27751
= 27820 1
+ 27819 1
= 27822 27766
* 17 503
+ 27824 5
+ 27825 1
+ 27824 8
= 27826 27827
all 27828
spec 23 19154 4576
spec 27829 142 27830
spec 27823 27541 27831
subst 27821 27756 27744 27764 27832
+ 27817 27558
+ 27819 26614
= 27835 27822
refl 27834
law 27837
subst 27836 27558 27541 27784 27838
= 27741 27788
= 27740 1
+ 142 19154
spec 14784 19154 14785
= 27740 1895
refl 27368
law 27845
subst 27844 2757 19154 27790 27846
subst 27841 27842 27817 27843 27847
refl 27739
law 27849
subst 27840 27368 27817 27848 27850
subst 27742 27834 27818 27839 27851
subst 27742 27818 27744 27833 27852
subst 27742 27744 27721 27816 27853
= 27737 27788
refl 27735
law 27856
subst 27855 26281 27368 4576 27857
subst 27738 27739 27721 27854 27858
+ 27541 350
+ 1278 27860
= 1 27737
+ 1278 350
+ 27863 27541
* 17 324
+ 27865 476
+ 27866 27751
= 27867 1
+ 350 27541
+ 1278 27869
+ 476 27751
+ 27865 27871
+ 27865 1
= 27872 27873
spec 11379 27541 11380
refl 27870
law 27876
subst 27874 27869 27860 27875 27877
+ 27866 1
+ 27865 1970
= 27879 27880
* 127 503
+ 27882 5
+ 27883 1
+ 27882 8
= 27884 27885
all 27886
spec 23 1278 4576
spec 27887 350 27888
spec 27881 27541 27889
subst 27868 27870 27861 27878 27890
+ 27863 27558
+ 27866 26614
= 27893 27879
refl 27892
law 27895
subst 27894 27558 27541 27784 27896
= 27736 1
+ 350 1278
spec 11379 1278 11380
= 27736 1970
spec 27782 5 27783
refl 26281
law 27903
subst 27901 12481 1278 27902 27904
subst 27898 27899 27863 27900 27905
subst 27855 26281 27863 27906 27857
subst 27738 27892 27864 27897 27907
subst 27738 27864 27861 27891 27908
subst 27862 27735 27861 27909 27857
+ 27860 1278
+ 27751 476
+ 27912 27865
= 27913 1
+ 27541 27863
+ 27751 27873
+ 27751 1
+ 27865 27917
= 27916 27918
* 142 503
+ 27920 8
+ 27920 1
+ 5 27922
= 27921 27923
all 27924
spec 34 27541 4576
spec 27925 1278 27926
spec 27919 350 27927
+ 27541 27899
+ 476 27865
+ 27751 27930
= 27931 27917
refl 27929
law 27933
subst 27932 27899 27863 27900 27934
+ 27912 1
+ 27751 1970
= 27936 27937
+ 27920 5
+ 27939 1
= 27940 27921
all 27941
spec 23 27541 4576
spec 27942 350 27943
spec 27938 1278 27944
subst 27914 27929 27915 27935 27945
subst 27914 27915 27861 27928 27946
+ 27860 12481
+ 27912 12502
= 27949 27936
refl 27948
law 27951
subst 27950 12481 1278 27902 27952
+ 1 12502
= 27733 27954
= 27732 1
= 27732 1970
refl 27730
law 27958
subst 27957 27558 27541 27784 27959
subst 27956 27869 27860 27875 27960
refl 27731
law 27962
subst 27955 27730 27860 27961 27963
subst 27734 27948 27911 27953 27964
subst 27734 27911 27861 27947 27965
subst 27734 27861 27735 27910 27966
subst 27734 27735 27721 27859 27967
= 27728 27954
refl 27726
law 27970
subst 27969 27725 27730 4576 27971
subst 27729 27731 27721 27968 27972
+ 19176 476
+ 1278 27974
= 1 27728
+ 27974 1278
+ 19352 304
+ 27978 27865
= 27979 1
+ 1278 476
+ 19176 27981
+ 19352 27873
+ 27865 19354
= 27983 27984
* 350 503
+ 27986 8
+ 27986 1
+ 5 27988
= 27987 27989
all 27990
spec 34 19176 4576
spec 27991 1278 27992
spec 27985 476 27993
+ 476 1278
+ 19176 27995
+ 304 27865
+ 19352 27997
= 27998 19354
spec 19191 1278 19192
refl 27996
law 28001
subst 27999 27995 27981 28000 28002
+ 27978 1
+ 19352 2712
= 28004 28005
+ 27986 5
+ 28007 1
= 28008 27987
all 28009
spec 23 19176 4576
spec 28010 476 28011
spec 28006 1278 28012
subst 27980 27996 27982 28003 28013
subst 27980 27982 27975 27994 28014
+ 27974 12481
+ 27978 12502
= 28017 28004
refl 28016
law 28019
subst 28018 12481 1278 27902 28020
= 27727 1
+ 476 19176
spec 19191 19176 19192
= 27727 2712
spec 27782 127 27783
refl 27725
law 28027
subst 28025 6058 19176 28026 28028
subst 28022 28023 27974 28024 28029
subst 27969 27725 27974 28030 27971
subst 27729 28016 27977 28021 28031
subst 27729 27977 27975 28015 28032
subst 27976 27726 27975 28033 27971
+ 1278 19176
+ 476 28035
+ 27865 19352
+ 304 28037
= 28038 1
+ 1278 28023
+ 304 19352
+ 27865 28041
= 28042 27873
refl 28040
law 28044
subst 28043 28023 27974 28024 28045
+ 304 27873
+ 27865 2712
= 28047 28048
spec 19203 1278 19204
spec 28049 19176 28050
subst 28039 28040 27975 28046 28051
= 27712 2712
= 27711 1
* 304 7174
* 324 14608
= 28056 1
+ 12481 6058
+ 12502 8661
= 28059 1
+ 1278 6058
+ 27865 8661
= 28062 27873
refl 28061
law 28064
subst 28063 6058 19176 28026 28065
+ 1 8661
= 28059 28067
refl 28058
law 28069
subst 28068 12481 1278 27902 28070
subst 28060 28061 28035 28066 28071
* 324 25
+ 12502 5038
= 28073 28074
spec 27801 5 27802
spec 28075 127 28076
subst 28057 28058 28035 28072 28077
= 27711 5038
refl 27718
law 28080
subst 28079 150 7174 14659 28081
subst 28054 28055 28035 28078 28082
refl 27719
law 28084
subst 28053 27718 28035 28083 28085
subst 27724 28036 27975 28052 28086
subst 27724 27975 27726 28034 28087
subst 27724 27726 27721 27973 28088
mp 27722 27723 28089
intro 28090
mp 27716 27717 28091
intro 28092
mp 27710 4576 28093
intro 28094
gen 28095
mp 27371 4576 28096
intro 28097
dne 28098
mp 27701 4576 28099
intro 28100
gen 28101
mp 27374 4576 28102
intro 28103
dne 28104
mp 27693 4576 28105
intro 28106
gen 28107
mp 2402 4576 28108
intro 28109
dne 28110
mp 27686 4576 28111
intro 28112
gen 28113
mp 2405 4576 28114
intro 28115
dne 28116
intro 28117
intro 28118
gen 28119
gen 28120
gen 28121
gen 28122
mp 2428 27679 28123
intro 28124
+ 127 161
= 1391 28126
imp 28127 89
all 28128
imp 28129 89
= 1391 161
imp 28131 89
all 28132
imp 28133 89
= 1834 13472
imp 28135 89
all 28136
imp 28137 89
= 1834 142
imp 28139 89
all 28140
imp 28141 89
imp 28138 28142
imp 1838 28143
= 2020 18
imp 28145 89
all 28146
imp 28147 89
imp 28148 14116
imp 2063 28149
all 28150
spec 2383 127 4576
spec 28151 17 28152
spec 28144 163 28153
= 163 163
spec 28132 5 4576
refl 163
law 28157
mp 28155 28156 28158
intro 28159
mp 28134 28154 28160
= 391 2385
spec 28128 1 4576
= 1 28126
refl 2385
law 28165
subst 28164 2385 2386 4576 28166
+ 0 2429
= 1 28168
= 28168 1
+ 0 1653
spec 3 1653 4576
= 28168 2
refl 2386
law 28174
subst 28173 391 1653 25004 28175
subst 28170 28171 1653 28172 28176
subst 28169 2386 1653 28177 28175
subst 14974 1653 2386 28178 25004
subst 14974 2386 2385 28167 28179
mp 28162 28163 28180
intro 28181
mp 28130 28161 28182
mp 2455 4576 28183
intro 28184
gen 28185
mp 2389 4576 28186
intro 28187
dne 28188
mp 698 4576 28189
intro 28190
gen 28191
mp 2392 4576 28192
intro 28193
dne 28194
intro 28195
gen 28196
gen 28197
mp 2396 28125 28198
intro 28199
= 391 7184
imp 28201 89
all 28202
imp 28203 89
= 1391 18
imp 28205 89
all 28206
imp 28207 89
imp 28208 1395
imp 13945 28209
spec 22454 1 22455
spec 28210 5 28211
mp 395 28212 4576
subst 1395 8 13 17318 4576
mp 28204 28213 28214
intro 28215
intro 28216
gen 28217
gen 28218
gen 28219
mp 2384 28200 28220
intro 28221
= 1391 2810
imp 28223 89
all 28224
= 1834 127
imp 28226 89
all 28227
imp 28228 89
+ 18040 1
= 28230 142
imp 28231 89
all 28232
imp 28233 89
spec 102 142 4576
subst 2063 0 17 11497 28235
intro 28236
= 128 0
imp 28238 89
all 28239
imp 28240 89
spec 1424 17 4576
+ 18593 1
+ 0 142
= 28243 28244
imp 28245 89
all 28246
imp 28247 89
= 14793 6080
imp 28249 89
all 28250
imp 28251 89
= 143 0
imp 28253 89
all 28254
imp 28255 89
imp 28252 28256
= 18611 18
imp 28258 89
all 28259
imp 28260 89
imp 28261 22498
all 28262
spec 181 17 4576
spec 28263 0 28264
spec 28257 127 28265
= 28230 28244
imp 28267 89
all 28268
imp 28269 89
= 28243 18040
imp 28271 89
all 28272
imp 28273 89
= 18608 10699
imp 28275 89
all 28276
imp 28277 89
+ 10699 1
= 28279 5
imp 28280 89
all 28281
imp 28282 89
= 18608 5
imp 28284 89
all 28285
imp 28286 89
imp 28283 28287
imp 28278 28288
+ 0 127
+ 10770 1
= 28291 17
imp 28292 89
all 28293
imp 28294 89
= 28291 5
imp 28296 89
all 28297
imp 28298 89
imp 123 28299
imp 28295 28300
all 28301
spec 140 7186 4576
spec 28302 2810 28303
spec 28289 28290 28304
= 7186 2810
= 18593 1
imp 28307 28287
spec 125 7186 4576
spec 28308 2810 28309
spec 14627 17 14628
refl 2810
law 28312
subst 23873 2810 7186 28311 28313
mp 28306 28310 28314
mp 28274 28305 28315
= 143 28244
imp 28317 89
all 28318
imp 28319 89
= 28279 350
imp 28321 89
all 28322
imp 28323 89
imp 13958 28283
imp 28324 28325
+ 4216 1
= 28327 17
imp 28328 89
all 28329
imp 28330 89
= 28327 5
imp 28332 89
all 28333
imp 28334 89
imp 123 28335
imp 28331 28336
all 28337
spec 140 2810 4576
spec 28338 127 28339
spec 28326 28290 28340
mp 28234 28341 4576
= 127 28290
imp 7173 13958
spec 125 127 4576
spec 28344 28290 28345
= 1 28244
refl 28290
law 28348
subst 28347 28290 127 12615 28349
mp 28343 28346 28350
mp 28320 28342 28351
mp 28270 28316 28352
mp 28248 28266 28353
mp 28241 28242 28354
mp 1347 28237 28355
intro 28356
= 28230 2397
imp 28358 89
all 28359
imp 28360 89
= 28279 12437
imp 28362 89
all 28363
imp 28364 89
= 12438 5
imp 28366 89
all 28367
imp 28368 89
imp 28369 28283
imp 28365 28370
spec 28338 1391 28339
spec 28371 127 28372
= 2810 1391
= 18040 1
imp 28375 28283
spec 125 2810 4576
spec 28376 1391 28377
= 1 2397
refl 1391
law 28380
subst 28379 1391 2810 4576 28381
mp 28374 28378 28382
mp 28361 28373 28383
all 13046
imp 28385 89
= 12198 13043
imp 28387 89
all 28388
imp 28389 89
= 12438 24825
imp 28391 89
all 28392
imp 28393 89
+ 24825 1
= 28395 5
imp 28396 89
all 28397
imp 28398 89
imp 28399 28369
imp 28394 28400
+ 6058 1
= 28402 17
imp 28403 89
all 28404
imp 28405 89
= 28402 5
imp 28407 89
all 28408
imp 28409 89
imp 123 28410
imp 28406 28411
all 28412
spec 140 1391 4576
spec 28413 2429 28414
spec 28401 127 28415
= 1970 476
imp 28417 89
all 28418
imp 28419 89
= 12438 13065
imp 28421 89
all 28422
imp 28423 89
imp 123 28424
imp 28420 28425
= 2712 304
imp 28427 89
all 28428
imp 28429 89
+ 27558 1
= 28431 12481
imp 28432 89
all 28433
imp 28434 89
imp 123 28435
imp 28430 28436
all 28437
= 4993 127
imp 28439 89
all 28440
imp 28441 89
= 12503 163
imp 28443 89
all 28444
imp 28445 89
imp 123 28446
imp 28442 28447
all 28448
all 28449
spec 172 142 4576
spec 28450 142 28451
spec 28438 1 28452
spec 28426 5 28453
spec 107 142 4576
mp 13199 28454 28455
imp 724 720
spec 221 5 4576
spec 28457 1 28458
mp 215 28459 4576
mp 219 28456 28460
mp 28390 28416 28461
= 2429 127
= 13043 1
imp 28464 28399
spec 125 2429 4576
spec 28465 127 28466
mp 28463 28467 4576
mp 28386 28462 28468
mp 13057 28384 28469
mp 28234 28357 28470
mp 28229 4576 28471
intro 28472
= 2020 142
imp 28474 89
all 28475
imp 28476 89
spec 28475 1 4576
= 26262 18040
+ 1 13065
= 28480 12062
= 13065 142
imp 28481 28482
+ 1 27558
= 28484 13
= 27558 5
imp 28485 28486
all 28487
spec 46 1834 4576
spec 28488 127 28489
spec 28483 142 28490
= 27068 1
+ 13043 1834
+ 24825 13065
= 28494 1
* 350 25
* 476 150
= 28497 1
= 28497 2020
refl 28496
law 28500
subst 28499 25 5 4576 28501
subst 28498 2397 18040 4576 28502
= 1 28497
* 476 128
+ 24825 2020
= 28505 28506
* 304 8
+ 12481 2757
= 28508 28509
all 28510
spec 74 350 4576
spec 28511 17 28512
spec 28507 1 28513
subst 28504 28496 28493 28514 28501
subst 28495 28496 18040 28503 28515
= 27068 28480
= 1 24825
refl 13043
law 28519
subst 28518 13043 142 4576 28520
refl 26262
law 28522
subst 28517 142 13043 28521 28523
subst 28492 28493 18040 28516 28524
mp 28479 28491 28525
mp 28226 28478 28526
intro 28527
mp 28477 4576 28528
intro 28529
gen 28530
mp 122 4576 28531
intro 28532
dne 28533
mp 28229 4576 28534
intro 28535
mp 215 28473 28536
intro 28537
dne 28538
mp 28229 4576 28539
intro 28540
gen 28541
mp 28225 4576 28542
intro 28543
dne 28544
mp 13945 4576 28545
intro 28546
gen 28547
mp 697 4576 28548
intro 28549
dne 28550
intro 28551
intro 28552
gen 28553
gen 28554
gen 28555
mp 2379 28222 28556
intro 28557
mp 2354 4576 4576
intro 28559
intro 28560
mp 2356 4576 28561
intro 28562
dne 28563
mp 255 4576 4576
intro 28565
intro 28566
mp 2353 28564 28567
intro 28568
dne 28569
mp 255 4576 28570
mp 2356 4576 27119
intro 28572
dne 28573
mp 273 4576 28574
imp 920 273
imp 803 28576
all 28577
imp 28578 89
imp 22564 28579
imp 28580 89
imp 28581 89
imp 25559 28582
mp 28581 4576 4576
intro 28584
intro 28585
mp 28583 4576 28586
intro 28587
dne 28588
mp 28578 4576 4576
intro 28590
intro 28591
mp 28580 28589 28592
intro 28593
dne 28594
spec 28577 1 28595
mp 920 28596 4576
mp 273 28597 4576
intro 28598
intro 28599
gen 28600
mp 2360 28575 28601
intro 28602
mp 2363 28571 28603
intro 28604
intro 28605
gen 28606
gen 28607
gen 28608
mp 2370 28558 28609
intro 28610
mp 102 4576 25860
spec 92 1 4576
mp 92 4576 28613
gen 22792
mp 2341 28614 28615
intro 28616
mp 2344 28612 28617
intro 28618
gen 28619
mp 2348 28611 28620
intro 28621
imp 2788 2751
imp 28623 89
imp 28624 89
all 28625
imp 28626 89
imp 28627 2765
imp 28628 89
imp 28629 89
imp 2913 28630
imp 28631 89
imp 28632 89
imp 2774 28633
imp 28634 89
imp 3672 2915
imp 28636 89
imp 28637 89
all 28638
imp 28639 89
imp 28640 2923
imp 28641 89
imp 28642 89
imp 20880 28643
imp 28644 89
imp 28645 89
imp 3658 28646
imp 28647 89
= 17 142
imp 28648 28649
imp 28635 28650
imp 19757 22682
imp 24034 28652
all 28653
all 28654
imp 7281 287
imp 12724 20285
imp 28657 89
imp 28658 89
all 28659
imp 28660 89
imp 28661 20298
imp 28662 89
imp 28663 89
imp 28656 28664
imp 28665 89
imp 28666 89
imp 12710 28667
imp 28668 89
imp 5348 7688
imp 28670 89
imp 28671 89
all 28672
imp 28673 89
imp 28674 23687
imp 28675 89
imp 28676 89
imp 7672 28677
imp 28678 89
imp 28679 89
imp 5318 28680
imp 28681 89
imp 28682 2076
imp 28669 28683
all 28684
all 28685
all 28686
imp 12774 2009
imp 28688 89
imp 28689 89
all 28690
imp 28691 89
imp 2019 20400
imp 5533 28693
imp 28694 89
imp 28692 28695
imp 28696 89
imp 28697 89
imp 1977 28698
imp 28699 89
imp 28700 89
imp 12760 28701
imp 28702 89
imp 5787 2076
imp 28703 28704
all 28705
all 28706
all 28707
all 28708
spec 2083 350 4576
spec 28709 142 28710
spec 28687 5 28711
spec 28655 1 28712
spec 22712 127 28713
spec 28651 17 28714
mp 2075 28715 4576
mp 2036 28716 4576
mp 26412 4576 28717
intro 28718
gen 28719
mp 2330 4576 28720
intro 28721
dne 28722
intro 28723
gen 28724
intro 28725
gen 28726
gen 28727
gen 28728
gen 28729
mp 2338 28622 28730
intro 28731
imp 3043 3155
imp 28733 89
imp 28734 89
all 28735
imp 4557 7173
imp 22859 28737
imp 12242 380
imp 28739 89
imp 28740 89
all 28741
imp 28742 89
imp 28743 22972
imp 28744 89
imp 28745 89
imp 1901 28746
imp 28747 89
imp 28748 89
imp 12228 28749
imp 28750 89
imp 28751 89
all 28752
imp 28753 89
imp 2709 28754
imp 28755 12264
imp 28756 89
imp 22986 119
imp 28757 28758
all 28759
spec 2175 1 4576
spec 2174 142 28761
spec 28760 127 28762
spec 28738 17 28763
imp 22838 1495
imp 28765 89
imp 28766 89
all 28767
imp 28768 89
imp 28769 3294
imp 28770 89
imp 28771 89
imp 6209 28772
imp 28773 89
imp 28774 89
imp 22823 28775
imp 28776 89
imp 28777 89
all 28778
imp 28779 89
imp 2989 28780
imp 28781 22857
imp 28782 89
imp 10817 2507
imp 531 28784
imp 10949 119
imp 4505 28786
all 28787
spec 2240 350 4576
spec 28788 5 28789
spec 28785 1 28790
mp 569 28791 4576
mp 3043 28792 4576
subst 28783 5 1 28793 4576
mp 3091 28764 28794
mp 3154 28795 4576
intro 28796
mp 3154 4576 4576
intro 28798
intro 28799
mp 28733 4576 28800
intro 28801
dne 28802
mp 3154 28797 28803
intro 28804
mp 28733 4576 23417
intro 28806
dne 28807
mp 3043 28805 28808
intro 28809
mp 28734 28810 4576
mp 21502 4576 28811
intro 28812
gen 28813
mp 28736 4576 28814
intro 28815
dne 28816
intro 28817
mp 2289 4576 4576
intro 28819
intro 28820
mp 2291 4576 28821
intro 28822
dne 28823
mp 2289 28818 28824
intro 28825
mp 2255 4576 4576
intro 28827
intro 28828
mp 2291 4576 28829
intro 28830
dne 28831
mp 2255 28826 28832
intro 28833
mp 2292 28834 4576
mp 37 4576 28835
intro 28836
gen 28837
mp 2294 4576 28838
intro 28839
dne 28840
intro 28841
intro 28842
gen 28843
gen 28844
gen 28845
gen 28846
mp 2328 28732 28847
intro 28848
= 541 15061
imp 28850 89
all 28851
imp 28852 89
+ 15066 142
= 17 28854
imp 28855 89
all 28856
imp 28857 89
imp 28858 89
imp 28853 28859
imp 28860 89
imp 28861 89
imp 15058 28862
imp 28863 89
imp 28864 89
imp 303 28865
imp 28866 89
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
all 28871
imp 28872 89
imp 15086 119
imp 28873 28874
all 28875
all 28876
imp 2240 28877
all 28878
= 541 290
imp 28880 89
all 28881
imp 28882 89
+ 295 142
= 17 28884
imp 28885 89
all 28886
imp 28887 89
imp 28888 89
imp 28883 28889
imp 28890 89
imp 28891 89
imp 660 28892
imp 28893 89
imp 28894 89
imp 303 28895
imp 28896 89
imp 28897 89
all 28898
imp 28899 89
imp 28900 89
all 28901
imp 28902 89
imp 2187 119
imp 28903 28904
all 28905
all 28906
ind 2240
spec 2188 5 4576
mp 28903 28909 4576
subst 2507 51 1 23447 28910
intro 28911
intro 28912
gen 28913
gen 28914
mp 28907 28908 28915
= 17 739
imp 28917 89
imp 604 28918
imp 28919 89
imp 28920 89
all 28921
= 5 986
imp 28923 89
imp 2255 28924
imp 28925 89
imp 28926 89
all 28927
imp 28928 89
imp 16334 28929
spec 2224 17 4576
spec 28930 5 28931
mp 28873 28932 4576
= 17 986
imp 28934 89
imp 2255 28935
imp 28936 89
imp 28937 89
all 28938
= 541 16309
imp 28940 89
all 28941
imp 28942 89
+ 16314 142
= 17 28944
imp 28945 89
all 28946
imp 28947 89
imp 28948 89
imp 28943 28949
imp 28950 89
imp 28951 89
imp 16306 28952
imp 28953 89
imp 28954 89
imp 303 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
imp 28960 89
all 28961
imp 28962 89
= 184 504
imp 28964 89
all 28965
imp 28966 89
imp 28967 498
all 28968
all 28969
s 1847
* 28971 5
s 28972
= 349 28973
imp 28974 89
all 28975
imp 28976 89
* 1 28973
+ 28978 127
= 17 28979
imp 28980 89
all 28981
imp 28982 89
imp 28983 89
imp 28977 28984
imp 28985 89
imp 28986 89
imp 28970 28987
imp 28988 89
imp 28989 89
imp 303 28990
imp 28991 89
imp 28992 89
all 28993
imp 28994 89
imp 28995 89
all 28996
imp 28997 89
* 351 1
= 5 28999
imp 29000 89
imp 3043 29001
imp 29002 89
imp 29003 89
all 29004
imp 29005 89
imp 28998 29006
spec 2224 127 4576
spec 29007 5 29008
mp 28963 29009 4576
= 15163 1
mp 28934 4576 4576
intro 29012
intro 29013
mp 28936 4576 29014
intro 29015
dne 29016
subst 1471 17 986 29017 10219
= 15163 28999
imp 3043 2507
imp 4355 29020
imp 10817 119
imp 4756 29022
all 29023
spec 29024 5 4576
spec 29021 1 29025
= 127 983
imp 29027 89
imp 4379 29028
mp 4379 4576 4576
intro 29030
intro 29031
mp 29029 4576 29032
intro 29033
dne 29034
mp 4379 29026 29035
mp 28936 4576 28829
intro 29037
dne 29038
mp 2255 29036 29039
refl 983
law 29041
subst 29019 5 1 29040 29042
subst 29011 986 17 29018 29043
mp 29027 4576 4576
intro 29045
intro 29046
mp 29029 4576 29047
intro 29048
dne 29049
subst 7173 983 17 29044 29050
mp 21502 4576 29051
intro 29052
gen 29053
mp 28939 29010 29054
intro 29055
dne 29056
mp 37 4576 29057
intro 29058
gen 29059
mp 28922 28933 29060
intro 29061
dne 29062
intro 29063
intro 29064
gen 29065
gen 29066
intro 29067
gen 29068
mp 28879 28916 29069
mp 2241 28849 29070
intro 29071
imp 28922 89
= 127 986
imp 29074 89
imp 2255 29075
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
s 15163
= 7 29081
imp 29082 89
all 29083
imp 29084 89
* 1 29081
+ 29086 5
= 127 29087
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
imp 29085 29092
imp 29093 89
imp 29094 89
all 29095
= 350 316
imp 29097 89
all 29098
imp 29099 89
imp 29100 89
imp 314 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
all 29106
spec 771 5 4576
spec 29107 1 29108
spec 769 127 29109
= 142 28999
imp 29111 89
imp 3043 29112
imp 29113 89
imp 29114 89
all 29115
imp 29116 89
spec 29115 1 4576
= 142 296
imp 29119 89
all 29120
imp 29121 89
imp 29122 89
imp 294 29123
imp 29124 89
= 476 316
imp 29126 89
all 29127
imp 29128 89
imp 29129 89
imp 314 29130
imp 29131 89
= 476 490
imp 29133 89
all 29134
imp 29135 89
imp 29136 89
imp 489 29137
imp 29138 89
imp 29132 29139
imp 573 29140
all 29141
all 29142
= 184 579
imp 29144 89
all 29145
imp 29146 89
+ 584 17
= 142 29148
imp 29149 89
all 29150
imp 29151 89
imp 29152 89
imp 29147 29153
imp 29154 89
imp 29155 89
imp 29143 29156
imp 29157 89
imp 29158 89
imp 29125 29159
imp 29160 89
imp 29161 89
all 29162
imp 29163 89
spec 2253 17 4576
s 22777
= 247 29166
imp 29167 89
all 29168
imp 29169 89
* 1 29166
+ 29171 51
= 127 29172
imp 29173 89
all 29174
imp 29175 89
imp 29176 89
imp 29170 29177
imp 29178 89
* 328 142
s 29180
= 485 29181
imp 29182 89
all 29183
imp 29184 89
* 1 29181
+ 29186 483
= 350 29187
imp 29188 89
all 29189
imp 29190 89
imp 29191 89
imp 29185 29192
imp 29193 89
imp 1159 29194
imp 308 29195
all 29196
all 29197
imp 29198 29095
imp 29199 89
imp 29200 89
imp 29179 29201
imp 29202 89
spec 29162 5 4576
mp 29179 4576 4576
= 349 542
imp 29206 89
all 29207
imp 29208 89
= 7 811
imp 29210 89
all 29211
imp 29212 89
* 1 811
+ 29214 5
= 476 29215
imp 29216 89
all 29217
imp 29218 89
imp 29219 89
imp 29213 29220
imp 29221 89
+ 9781 1
* 14941 350
s 29224
= 29223 29225
imp 29226 89
all 29227
imp 29228 89
* 1 29225
+ 29230 9780
= 476 29231
imp 29232 89
all 29233
imp 29234 89
imp 29235 89
imp 29229 29236
imp 29237 89
imp 29222 29238
imp 29209 29239
* 328 476
s 29241
= 485 29242
imp 29243 89
all 29244
imp 29245 89
* 1 29242
+ 29247 483
= 304 29248
imp 29249 89
all 29250
imp 29251 89
imp 29252 89
imp 29246 29253
imp 29254 89
imp 949 29255
imp 28967 29256
all 29257
spec 29258 5 4576
spec 29240 1 29259
= 2712 1847
imp 29261 89
all 29262
imp 29263 89
imp 5403 12996
imp 18192 29265
= 541 17
imp 29267 89
all 29268
imp 29269 89
imp 123 13024
imp 29270 29271
all 29272
spec 140 6 4576
spec 29273 476 29274
spec 29266 577 29275
mp 308 29276 4576
spec 117 476 4576
mp 29264 29277 29278
mp 15055 29260 29279
mp 1159 29280 4576
intro 29281
intro 29282
gen 29283
gen 29284
mp 29198 4576 29285
mp 29094 29286 4576
intro 29287
mp 29200 29205 29288
intro 29289
mp 29203 29204 29290
intro 29291
mp 29164 29165 29292
intro 29293
mp 2255 4576 29294
+ 353 1
* 15059 17
s 29297
= 29296 29298
imp 29299 89
all 29300
imp 29301 89
* 1 29298
+ 29303 352
= 127 29304
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
imp 29302 29309
imp 29310 89
= 541 29298
imp 29312 89
all 29313
imp 29314 89
+ 29303 142
= 127 29316
imp 29317 89
all 29318
imp 29319 89
imp 29320 89
imp 29315 29321
imp 29322 89
* 16307 127
s 29324
= 502 29325
imp 29326 89
all 29327
imp 29328 89
* 1 29325
+ 29330 350
= 142 29331
imp 29332 89
all 29333
imp 29334 89
imp 29335 89
imp 29329 29336
imp 29337 89
= 7 29325
imp 29339 89
all 29340
imp 29341 89
+ 29330 5
= 142 29343
imp 29344 89
all 29345
imp 29346 89
imp 29347 89
imp 29342 29348
imp 29349 89
imp 29350 7173
imp 29338 29351
* 28971 142
s 29353
= 184 29354
imp 29355 89
all 29356
imp 29357 89
* 1 29354
+ 29359 17
= 350 29360
imp 29361 89
all 29362
imp 29363 89
imp 29364 89
imp 29358 29365
imp 29366 89
= 7 29354
imp 29368 89
all 29369
imp 29370 89
+ 29359 5
= 350 29372
imp 29373 89
all 29374
imp 29375 89
imp 29376 89
imp 29371 29377
imp 29378 89
imp 29379 119
imp 29367 29380
all 29381
= 184 811
imp 29383 89
all 29384
imp 29385 89
+ 29214 17
= 476 29387
imp 29388 89
all 29389
imp 29390 89
imp 29391 89
imp 29386 29392
imp 29393 89
imp 29222 119
imp 29394 29395
all 29396
all 29397
= 304 885
imp 29399 89
all 29400
imp 29401 89
imp 29402 89
imp 883 29403
imp 29404 89
= 304 1032
imp 29406 89
all 29407
imp 29408 89
imp 29409 89
imp 1031 29410
imp 29411 89
imp 29412 119
imp 29405 29413
all 29414
all 29415
all 29416
spec 1045 17 4576
spec 29417 5 29418
spec 29398 540 29419
spec 29382 127 29420
spec 29352 986 29421
mp 29323 29422 4576
* 577 127
s 29424
= 7 29425
imp 29426 89
all 29427
imp 29428 89
* 1 29425
+ 29430 5
= 142 29431
imp 29432 89
all 29433
imp 29434 89
imp 29435 89
imp 29429 29436
imp 29437 89
+ 579 1
= 29439 29325
imp 29440 89
all 29441
imp 29442 89
+ 29330 578
= 142 29444
imp 29445 89
all 29446
imp 29447 89
imp 29448 89
imp 29443 29449
imp 29450 89
imp 29438 29451
imp 21608 29452
imp 15055 29195
all 29454
spec 29455 142 4576
spec 29453 1 29456
mp 21604 29457 21625
mp 29094 29458 4576
mp 29311 29423 29459
mp 29074 29295 29460
intro 29461
mp 29077 29118 29462
intro 29463
mp 29117 4576 29464
intro 29465
gen 29466
mp 29096 29110 29467
intro 29468
dne 29469
intro 29470
mp 1640 4576 4576
intro 29472
intro 29473
mp 2190 4576 29474
intro 29475
dne 29476
mp 1640 29471 29477
intro 29478
mp 1191 4576 4576
intro 29480
intro 29481
mp 2190 4576 29482
intro 29483
dne 29484
mp 1191 29479 29485
intro 29486
mp 2191 4576 4576
intro 29488
intro 29489
mp 2193 4576 29490
intro 29491
dne 29492
mp 2191 29487 29493
intro 29494
mp 303 4576 4576
intro 29496
intro 29497
mp 2193 4576 29498
intro 29499
dne 29500
mp 303 29495 29501
intro 29502
mp 2194 29503 4576
mp 29080 4576 29504
intro 29505
gen 29506
mp 2196 4576 29507
intro 29508
dne 29509
mp 29073 4576 29510
intro 29511
gen 29512
mp 2199 4576 29513
intro 29514
dne 29515
intro 29516
gen 29517
gen 29518
mp 2225 29072 29519
intro 29520
= 5 51
= 17 51
= 541 29166
imp 29524 89
all 29525
imp 29526 89
+ 29171 142
= 127 29528
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
imp 29527 29533
imp 29534 89
= 7 29166
imp 29536 89
all 29537
imp 29538 89
+ 29171 5
= 127 29540
imp 29541 89
all 29542
imp 29543 89
imp 29544 89
imp 29539 29545
imp 29546 89
imp 29547 11500
imp 29535 29548
* 51 127
s 29550
= 184 29551
imp 29552 89
all 29553
imp 29554 89
* 1 29551
+ 29556 17
= 142 29557
imp 29558 89
all 29559
imp 29560 89
imp 29561 89
imp 29555 29562
imp 29563 89
= 7 29551
imp 29565 89
all 29566
imp 29567 89
+ 29556 5
= 142 29569
imp 29570 89
all 29571
imp 29572 89
imp 29573 89
imp 29568 29574
imp 29575 89
imp 29576 119
imp 29564 29577
all 29578
= 476 885
imp 29580 89
all 29581
imp 29582 89
imp 29583 89
imp 883 29584
imp 29585 89
= 476 1032
imp 29587 89
all 29588
imp 29589 89
imp 29590 89
imp 1031 29591
imp 29592 89
imp 29593 119
imp 29586 29594
all 29595
all 29596
all 29597
spec 1045 5 4576
spec 29598 1 29599
spec 1043 0 29600
spec 29579 17 29601
spec 29549 51 29602
mp 1613 29603 4576
mp 303 29604 4576
intro 29605
mp 1613 4576 4576
intro 29607
intro 29608
mp 2177 4576 29609
intro 29610
dne 29611
mp 1613 29606 29612
intro 29613
mp 660 4576 4576
intro 29615
intro 29616
mp 2177 4576 29617
intro 29618
dne 29619
mp 660 29614 29620
intro 29621
mp 2178 4576 4576
intro 29623
intro 29624
mp 2180 4576 29625
intro 29626
dne 29627
mp 2178 29622 29628
intro 29629
mp 2180 4576 29498
intro 29631
dne 29632
mp 303 29630 29633
intro 29634
mp 2181 29635 4576
mp 29523 4576 29636
intro 29637
gen 29638
mp 2183 4576 29639
intro 29640
dne 29641
mp 29522 4576 29642
intro 29643
gen 29644
mp 2186 4576 29645
intro 29646
dne 29647
intro 29648
gen 29649
mp 2189 29521 29650
intro 29651
mp 2167 4576 4576
intro 29653
intro 29654
mp 2169 4576 29655
intro 29656
dne 29657
mp 1517 29658 4576
subst 258 1 0 29659 12611
mp 1518 4576 4576
intro 29661
intro 29662
mp 2148 4576 29663
intro 29664
dne 29665
mp 1517 29666 4576
subst 2507 0 1 29660 29667
mp 119 4576 29668
intro 29669
imp 1874 2915
imp 29671 89
imp 29672 89
all 29673
imp 29674 89
imp 2711 1839
imp 1801 29676
imp 29677 89
imp 29675 29678
imp 29679 89
imp 29680 89
imp 2718 29681
imp 29682 89
imp 29683 89
imp 2263 29684
imp 29685 89
imp 29686 89
all 29687
imp 29688 89
imp 1831 2915
imp 29690 89
imp 29691 89
all 29692
imp 29693 89
imp 29694 29678
imp 29695 89
imp 29696 89
imp 3522 29697
imp 29698 89
imp 29699 89
imp 2104 29700
imp 29701 89
imp 29702 89
all 29703
imp 29704 89
imp 29705 2507
imp 29689 29706
imp 3801 7453
imp 29708 89
imp 29709 89
all 29710
imp 29711 89
imp 7459 2064
imp 2018 29713
imp 29714 89
imp 29712 29715
imp 29716 89
imp 29717 89
imp 20154 29718
imp 29719 89
imp 29720 89
imp 3787 29721
imp 29722 89
imp 29723 89
all 29724
imp 29725 89
imp 2052 7453
imp 29727 89
imp 29728 89
all 29729
imp 29730 89
imp 29731 29715
imp 29732 89
imp 29733 89
imp 7437 29734
imp 29735 89
imp 29736 89
imp 2037 29737
imp 29738 89
imp 29739 89
all 29740
imp 29741 89
imp 29742 119
imp 29726 29743
all 29744
imp 4617 119
imp 4927 29746
all 29747
all 29748
spec 2125 17 4576
spec 29749 127 29750
spec 29745 5 29751
spec 29707 1 29752
mp 2147 4576 4576
intro 29754
intro 29755
mp 2148 4576 29756
intro 29757
dne 29758
mp 1477 29759 4576
mp 2146 29753 29760
mp 2166 4576 4576
intro 29762
intro 29763
mp 2169 4576 29764
intro 29765
dne 29766
mp 1477 29767 4576
mp 2165 29761 29768
mp 119 4576 29769
intro 29770
mp 1517 29670 29771
intro 29772
dne 29773
intro 29774
intro 29775
gen 29776
gen 29777
gen 29778
gen 29779
mp 2176 29652 29780
intro 29781
imp 3801 2054
imp 29783 89
imp 29784 89
all 29785
imp 29786 89
imp 29787 2067
imp 29788 89
imp 29789 89
imp 2127 29790
imp 29791 89
imp 29792 89
imp 3787 29793
imp 29794 89
imp 29795 89
all 29796
= 1916 350
imp 29798 89
imp 2007 29799
imp 29800 89
imp 29801 89
all 29802
imp 29803 89
imp 14116 89
imp 2019 29805
imp 2018 29806
imp 29807 89
imp 29804 29808
imp 29809 89
imp 29810 89
imp 1977 29811
imp 29812 89
imp 29813 89
imp 1975 29814
imp 29815 89
imp 2749 2915
imp 29817 89
imp 29818 89
all 29819
imp 29820 89
imp 29821 2923
imp 29822 89
imp 29823 89
imp 2718 29824
imp 29825 89
imp 29826 89
imp 2717 29827
imp 29828 89
= 142 127
imp 29829 29830
imp 22681 29831
= 3404 304
imp 29833 89
imp 20914 29834
imp 29835 89
imp 29836 89
all 29837
imp 29838 89
= 5038 142
imp 29840 89
all 29841
imp 29842 89
imp 29843 89
imp 7459 29844
imp 5037 29845
imp 29846 89
imp 29839 29847
imp 29848 89
imp 29849 89
imp 20900 29850
imp 29851 89
imp 29852 89
imp 20899 29853
imp 29854 89
imp 19698 12068
imp 29855 29856
all 29857
imp 6061 5934
imp 17432 20206
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
imp 29864 20219
imp 29865 89
imp 29866 89
imp 29859 29867
imp 29868 89
imp 29869 89
imp 17418 29870
imp 29871 89
imp 19757 26603
imp 29872 29873
all 29874
all 29875
spec 28687 127 28711
spec 29876 5 29877
spec 29858 17 29878
spec 29832 1 29879
mp 29816 29880 4576
mp 29795 29881 4576
mp 21502 4576 29882
intro 29883
gen 29884
mp 29797 4576 29885
intro 29886
dne 29887
mp 37 4576 29888
intro 29889
gen 29890
mp 2102 4576 29891
intro 29892
dne 29893
intro 29894
intro 29895
gen 29896
gen 29897
gen 29898
gen 29899
mp 2126 29782 29900
intro 29901
imp 1974 89
imp 4897 89
all 29904
imp 29905 89
imp 29906 7173
imp 13958 29907
spec 229 127 4576
spec 29908 5 29909
imp 2007 2600
all 29911
imp 29912 1880
imp 1880 29912
imp 29914 89
imp 29913 29915
imp 2052 2053
all 29917
imp 2788 2914
all 29919
imp 3672 2982
all 29921
imp 29922 26772
imp 26772 29922
imp 29924 89
imp 29923 29925
imp 29926 89
imp 2798 29927
imp 29920 29928
imp 2711 29929
imp 2698 29930
imp 5028 7452
all 29932
imp 20914 2702
all 29934
imp 29935 4902
imp 4902 29935
imp 29937 89
imp 29936 29938
imp 29939 89
imp 5043 29940
imp 29933 29941
imp 7459 29942
imp 5037 29943
all 29944
imp 5137 1379
all 29946
imp 17432 920
all 29948
imp 29949 5709
imp 5709 29949
imp 29951 89
imp 29950 29952
imp 29953 89
imp 5152 29954
imp 29947 29955
imp 1390 29956
imp 5146 29957
all 29958
all 29959
imp 5348 1379
all 29961
imp 12724 920
all 29963
imp 29964 1880
imp 1880 29964
imp 29966 89
imp 29965 29967
imp 29968 89
imp 5363 29969
imp 29962 29970
imp 1390 29971
imp 5357 29972
all 29973
all 29974
all 29975
spec 1893 350 4576
spec 29976 127 29977
spec 29960 142 29978
spec 29945 5 29979
spec 29931 1 29980
imp 5200 89
imp 29982 12436
spec 427 350 4576
spec 29983 51 29984
mp 29903 29985 4576
mp 2018 29981 29986
mp 2019 29987 4576
imp 2931 29920
imp 19698 29933
all 29990
imp 5163 29947
all 29992
all 29993
spec 1951 350 4576
spec 29994 142 29995
spec 29991 5 29996
spec 29989 1 29997
mp 2075 29998 4576
mp 29918 29988 29999
imp 2931 2922
imp 19698 19689
all 30002
imp 5163 5154
all 30004
all 30005
spec 1956 350 4576
spec 30006 142 30007
spec 30003 5 30008
spec 30001 1 30009
mp 2075 30010 4576
mp 2018 30011 29986
mp 2019 30012 4576
mp 2064 30000 30013
mp 29913 4576 4576
intro 30015
intro 30016
mp 29916 30014 30017
intro 30018
dne 30019
imp 28648 29922
imp 5028 2702
all 30022
imp 19698 30023
all 30024
imp 5137 920
all 30026
imp 5163 30027
all 30028
all 30029
spec 1963 350 4576
spec 30030 142 30031
spec 30025 127 30032
spec 30021 17 30033
mp 2036 30034 4576
mp 29912 30020 30035
mp 1880 29910 30036
imp 2052 2600
all 30038
imp 30039 25966
imp 25966 30039
imp 30041 89
imp 30040 30042
imp 2007 2008
all 30044
imp 3672 2914
all 30046
imp 2788 2982
all 30048
imp 30049 26768
imp 26768 30049
imp 30051 89
imp 30050 30052
imp 30053 89
imp 2798 30054
imp 30047 30055
imp 2711 30056
imp 2698 30057
imp 19917 2702
all 30059
imp 30060 1880
imp 1880 30060
imp 30062 89
imp 30061 30063
imp 30064 89
imp 5043 30065
imp 29933 30066
imp 7459 30067
imp 5037 30068
all 30069
imp 15502 920
all 30071
imp 30072 22498
imp 22498 30072
imp 30074 89
imp 30073 30075
imp 30076 89
imp 5152 30077
imp 29947 30078
imp 1390 30079
imp 5146 30080
all 30081
all 30082
spec 29976 5 29977
spec 30083 142 30084
spec 30070 127 30085
spec 30058 17 30086
mp 2018 30087 29986
mp 2019 30088 4576
imp 28648 30047
spec 29991 127 29996
spec 30090 17 30091
mp 2036 30092 4576
mp 30045 30089 30093
imp 28648 2922
spec 30003 127 30008
spec 30095 17 30096
mp 2036 30097 4576
mp 2018 30098 29986
mp 2019 30099 4576
mp 2025 30094 30100
mp 30040 4576 4576
intro 30102
intro 30103
mp 30043 30101 30104
intro 30105
dne 30106
imp 2931 30049
spec 30025 5 30032
spec 30108 1 30109
mp 2075 30110 4576
mp 30039 30107 30111
mp 25966 30037 30112
mp 2076 4576 30113
intro 30114
imp 429 1347
imp 2788 432
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
imp 30121 4688
imp 30122 89
imp 30123 89
imp 30116 30124
imp 30125 89
imp 30126 89
imp 2774 30127
imp 30128 89
imp 30129 1347
imp 5028 432
imp 30131 89
imp 30132 89
all 30133
imp 30134 89
imp 438 5043
imp 5037 30136
imp 30137 89
imp 30135 30138
imp 30139 89
imp 30140 89
imp 430 30141
imp 30142 89
imp 30143 89
imp 4998 30144
imp 30145 89
imp 30146 285
all 30147
spec 452 350 4576
spec 30148 5 30149
spec 30130 1 30150
imp 206 1347
= 1916 5
imp 30153 89
imp 2788 30154
imp 30155 89
imp 30156 89
all 30157
imp 30158 89
imp 207 2762
imp 2698 30160
imp 30161 89
imp 30159 30162
imp 30163 89
imp 30164 89
imp 30152 30165
imp 30166 89
imp 30167 89
imp 2774 30168
imp 30169 89
subst 30170 142 0 4576 4576
mp 4674 30151 30171
subst 274 5 0 30172 10447
imp 429 287
imp 25854 89
imp 2007 30175
imp 30176 89
imp 30177 89
all 30178
imp 30179 89
imp 438 2025
imp 2018 30181
imp 30182 89
imp 30180 30183
imp 30184 89
imp 30185 89
imp 30174 30186
imp 30187 89
imp 30188 89
imp 1975 30189
imp 30190 89
imp 429 1976
imp 3672 432
imp 30193 89
imp 30194 89
all 30195
imp 30196 89
imp 30197 4688
imp 30198 89
imp 30199 89
imp 30192 30200
imp 30201 89
imp 30202 89
imp 3658 30203
imp 30204 89
imp 30205 1976
spec 30148 127 30149
spec 30206 17 30207
imp 206 1976
= 3404 5
imp 30210 89
imp 3672 30211
imp 30212 89
imp 30213 89
all 30214
imp 30215 89
imp 207 20606
imp 2698 30217
imp 30218 89
imp 30216 30219
imp 30220 89
imp 30221 89
imp 30209 30222
imp 30223 89
imp 30224 89
imp 3658 30225
imp 30226 89
subst 30227 142 0 4576 4576
mp 30191 30208 30228
subst 7173 0 5 30173 30229
mp 2076 4576 30230
intro 30231
mp 2019 30115 30232
intro 30233
dne 30234
mp 2076 4576 30235
intro 30236
imp 2931 2774
imp 19698 4998
all 30239
imp 5163 5107
all 30241
all 30242
spec 1968 350 4576
spec 30243 142 30244
spec 30240 5 30245
spec 30238 1 30246
mp 2075 30247 4576
mp 1974 30248 4576
subst 274 5 0 30249 10447
imp 28648 3658
spec 30240 127 30245
spec 30251 17 30252
mp 2036 30253 4576
mp 1974 30254 4576
subst 7173 0 5 30250 30255
mp 2076 4576 30256
intro 30257
mp 29903 30237 30258
intro 30259
dne 30260
intro 30261
intro 30262
gen 30263
gen 30264
gen 30265
gen 30266
gen 30267
gen 30268
mp 2084 29902 30269
intro 30270
mp 1345 4576 4576
intro 30272
mp 1398 4576 4576
intro 30274
intro 30275
mp 1400 4576 30276
intro 30277
dne 30278
mp 1398 30273 30279
intro 30280
mp 1385 4576 4576
intro 30282
intro 30283
mp 1400 4576 30284
intro 30285
dne 30286
mp 1385 30281 30287
intro 30288
mp 1401 4576 4576
intro 30290
intro 30291
mp 1403 4576 30292
intro 30293
dne 30294
mp 1401 30289 30295
intro 30296
mp 1348 4576 4576
intro 30298
intro 30299
mp 1403 4576 30300
intro 30301
dne 30302
mp 1348 30297 30303
intro 30304
mp 1404 4576 4576
intro 30306
intro 30307
mp 1406 4576 30308
intro 30309
dne 30310
mp 1404 30305 30311
intro 30312
mp 1346 4576 4576
intro 30314
intro 30315
mp 1406 4576 30316
intro 30317
dne 30318
mp 1346 30313 30319
intro 30320
mp 1407 30321 4576
intro 30322
intro 30323
gen 30324
gen 30325
gen 30326
gen 30327
mp 1969 30271 30328
intro 30329
spec 918 5 4576
imp 1915 1917
imp 2036 30332
imp 3672 2751
imp 30334 89
imp 30335 89
all 30336
imp 30337 89
imp 30338 2765
imp 30339 89
imp 30340 89
imp 20880 30341
imp 30342 89
imp 30343 89
imp 3658 30344
imp 30345 89
imp 2007 2053
imp 30346 30347
all 30348
imp 2949 2914
imp 20177 30350
all 30351
all 30352
imp 12306 1918
imp 30354 89
imp 30355 89
all 30356
imp 30357 89
= 5147 17
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 390 30363
imp 5146 30364
imp 30365 89
imp 30358 30366
imp 30367 89
imp 30368 89
imp 1901 30369
imp 30370 89
imp 30371 89
imp 12292 30372
imp 30373 89
imp 5028 1379
imp 30374 30375
all 30376
all 30377
all 30378
spec 1945 142 4576
spec 30379 127 30380
spec 30353 17 30381
spec 30349 5 30382
spec 30333 1 30383
mp 1939 30384 4576
mp 1378 30385 4576
mp 1379 30331 30386
intro 30387
intro 30388
gen 30389
intro 30390
gen 30391
gen 30392
gen 30393
gen 30394
mp 1964 30330 30395
intro 30396
mp 1389 4576 4576
mp 1390 30398 4576
intro 30399
mp 1398 30400 30279
intro 30401
mp 1385 30402 30287
intro 30403
mp 1401 30404 30295
intro 30405
mp 1348 30406 30303
intro 30407
mp 1404 30408 30311
intro 30409
mp 1346 30410 30319
intro 30411
mp 1407 30412 4576
intro 30413
intro 30414
intro 30415
gen 30416
gen 30417
gen 30418
gen 30419
mp 1957 30397 30420
intro 30421
intro 30386
gen 30423
intro 30424
gen 30425
gen 30426
gen 30427
gen 30428
mp 1952 30422 30429
intro 30430
= 10696 142
imp 1904 1768
imp 30433 89
imp 30434 89
imp 303 30435
imp 30436 89
imp 30437 89
all 30438
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
imp 1996 4368
imp 30444 89
imp 30445 89
imp 303 30446
imp 30447 89
imp 30448 89
all 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
imp 2007 119
imp 30454 30455
imp 3661 558
imp 30457 89
imp 30458 89
imp 303 30459
imp 30460 89
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
all 30465
imp 30466 89
imp 3672 119
imp 30467 30468
all 30469
imp 5017 1677
imp 30471 89
imp 30472 89
imp 303 30473
imp 30474 89
imp 30475 89
all 30476
imp 30477 89
imp 30478 89
all 30479
imp 30480 89
imp 5028 119
imp 30481 30482
all 30483
all 30484
spec 1693 350 4576
spec 30485 127 30486
spec 30470 1 30487
spec 30456 5 30488
mp 1915 30489 4576
mp 30443 30490 4576
subst 2008 1 5 30491 4576
intro 30492
mp 1917 4576 4576
intro 30494
intro 30495
mp 1919 4576 30496
intro 30497
dne 30498
mp 1917 30493 30499
intro 30500
mp 1915 4576 4576
intro 30502
intro 30503
mp 1919 4576 30504
intro 30505
dne 30506
mp 1915 30501 30507
intro 30508
mp 1920 30509 4576
mp 30432 4576 30510
intro 30511
gen 30512
mp 1922 4576 30513
intro 30514
dne 30515
intro 30516
mp 1930 4576 4576
intro 30518
intro 30519
mp 1932 4576 30520
intro 30521
dne 30522
mp 1930 30517 30523
intro 30524
mp 1923 4576 4576
intro 30526
intro 30527
mp 1932 4576 30528
intro 30529
dne 30530
mp 1923 30525 30531
intro 30532
mp 1933 4576 4576
intro 30534
intro 30535
mp 1935 4576 30536
intro 30537
dne 30538
mp 1933 30533 30539
intro 30540
mp 1901 4576 4576
intro 30542
intro 30543
mp 1935 4576 30544
intro 30545
dne 30546
mp 1901 30541 30547
intro 30548
mp 1936 4576 4576
intro 30550
intro 30551
mp 1938 4576 30552
intro 30553
dne 30554
mp 1936 30549 30555
intro 30556
mp 1900 4576 4576
intro 30558
intro 30559
mp 1938 4576 30560
intro 30561
dne 30562
mp 1900 30557 30563
intro 30564
mp 1939 30565 4576
intro 30566
intro 30567
gen 30568
gen 30569
gen 30570
gen 30571
gen 30572
mp 1946 30431 30573
intro 30574
imp 1831 89
all 30576
imp 1097 1993
all 30578
all 30579
imp 30580 1173
imp 30581 89
imp 30582 89
imp 303 30583
imp 30584 89
imp 30585 89
all 30586
imp 30587 89
imp 30588 89
all 30589
imp 30590 89
imp 30591 89
all 30592
imp 30593 89
spec 1572 142 4576
spec 30594 5 30595
imp 3066 89
all 30597
imp 1097 2735
all 30599
all 30600
imp 30601 1173
imp 30602 89
imp 30603 89
imp 303 30604
imp 30605 89
imp 30606 89
all 30607
imp 30608 89
imp 30609 89
all 30610
imp 30611 89
imp 30612 89
all 30613
imp 30614 89
spec 1572 350 4576
spec 30615 142 30616
= 27588 350
imp 30618 89
all 30619
imp 30620 89
= 27588 2620
imp 30622 89
all 30623
imp 30624 89
* 27751 1
= 30626 163
imp 30627 89
all 30628
imp 30629 89
imp 30630 5042
imp 1390 30631
* 161 1
= 30633 2429
imp 30634 89
all 30635
imp 30636 89
imp 30637 1577
imp 390 30638
all 30639
spec 1796 5 4576
spec 30640 476 30641
spec 30632 17 30642
subst 25853 10696 142 4576 25858
subst 12016 10696 0 25856 30644
mp 1976 4576 30645
intro 30646
mp 1501 30643 30647
= 30626 5
imp 30649 89
all 30650
imp 30651 89
subst 30652 142 10696 30644 4576
mp 30625 30648 30653
mp 22669 4576 30654
intro 30655
= 27588 5
imp 30657 89
all 30658
imp 30659 89
= 30626 17
imp 30661 89
all 30662
imp 30663 89
imp 1577 30652
imp 30664 30665
* 27920 1
= 30667 17
imp 30668 89
all 30669
imp 30670 89
= 30667 5
imp 30672 89
all 30673
imp 30674 89
imp 1577 30675
imp 30671 30676
all 30677
spec 1581 1583 4576
spec 30678 1 30679
spec 30666 142 30680
imp 16303 1993
all 30682
all 30683
s 27920
+ 30685 1
= 30686 16309
imp 30687 89
all 30688
imp 30689 89
+ 16314 27920
= 17 30691
imp 30692 89
all 30693
imp 30694 89
imp 30695 89
imp 30690 30696
imp 30697 89
imp 30698 89
imp 30684 30699
imp 30700 89
imp 30701 89
imp 303 30702
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 28967 2735
all 30711
all 30712
* 350 532
s 30714
+ 30715 1
= 30716 28973
imp 30717 89
all 30718
imp 30719 89
+ 28978 30714
= 17 30721
imp 30722 89
all 30723
imp 30724 89
imp 30725 89
imp 30720 30726
imp 30727 89
imp 30728 89
imp 30713 30729
imp 30730 89
imp 30731 89
imp 303 30732
imp 30733 89
imp 30734 89
all 30735
imp 30736 89
imp 30737 89
all 30738
imp 30739 89
imp 22838 30652
imp 30740 30741
imp 12291 30742
= 4811 324
imp 30744 89
all 30745
imp 30746 89
imp 3102 5014
all 30748
all 30749
= 541 3108
imp 30751 89
all 30752
imp 30753 89
+ 3113 142
= 17 30755
imp 30756 89
all 30757
imp 30758 89
imp 30759 89
imp 30754 30760
imp 30761 89
imp 30762 89
imp 30750 30763
imp 30764 89
imp 30765 89
imp 303 30766
imp 30767 89
imp 30768 89
all 30769
imp 30770 89
imp 30771 89
all 30772
imp 30773 89
imp 4475 5014
all 30775
all 30776
imp 30777 8498
imp 30778 89
imp 30779 89
imp 303 30780
imp 30781 89
imp 30782 89
all 30783
imp 30784 89
imp 30785 89
all 30786
imp 30787 89
imp 30788 1577
imp 30774 30789
imp 30747 30790
all 30791
imp 16796 5123
all 30793
all 30794
= 541 16802
imp 30796 89
all 30797
imp 30798 89
+ 16807 142
= 17 30800
imp 30801 89
all 30802
imp 30803 89
imp 30804 89
imp 30799 30805
imp 30806 89
imp 30807 89
imp 30795 30808
imp 30809 89
imp 30810 89
imp 303 30811
imp 30812 89
imp 30813 89
all 30814
imp 30815 89
imp 30816 89
all 30817
imp 30818 89
imp 5137 1577
imp 30819 30820
imp 13683 30821
all 30822
all 30823
imp 12342 1768
imp 30825 89
imp 30826 89
imp 303 30827
imp 30828 89
imp 30829 89
all 30830
imp 30831 89
imp 30832 89
all 30833
imp 30834 89
imp 5348 1577
imp 30835 30836
imp 147 30837
all 30838
all 30839
all 30840
spec 1786 476 4576
spec 30841 348 30842
spec 30824 350 30843
spec 30792 1583 30844
spec 30743 1 30845
imp 5188 89
spec 29983 127 29984
mp 30847 30848 4576
mp 12287 30846 30849
imp 3790 1768
imp 30851 89
imp 30852 89
imp 303 30853
imp 30854 89
imp 30855 89
all 30856
imp 30857 89
imp 30858 89
all 30859
imp 30860 89
* 127 532
s 30862
+ 30863 1
= 30864 28973
imp 30865 89
all 30866
imp 30867 89
+ 28978 30862
= 17 30869
imp 30870 89
all 30871
imp 30872 89
imp 30873 89
imp 30868 30874
imp 30875 89
imp 30876 89
imp 30713 30877
imp 30878 89
imp 30879 89
imp 303 30880
imp 30881 89
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
all 30886
imp 30887 89
imp 2749 30888
imp 1188 5014
all 30890
all 30891
* 127 478
s 30893
+ 30894 1
= 30895 1197
imp 30896 89
all 30897
imp 30898 89
+ 1202 30893
= 17 30900
imp 30901 89
all 30902
imp 30903 89
imp 30904 89
imp 30899 30905
imp 30906 89
imp 30907 89
imp 30892 30908
imp 30909 89
imp 30910 89
imp 303 30911
imp 30912 89
imp 30913 89
all 30914
imp 30915 89
imp 30916 89
all 30917
imp 30918 89
imp 20241 30919
all 30920
spec 1340 476 4576
spec 30921 127 30922
spec 30889 5 30923
mp 30861 30924 4576
mp 30710 30850 30925
mp 3066 30926 4576
mp 30660 30681 30927
imp 22838 2600
spec 30929 1 4576
mp 3066 30930 4576
mp 803 30928 30931
mp 30621 30656 30932
intro 30933
imp 2749 2008
spec 30935 5 4576
mp 30861 30936 4576
mp 30432 30934 30937
mp 89 4576 30938
intro 30939
gen 30940
mp 30598 30617 30941
intro 30942
dne 30943
mp 89 4576 30944
intro 30945
gen 30946
mp 30577 30596 30947
intro 30948
dne 30949
intro 30950
dne 30951
intro 30952
mp 1881 4576 30953
imp 3801 89
all 30955
spec 30615 17 30616
imp 1577 1395
imp 13945 30958
all 30959
spec 1581 5 4576
spec 30960 1 30961
spec 1579 142 30962
imp 3055 558
imp 30964 89
imp 30965 89
imp 303 30966
imp 30967 89
imp 30968 89
all 30969
imp 30970 89
imp 30971 89
all 30972
imp 30973 89
imp 22827 520
imp 30975 89
imp 30976 89
imp 303 30977
imp 30978 89
imp 30979 89
all 30980
imp 30981 89
imp 30982 89
all 30983
imp 30984 89
imp 2749 395
imp 30985 30986
imp 5196 30987
= 4993 476
imp 30989 89
all 30990
imp 30991 89
imp 30777 4494
imp 30993 89
imp 30994 89
imp 303 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
imp 31000 89
all 31001
imp 31002 89
imp 12632 1577
imp 31003 31004
imp 30992 31005
all 31006
= 5102 127
imp 31008 89
all 31009
imp 31010 89
imp 4270 5123
all 31012
all 31013
imp 31014 4290
imp 31015 89
imp 31016 89
imp 303 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 31022 89
all 31023
imp 31024 89
imp 31025 30820
imp 31011 31026
all 31027
all 31028
spec 30841 350 30842
spec 31029 127 31030
spec 31007 5 31031
spec 30988 1 31032
mp 5188 31033 4576
mp 30974 31034 4576
mp 3801 31035 4576
mp 1577 30963 31036
spec 801 17 4576
spec 30935 1 4576
mp 3801 31039 4576
mp 1917 31038 31040
intro 31041
mp 803 31037 31042
mp 27067 4576 31043
intro 31044
gen 31045
mp 30956 30957 31046
intro 31047
dne 31048
intro 31049
gen 31050
intro 31051
mp 1882 30954 31052
intro 31053
intro 31054
intro 31055
intro 31056
intro 31057
gen 31058
gen 31059
gen 31060
gen 31061
gen 31062
mp 1894 30575 31063
intro 31064
spec 696 1 4576
= 142 208
imp 31067 89
all 31068
spec 213 127 4576
mp 390 31070 4576
= 163 17
* 163 208
= 31073 235
* 161 208
* 127 208
= 31075 31076
= 161 127
imp 31077 31078
* 1717 208
= 31080 236
= 1717 5
imp 31081 31082
all 31083
spec 244 163 4576
spec 31084 17 31085
spec 31079 1 31086
= 30633 391
* 161 350
= 31089 1
* 2813 17
= 31091 1
spec 14725 17 14726
subst 31092 161 2615 31093 4576
= 1 31091
* 25689 17
= 31096 1
* 142 2610
= 31098 1
* 11421 142
spec 25025 142 25026
= 31089 11927
refl 25907
law 31103
subst 31102 163 11421 11442 31104
= 1 31089
* 142 70
= 30633 31107
spec 25012 5 25013
spec 31108 142 31109
subst 31106 25907 25898 31110 31104
subst 31099 25907 31100 31105 31111
subst 31099 31100 24967 31101 31112
* 142 13043
= 31114 1391
spec 14725 5 14726
refl 25918
law 31117
subst 31115 2429 20845 31116 31118
* 25689 1
* 142 1834
= 31120 31121
spec 25012 142 25013
spec 31122 5 31123
subst 31097 25918 25898 31119 31124
subst 31097 25898 24967 31113 31125
= 31091 1916
spec 14725 127 14726
refl 25883
law 31129
subst 31127 2492 11418 31128 31130
subst 31092 25895 24967 31126 31131
subst 31095 25883 24967 31132 31130
subst 31090 31100 24967 31101 31105
subst 31090 24967 25883 31133 31134
subst 31090 25883 2615 31094 31135
subst 31088 142 208 4576 31136
mp 31074 31087 31137
mp 31072 4576 31138
intro 31139
gen 31140
mp 31069 31071 31141
intro 31142
dne 31143
mp 1574 31066 31144
intro 31145
mp 698 4576 31146
intro 31147
gen 31148
mp 1791 4576 31149
intro 31150
dne 31151
intro 31152
intro 31153
gen 31154
gen 31155
gen 31156
mp 1797 31065 31157
intro 31158
spec 30615 1 30616
imp 1996 9728
imp 31161 89
imp 31162 89
imp 303 31163
imp 31164 89
imp 31165 89
all 31166
imp 31167 89
imp 31168 89
all 31169
imp 31170 89
= 24827 1849
imp 31172 89
all 31173
imp 31174 89
+ 1854 24825
= 17 31176
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
imp 31175 31181
imp 31182 89
imp 31183 89
imp 1996 31184
imp 31185 89
imp 31186 89
imp 303 31187
imp 31188 89
imp 31189 89
all 31190
imp 31191 89
imp 31192 89
all 31193
imp 31194 89
* 304 142
s 31196
+ 31197 1
= 31198 544
imp 31199 89
all 31200
imp 31201 89
+ 549 31196
= 17 31203
imp 31204 89
all 31205
imp 31206 89
imp 31207 89
imp 31202 31208
imp 31209 89
imp 31210 89
imp 3661 31211
imp 31212 89
imp 31213 89
imp 303 31214
imp 31215 89
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
imp 3672 14974
imp 31222 31223
imp 20903 4745
imp 31225 89
imp 31226 89
imp 303 31227
imp 31228 89
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
all 31233
imp 31234 89
imp 20914 119
imp 31235 31236
all 31237
imp 5126 1677
imp 31239 89
imp 31240 89
imp 303 31241
imp 31242 89
imp 31243 89
all 31244
imp 31245 89
imp 31246 89
all 31247
imp 31248 89
imp 5137 119
imp 31249 31250
all 31251
all 31252
spec 1693 476 4576
spec 31253 142 31254
spec 31238 391 31255
spec 31224 17 31256
imp 934 2735
all 31258
all 31259
= 31198 9781
imp 31261 89
all 31262
imp 31263 89
+ 9786 31196
= 17 31265
imp 31266 89
all 31267
imp 31268 89
imp 31269 89
imp 31264 31270
imp 31271 89
imp 31272 89
imp 31260 31273
imp 31274 89
imp 31275 89
imp 303 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
all 31282
imp 31283 89
+ 478 304
= 184 31285
imp 31286 89
all 31287
imp 31288 89
imp 31289 2735
all 31290
all 31291
s 6058
+ 31293 1
s 14160
* 31295 5
s 31296
= 31294 31297
imp 31298 89
all 31299
imp 31300 89
* 1 31297
+ 31302 6058
= 17 31303
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
imp 31301 31308
imp 31309 89
imp 31310 89
imp 31292 31311
imp 31312 89
imp 31313 89
imp 303 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
imp 31319 89
all 31320
imp 31321 89
imp 2949 31322
imp 14277 5014
all 31324
all 31325
s 26614
+ 31327 1
= 31328 14283
imp 31329 89
all 31330
imp 31331 89
+ 14288 26614
= 17 31333
imp 31334 89
all 31335
imp 31336 89
imp 31337 89
imp 31332 31338
imp 31339 89
imp 31340 89
imp 31326 31341
imp 31342 89
imp 31343 89
imp 303 31344
imp 31345 89
imp 31346 89
all 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
imp 20241 31352
all 31353
= 4811 544
imp 31355 89
all 31356
imp 31357 89
+ 549 476
= 17 31359
imp 31360 89
all 31361
imp 31362 89
imp 31363 89
imp 31358 31364
imp 31365 89
imp 31366 89
imp 3055 31367
imp 31368 89
imp 31369 89
imp 303 31370
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
imp 31375 89
all 31376
imp 31377 89
imp 24869 5123
all 31379
all 31380
imp 31381 24890
imp 31382 89
imp 31383 89
imp 303 31384
imp 31385 89
imp 31386 89
all 31387
imp 31388 89
imp 31389 89
all 31390
imp 31391 89
imp 20320 31392
all 31393
all 31394
imp 22838 31395
spec 20833 350 20834
spec 31396 127 31397
mp 31378 31398 4576
spec 31354 5 31399
spec 31323 1 31400
mp 30591 31401 4576
subst 31284 898 142 4576 31402
mp 31195 31257 31403
mp 31171 31404 4576
= 391 391
= 1391 2429
imp 31407 89
spec 31408 1 4576
mp 31406 31409 14978
intro 31410
subst 1838 391 17 31405 31411
mp 2455 4576 31412
intro 31413
gen 31414
mp 30593 31160 31415
intro 31416
dne 31417
mp 698 4576 31418
intro 31419
gen 31420
mp 146 4576 31421
intro 31422
dne 31423
intro 31424
intro 31425
intro 31426
gen 31427
gen 31428
gen 31429
gen 31430
gen 31431
mp 1787 31159 31432
intro 31433
imp 14367 1364
all 31435
all 31436
= 1719 14374
imp 31438 89
all 31439
imp 31440 89
+ 14379 1717
= 17 31442
imp 31443 89
all 31444
imp 31445 89
imp 31446 89
imp 31441 31447
imp 31448 89
imp 31449 89
imp 31437 31450
imp 31451 89
imp 31452 89
imp 303 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
all 31459
imp 31460 89
imp 21101 31461
all 31462
imp 1750 31463
all 31464
imp 22765 1614
imp 31466 89
imp 31467 89
imp 303 31468
imp 31469 89
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
all 31474
imp 31475 89
imp 14408 344
all 31477
all 31478
= 20729 14415
imp 31480 89
all 31481
imp 31482 89
+ 14420 2492
= 17 31484
imp 31485 89
all 31486
imp 31487 89
imp 31488 89
imp 31483 31489
imp 31490 89
imp 31491 89
imp 31479 31492
imp 31493 89
imp 31494 89
imp 303 31495
imp 31496 89
imp 31497 89
all 31498
imp 31499 89
imp 31500 89
all 31501
imp 31502 89
imp 31476 31503
all 31504
ind 1750
+ 324 0
= 184 31507
imp 31508 89
all 31509
imp 31510 89
imp 31511 1364
all 31512
all 31513
* 17300 5
s 31515
= 349 31516
imp 31517 89
all 31518
imp 31519 89
* 1 31516
+ 31521 127
= 17 31522
imp 31523 89
all 31524
imp 31525 89
imp 31526 89
imp 31520 31527
imp 31528 89
imp 31529 89
imp 31514 31530
imp 31531 89
imp 31532 89
imp 303 31533
imp 31534 89
imp 31535 89
all 31536
imp 31537 89
imp 31538 89
all 31539
imp 31540 89
= 1 69
imp 22608 256
spec 1627 127 4576
spec 31543 1 31544
mp 31476 31545 4576
subst 258 1 51 31546 12611
spec 53 5 4576
subst 26000 51 1 31547 31548
refl 59
law 31550
subst 31542 59 5 31549 31551
imp 934 1364
all 31553
all 31554
imp 31555 14330
imp 31556 89
imp 31557 89
imp 303 31558
imp 31559 89
imp 31560 89
all 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
= 1 19314
refl 13549
law 31568
subst 31567 13549 17 14457 31569
subst 31566 17 13549 31570 4576
subst 31541 5 59 31552 31571
intro 31572
gen 31573
mp 31505 31506 31574
imp 15055 1817
all 31576
all 31577
imp 31578 15075
imp 31579 89
imp 31580 89
imp 303 31581
imp 31582 89
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
all 31587
imp 31588 89
= 5 20178
imp 31590 89
imp 3801 31591
imp 31592 89
imp 31593 89
all 31594
imp 31595 89
imp 31589 31596
imp 1188 1993
all 31598
all 31599
imp 31600 1641
imp 31601 89
imp 31602 89
imp 303 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
= 5 19154
imp 31612 89
imp 2949 31613
imp 31614 89
imp 31615 89
all 31616
imp 31617 89
imp 31611 31618
all 31619
spec 1663 142 4576
spec 31620 5 31621
spec 31597 1 31622
mp 21101 31623 4576
+ 503 1847
= 184 31625
imp 31626 89
all 31627
imp 31628 89
imp 31629 1817
all 31630
all 31631
s 12455
+ 31633 1
+ 304 351
s 31635
* 31636 5
s 31637
= 31634 31638
imp 31639 89
all 31640
imp 31641 89
* 1 31638
+ 31643 12455
= 17 31644
imp 31645 89
all 31646
imp 31647 89
imp 31648 89
imp 31642 31649
imp 31650 89
imp 31651 89
imp 31632 31652
imp 31653 89
imp 31654 89
imp 303 31655
imp 31656 89
imp 31657 89
all 31658
imp 31659 89
imp 31660 89
all 31661
imp 31662 89
+ 532 542
= 184 31664
imp 31665 89
all 31666
imp 31667 89
imp 31668 1993
all 31669
all 31670
s 14363
* 31672 5
s 31673
= 349 31674
imp 31675 89
all 31676
imp 31677 89
* 1 31674
+ 31679 127
= 17 31680
imp 31681 89
all 31682
imp 31683 89
imp 31684 89
imp 31678 31685
imp 31686 89
imp 31687 89
imp 31671 31688
imp 31689 89
imp 31690 89
imp 303 31691
imp 31692 89
imp 31693 89
all 31694
imp 31695 89
imp 31696 89
all 31697
imp 31698 89
* 391 350
* 2429 476
= 31701 1
* 127 11927
* 142 1583
= 31704 1391
subst 274 5 11927 4576 10447
refl 31703
law 31707
subst 31705 11927 5 31706 31708
* 1 1311
= 1 31704
= 31704 1
* 1653 350
spec 24998 350 24999
= 31701 20178
refl 31700
law 31716
subst 31715 391 1653 25004 31717
= 1 31701
spec 11429 350 25014
subst 31719 31700 31703 31720 31717
subst 31712 31700 31713 31718 31721
subst 31712 31713 31710 31714 31722
subst 31711 31703 31710 31723 31708
subst 31702 31713 31710 31714 31718
subst 31702 31710 31703 31724 31725
subst 31702 31703 163 31709 31726
imp 934 1993
all 31728
all 31729
* 31196 503
s 31731
+ 31732 1
= 31733 9781
imp 31734 89
all 31735
imp 31736 89
+ 9786 31731
= 17 31738
imp 31739 89
all 31740
imp 31741 89
imp 31742 89
imp 31737 31743
imp 31744 89
imp 31745 89
imp 31730 31746
imp 31747 89
imp 31748 89
imp 303 31749
imp 31750 89
imp 31751 89
all 31752
imp 31753 89
imp 31754 89
all 31755
imp 31756 89
+ 350 348
= 1 31758
= 31758 1
+ 350 14611
= 31761 1
+ 51 475
= 31763 673
refl 14670
law 31765
subst 31764 148 14608 14818 31766
spec 18637 17 18643
subst 31762 14670 14703 31767 31768
= 31758 1895
refl 14603
law 31771
subst 31770 183 13505 19326 31772
subst 31760 14667 14703 31769 31773
subst 31759 14603 14703 31774 31772
subst 14766 14703 14603 31775 14823
imp 3411 1817
all 31777
all 31778
= 24827 3418
imp 31780 89
all 31781
imp 31782 89
+ 3423 24825
= 17 31784
imp 31785 89
all 31786
imp 31787 89
imp 31788 89
imp 31783 31789
imp 31790 89
imp 31791 89
imp 31779 31792
imp 31793 89
imp 31794 89
imp 303 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 14560 1993
all 31804
all 31805
imp 31806 14579
imp 31807 89
imp 31808 89
imp 303 31809
imp 31810 89
imp 31811 89
all 31812
imp 31813 89
imp 31814 89
all 31815
imp 31816 89
s 12076
= 184 31818
imp 31819 89
all 31820
imp 31821 89
imp 31822 1993
all 31823
all 31824
s 27882
+ 31826 1
s 14485
* 31828 5
s 31829
= 31827 31830
imp 31831 89
all 31832
imp 31833 89
* 1 31830
+ 31835 27882
= 17 31836
imp 31837 89
all 31838
imp 31839 89
imp 31840 89
imp 31834 31841
imp 31842 89
imp 31843 89
imp 31825 31844
imp 31845 89
imp 31846 89
imp 303 31847
imp 31848 89
imp 31849 89
all 31850
imp 31851 89
imp 31852 89
all 31853
imp 31854 89
imp 31817 31855
imp 1188 2735
all 31857
all 31858
= 30864 1197
imp 31860 89
all 31861
imp 31862 89
+ 1202 30862
= 17 31864
imp 31865 89
all 31866
imp 31867 89
imp 31868 89
imp 31863 31869
imp 31870 89
imp 31871 89
imp 31859 31872
imp 31873 89
imp 31874 89
imp 303 31875
imp 31876 89
imp 31877 89
all 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 30612 31883
all 31884
spec 1340 350 4576
spec 31885 148 31886
spec 31856 391 31887
= 31294 14565
imp 31889 89
all 31890
imp 31891 89
+ 14570 6058
= 17 31893
imp 31894 89
all 31895
imp 31896 89
imp 31897 89
imp 31892 31898
imp 31899 89
imp 31900 89
imp 31806 31901
imp 31902 89
imp 31903 89
imp 303 31904
imp 31905 89
imp 31906 89
all 31907
imp 31908 89
imp 31909 89
all 31910
imp 31911 89
imp 3801 31912
spec 31913 1 4576
mp 1831 31914 4576
mp 31803 31888 31915
subst 31757 4009 14603 31776 31916
subst 31699 31700 163 31727 31917
intro 31918
mp 21102 4576 4576
intro 31920
intro 31921
mp 21104 4576 31922
intro 31923
dne 31924
mp 21102 31919 31925
intro 31926
mp 1831 4576 4576
intro 31928
intro 31929
mp 21104 4576 31930
intro 31931
dne 31932
mp 1831 31927 31933
intro 31934
mp 21105 31935 4576
mp 31663 4576 31936
intro 31937
gen 31938
mp 21107 31624 31939
intro 31940
dne 31941
intro 31942
gen 31943
intro 31944
gen 31945
mp 31465 31575 31946
intro 31947
gen 31948
gen 31949
gen 31950
mp 1755 31434 31951
intro 31952
imp 21068 28862
imp 31954 89
imp 31955 89
imp 303 31956
imp 31957 89
imp 31958 89
all 31959
imp 31960 89
imp 31961 89
all 31962
imp 31963 89
imp 21079 119
imp 31964 31965
all 31966
all 31967
imp 1692 31968
all 31969
imp 21044 28892
imp 31971 89
imp 31972 89
imp 303 31973
imp 31974 89
imp 31975 89
all 31976
imp 31977 89
imp 31978 89
all 31979
imp 31980 89
imp 21055 119
imp 31981 31982
all 31983
all 31984
ind 1692
imp 31476 256
spec 1627 17 4576
spec 31987 1 31988
mp 21055 31989 4576
subst 258 1 51 31990 12611
spec 31987 5 31988
mp 31981 31992 4576
subst 2507 51 1 31991 31993
intro 31994
intro 31995
gen 31996
gen 31997
mp 31985 31986 31998
= 17 3404
imp 32000 89
imp 1493 32001
imp 32002 89
imp 32003 89
all 32004
imp 16303 1364
all 32006
all 32007
imp 32008 16323
imp 32009 89
imp 32010 89
imp 303 32011
imp 32012 89
imp 32013 89
all 32014
imp 32015 89
imp 32016 89
all 32017
imp 32018 89
imp 1874 21103
imp 32020 89
imp 32021 89
all 32022
imp 32023 89
imp 32019 32024
imp 1188 1817
all 32026
all 32027
imp 32028 1641
imp 32029 89
imp 32030 89
imp 303 32031
imp 32032 89
imp 32033 89
all 32034
imp 32035 89
imp 32036 89
all 32037
imp 32038 89
imp 2052 31591
imp 32040 89
imp 32041 89
all 32042
imp 32043 89
imp 32039 32044
all 32045
spec 1663 127 4576
spec 32046 17 32047
spec 32025 5 32048
mp 31964 32049 4576
= 17 11927
imp 32051 89
imp 1874 32052
imp 32053 89
imp 32054 89
all 32055
imp 32008 28952
imp 32057 89
imp 32058 89
imp 303 32059
imp 32060 89
imp 32061 89
all 32062
imp 32063 89
imp 32064 89
all 32065
imp 32066 89
imp 28967 1817
all 32068
all 32069
imp 32070 28987
imp 32071 89
imp 32072 89
imp 303 32073
imp 32074 89
imp 32075 89
all 32076
imp 32077 89
imp 32078 89
all 32079
imp 32080 89
imp 3066 31591
imp 32082 89
imp 32083 89
all 32084
imp 32085 89
imp 32081 32086
spec 31620 127 31621
spec 32087 5 32088
mp 32067 32089 4576
= 19163 1
mp 32051 4576 4576
intro 32092
intro 32093
mp 32053 4576 32094
intro 32095
dne 32096
subst 1471 17 11927 32097 10219
= 19163 20178
imp 1846 4368
imp 32100 89
imp 32101 89
imp 303 32102
imp 32103 89
imp 32104 89
all 32105
imp 32106 89
imp 32107 89
all 32108
imp 32109 89
imp 3055 4344
imp 32111 89
imp 32112 89
imp 303 32113
imp 32114 89
imp 32115 89
all 32116
imp 32117 89
imp 32118 89
all 32119
imp 32120 89
imp 3066 2507
imp 32121 32122
imp 22827 4745
imp 32124 89
imp 32125 89
imp 303 32126
imp 32127 89
imp 32128 89
all 32129
imp 32130 89
imp 32131 89
all 32132
imp 32133 89
imp 22838 119
imp 32134 32135
all 32136
spec 32137 5 4576
spec 32123 1 32138
= 127 1230
imp 32140 89
imp 32110 32141
mp 32110 4576 4576
intro 32143
intro 32144
mp 32142 4576 32145
intro 32146
dne 32147
mp 32110 32139 32148
mp 1874 4576 4576
intro 32150
intro 32151
mp 32053 4576 32152
intro 32153
dne 32154
mp 1874 32149 32155
subst 32099 5 1 32156 20689
subst 32091 11927 17 32098 32157
mp 32140 4576 4576
intro 32159
intro 32160
mp 32142 4576 32161
intro 32162
dne 32163
subst 7173 1230 17 32158 32164
mp 21502 4576 32165
intro 32166
gen 32167
mp 32056 32090 32168
intro 32169
dne 32170
mp 37 4576 32171
intro 32172
gen 32173
mp 32005 32050 32174
intro 32175
dne 32176
intro 32177
intro 32178
gen 32179
gen 32180
intro 32181
gen 32182
mp 31970 31999 32183
gen 32184
mp 1694 31953 32185
intro 32186
imp 32005 89
= 127 11927
imp 32189 89
imp 1874 32190
imp 32191 89
imp 32192 89
all 32193
imp 32194 89
= 142 20178
imp 32196 89
imp 3066 32197
imp 32198 89
imp 32199 89
all 32200
imp 32201 89
spec 32200 1 4576
= 476 1356
imp 32204 89
all 32205
imp 32206 89
imp 32207 89
imp 1355 32208
imp 32209 89
imp 29132 32210
imp 573 32211
all 32212
all 32213
imp 32214 29156
imp 32215 89
imp 32216 89
imp 29125 32217
imp 32218 89
imp 32219 89
all 32220
imp 32221 89
spec 1872 17 4576
= 327 29181
imp 32224 89
all 32225
imp 32226 89
+ 29186 325
= 350 32228
imp 32229 89
all 32230
imp 32231 89
imp 32232 89
imp 32227 32233
imp 32234 89
imp 1159 32235
imp 308 32236
all 32237
all 32238
imp 32239 29095
imp 32240 89
imp 32241 89
imp 29179 32242
imp 32243 89
spec 32220 5 4576
= 1351 29225
imp 32246 89
all 32247
imp 32248 89
+ 29230 1349
= 476 32250
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
imp 32249 32255
imp 32256 89
imp 29222 32257
imp 29209 32258
= 1804 29242
imp 32260 89
all 32261
imp 32262 89
+ 29247 1802
= 304 32264
imp 32265 89
all 32266
imp 32267 89
imp 32268 89
imp 32263 32269
imp 32270 89
imp 949 32271
imp 28967 32272
all 32273
spec 32274 5 4576
spec 32259 1 32275
mp 15055 32276 29279
mp 1159 32277 4576
intro 32278
intro 32279
gen 32280
gen 32281
mp 32239 4576 32282
mp 29094 32283 4576
intro 32284
mp 32241 29205 32285
intro 32286
mp 32244 32245 32287
intro 32288
mp 32222 32223 32289
intro 32290
mp 1874 4576 32291
= 1585 29298
imp 32293 89
all 32294
imp 32295 89
+ 29303 1583
= 127 32297
imp 32298 89
all 32299
imp 32300 89
imp 32301 89
imp 32296 32302
imp 32303 89
spec 29352 11927 29421
mp 29323 32305 4576
= 1280 29325
imp 32307 89
all 32308
imp 32309 89
+ 29330 1278
= 142 32311
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
imp 32310 32316
imp 32317 89
imp 29438 32318
imp 21608 32319
imp 15055 32236
all 32321
spec 32322 142 4576
spec 32320 1 32323
mp 21604 32324 21625
mp 29094 32325 4576
mp 32304 32306 32326
mp 32189 32292 32327
intro 32328
mp 32192 32203 32329
intro 32330
mp 32202 4576 32331
intro 32332
gen 32333
mp 29096 29110 32334
intro 32335
dne 32336
intro 32337
mp 1642 4576 29474
intro 32339
dne 32340
mp 1640 32338 32341
intro 32342
mp 1310 4576 4576
intro 32344
intro 32345
mp 1642 4576 32346
intro 32347
dne 32348
mp 1310 32343 32349
intro 32350
mp 1643 4576 4576
intro 32352
intro 32353
mp 1645 4576 32354
intro 32355
dne 32356
mp 1643 32351 32357
intro 32358
mp 1645 4576 29498
intro 32360
dne 32361
mp 303 32359 32362
intro 32363
mp 1646 32364 4576
mp 32195 4576 32365
intro 32366
gen 32367
mp 1648 4576 32368
intro 32369
dne 32370
mp 32188 4576 32371
intro 32372
gen 32373
mp 1651 4576 32374
intro 32375
dne 32376
intro 32377
gen 32378
gen 32379
gen 32380
mp 1664 32187 32381
intro 32382
mp 1615 4576 29609
intro 32384
dne 32385
mp 1613 29606 32386
intro 32387
mp 1601 4576 4576
intro 32389
intro 32390
mp 1615 4576 32391
intro 32392
dne 32393
mp 1601 32388 32394
intro 32395
mp 1616 4576 4576
intro 32397
intro 32398
mp 1618 4576 32399
intro 32400
dne 32401
mp 1616 32396 32402
intro 32403
mp 1618 4576 29498
intro 32405
dne 32406
mp 303 32404 32407
intro 32408
mp 1619 32409 4576
mp 29523 4576 32410
intro 32411
gen 32412
mp 1621 4576 32413
intro 32414
dne 32415
mp 29522 4576 32416
intro 32417
gen 32418
mp 1624 4576 32419
intro 32420
dne 32421
intro 32422
gen 32423
gen 32424
mp 1628 32383 32425
intro 32426
= 11428 17
spec 28227 59 4576
* 350 69
= 32430 1
* 13043 5
= 32432 1
= 32432 64
refl 11427
law 32435
subst 32434 2429 127 4576 32436
subst 32433 391 17 4576 32437
= 1 32432
* 350 70
= 25752 32440
* 13065 1
* 476 59
= 32442 32443
all 32444
spec 86 142 4576
spec 32445 5 32446
spec 32441 1 32447
subst 32439 11427 11428 32448 32436
subst 32431 11427 17 32438 32449
mp 32428 32429 32450
intro 32451
mp 28229 4576 32452
intro 32453
gen 32454
mp 697 4576 32455
intro 32456
dne 32457
mp 13945 4576 32458
intro 32459
gen 32460
mp 697 4576 32461
intro 32462
dne 32463
intro 32464
intro 32465
gen 32466
gen 32467
gen 32468
mp 1582 32427 32469
intro 32470
imp 1652 89
all 32472
imp 32473 89
imp 1571 32474
all 32475
imp 1625 89
all 32477
imp 32478 89
ind 1571
spec 32477 51 4576
mp 1259 32481 19893
intro 32482
mp 32479 32480 32483
imp 21079 89
all 32485
imp 32486 89
spec 32485 1916 4576
s 19657
+ 32489 1
= 32490 15061
imp 32491 89
all 32492
imp 32493 89
+ 15066 19657
= 17 32495
imp 32496 89
all 32497
imp 32498 89
imp 32499 89
imp 32494 32500
imp 32501 89
imp 32502 89
imp 21068 32503
imp 32504 89
imp 32505 89
imp 303 32506
imp 32507 89
imp 32508 89
all 32509
imp 32510 89
imp 32511 89
all 32512
imp 32513 89
imp 378 32514
s 19176
+ 32516 1
= 32517 1197
imp 32518 89
all 32519
imp 32520 89
+ 1202 19176
= 17 32522
imp 32523 89
all 32524
imp 32525 89
imp 32526 89
imp 32521 32527
imp 32528 89
imp 32529 89
imp 21090 32530
imp 32531 89
imp 32532 89
imp 303 32533
imp 32534 89
imp 32535 89
all 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
imp 1708 32541
all 32542
spec 1340 17 4576
spec 32543 5 32544
spec 32515 1 32545
mp 1307 32546 4576
mp 1337 32488 32547
intro 32548
mp 32487 4576 32549
intro 32550
gen 32551
mp 1570 4576 32552
intro 32553
dne 32554
intro 32555
gen 32556
mp 32476 32484 32557
gen 32558
mp 1573 32471 32559
intro 32560
= 1426 142
imp 32562 89
imp 846 32563
imp 32564 89
imp 32565 89
all 32566
imp 32567 89
imp 32568 89
all 32569
imp 32570 89
imp 686 32571
spec 1438 5 4576
spec 32572 1 32573
mp 686 32574 22518
imp 13710 89
imp 13752 89
all 32577
imp 32578 89
spec 32577 1 4576
imp 1448 13752
imp 2506 13778
all 32582
imp 13240 13804
all 32584
all 32585
spec 1549 127 4576
spec 32586 17 32587
spec 32583 5 32588
spec 32581 1 32589
mp 1430 32590 4576
mp 1545 32580 32591
intro 32592
mp 32579 4576 32593
intro 32594
gen 32595
mp 1432 4576 32596
intro 32597
dne 32598
mp 32576 4576 32599
intro 32600
gen 32601
mp 1435 32575 32602
intro 32603
dne 32604
mp 1566 4576 32605
intro 32606
= 5 5
imp 206 32608
+ 59 17
= 32610 17
imp 32611 89
all 32612
imp 32613 89
imp 32614 89
imp 201 32615
imp 32616 89
imp 686 32617
imp 32618 89
imp 32609 32619
imp 32620 89
spec 1564 5 4576
intro 10447
mp 32609 4576 32623
dne 22470
intro 32625
mp 32618 32624 32626
intro 32627
mp 32621 32622 32628
intro 32629
mp 1566 4576 32630
intro 32631
mp 207 32607 32632
intro 32633
dne 32634
gen 32635
gen 32636
mp 1568 32561 32637
intro 32638
= 673 183
imp 32640 89
all 32641
imp 32642 89
imp 201 686
imp 32643 32644
spec 12583 208 12584
spec 32645 17 32646
spec 12591 1 12592
mp 112 32648 22513
mp 677 32647 32649
mp 846 32650 13588
mp 916 11491 32651
mp 11490 32652 11497
intro 32653
dne 32654
intro 32655
mp 1533 4576 32656
mp 846 4576 13588
spec 1536 5 4576
mp 1427 32659 13580
intro 32660
mp 1538 32658 32661
intro 32662
intro 32663
mp 1542 32657 32664
intro 32665
intro 32666
gen 32667
gen 32668
gen 32669
gen 32670
mp 1550 32639 32671
intro 32672
imp 2322 89
all 32674
imp 32675 89
imp 1477 1410
imp 32677 2168
imp 32678 89
imp 32679 89
all 32680
spec 1419 1 4576
spec 1418 5 32682
imp 3043 3823
imp 32684 89
imp 32685 89
all 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
spec 32689 1 4576
imp 3937 32680
imp 32693 89
spec 2320 5 4576
mp 3937 4576 4576
mp 32679 32696 4576
intro 32697
mp 32694 32695 32698
intro 32699
mp 2322 32692 32700
intro 32701
mp 32691 4576 32702
intro 32703
gen 32704
mp 32681 32683 32705
intro 32706
dne 32707
mp 32676 4576 32708
intro 32709
gen 32710
mp 14057 14058 32711
intro 32712
dne 32713
gen 32714
gen 32715
mp 1532 32673 32716
intro 32717
imp 26382 89
imp 13233 89
all 32720
imp 32721 89
spec 32720 5 4576
imp 1448 13739
imp 2506 13765
all 32725
imp 13240 13792
all 32727
all 32728
spec 1459 127 4576
spec 32729 17 32730
spec 32726 5 32731
spec 32724 1 32732
mp 1430 32733 4576
mp 1455 32723 32734
intro 32735
mp 32722 4576 32736
intro 32737
gen 32738
mp 1432 4576 32739
intro 32740
dne 32741
mp 32719 4576 32742
intro 32743
gen 32744
mp 1435 32575 32745
intro 32746
dne 32747
mp 1468 4576 32748
intro 32749
imp 206 429
* 5 0
+ 32752 1
= 32753 17
imp 32754 89
imp 425 32755
imp 32756 89
imp 32757 89
all 32758
imp 32759 89
imp 686 32760
imp 32761 89
imp 32751 32762
imp 32763 89
spec 1466 0 4576
mp 32751 4576 22760
mp 32761 32766 32626
intro 32767
mp 32764 32765 32768
intro 32769
mp 1468 4576 32770
intro 32771
mp 207 32750 32772
intro 32773
dne 32774
gen 32775
gen 32776
mp 1470 32718 32777
intro 32778
mp 1348 4576 32656
spec 1449 1 4576
mp 1430 32781 4576
intro 32782
intro 32783
mp 1452 32780 32784
intro 32785
intro 32786
gen 32787
gen 32788
gen 32789
gen 32790
mp 1460 32779 32791
intro 32792
spec 773 1 4576
mp 686 32794 4576
imp 26376 89
all 32796
imp 32797 89
imp 12218 89
all 32799
imp 32800 89
subst 274 5 208 4576 10447
= 7 183
imp 32803 89
all 32804
imp 32805 89
+ 2215 5
= 32807 142
imp 32808 89
all 32809
imp 32810 89
imp 32811 89
imp 32806 32812
imp 32813 89
imp 32814 89
all 32815
spec 751 1 4576
spec 750 17 32817
+ 9780 1
= 32819 350
imp 32820 89
imp 26057 32821
imp 32822 89
imp 32823 89
all 32824
imp 32825 89
imp 32826 89
all 32827
imp 32828 89
= 7 351
imp 32830 89
all 32831
imp 32832 89
+ 983 1
= 32834 476
imp 32835 89
imp 32833 32836
imp 32837 89
imp 32838 89
all 32839
imp 32840 89
imp 32841 89
all 32842
imp 32843 89
spec 32842 1 4576
imp 1001 32809
imp 32846 89
spec 32824 5 4576
mp 1001 4576 4576
mp 32808 32849 4576
intro 32850
mp 32847 32848 32851
intro 32852
mp 32826 32845 32853
intro 32854
mp 32844 4576 32855
intro 32856
gen 32857
mp 32810 4576 32858
intro 32859
dne 32860
intro 32861
mp 32811 4576 4576
intro 32863
intro 32864
mp 32813 4576 32865
intro 32866
dne 32867
mp 32811 32862 32868
intro 32869
mp 32806 4576 4576
intro 32871
intro 32872
mp 32813 4576 32873
intro 32874
dne 32875
mp 32806 32870 32876
intro 32877
mp 32814 32878 4576
mp 32829 4576 32879
intro 32880
gen 32881
mp 32816 32818 32882
intro 32883
dne 32884
subst 32801 208 5 32802 32885
mp 32798 4576 32886
intro 32887
gen 32888
mp 211 32795 32889
intro 32890
dne 32891
intro 32892
gen 32893
gen 32894
mp 1439 32793 32895
intro 32896
spec 228 0 12991
mp 1423 32898 4576
mp 112 32899 22513
intro 32900
gen 32901
mp 1425 32897 32902
intro 32903
= 25 51
imp 32905 89
all 32906
imp 32907 89
imp 32908 429
imp 21055 1380
imp 32910 89
imp 32911 89
all 32912
imp 32913 89
imp 1390 3199
imp 269 32915
imp 32916 89
imp 32914 32917
imp 32918 89
imp 32919 89
imp 22594 32920
imp 32921 89
imp 32922 89
imp 32909 32923
imp 32924 89
imp 32925 89
all 32926
imp 32927 89
imp 264 32928
imp 265 429
imp 32930 89
imp 32929 32931
imp 32932 89
spec 1416 0 4576
mp 264 4576 4576
intro 32935
dne 32936
intro 32937
mp 32929 4576 32938
mp 32930 32939 22760
intro 32940
mp 32933 32934 32941
intro 32942
mp 1418 4576 32943
intro 32944
imp 410 89
all 32946
spec 1414 1 4576
spec 1413 5 32948
imp 2170 89
all 32950
imp 32951 89
spec 32950 1 4576
mp 411 4576 22791
mp 280 4576 4576
intro 32955
dne 32956
intro 32957
mp 413 32954 32958
intro 32959
mp 416 32953 32960
intro 32961
mp 32952 4576 32962
intro 32963
gen 32964
mp 32947 32949 32965
intro 32966
dne 32967
mp 1418 4576 32968
intro 32969
mp 265 32945 32970
intro 32971
dne 32972
gen 32973
gen 32974
mp 1420 32904 32975
intro 32976
imp 3978 89
all 32978
imp 32979 89
spec 1414 5 4576
spec 32980 1 32981
imp 2120 89
all 32983
imp 32984 89
imp 2331 89
all 32986
imp 32987 89
spec 32986 5 4576
spec 2101 1 4576
mp 1407 32990 4576
intro 32991
mp 2103 32989 32992
intro 32993
mp 32988 4576 32994
intro 32995
gen 32996
mp 1409 4576 32997
intro 32998
dne 32999
mp 32985 4576 33000
intro 33001
gen 33002
mp 1412 32982 33003
intro 33004
dne 33005
gen 33006
gen 33007
mp 1415 32977 33008
intro 33009
imp 425 32980
all 33011
all 33012
= 7 6
imp 33014 89
all 33015
imp 33016 89
imp 32806 32980
imp 4595 89
all 33019
imp 33020 89
imp 425 33021
all 33022
spec 33023 208 4576
spec 33018 1 33024
spec 107 208 4576
mp 33017 33025 33026
gen 33027
intro 33028
all 33018
imp 33012 33030
all 33031
= 7 0
imp 33033 89
all 33034
imp 33035 89
imp 33036 1413
all 33037
ind 33012
imp 112 201
imp 657 33040
spec 22424 0 22425
spec 33041 1 33042
mp 33036 33043 4576
mp 112 33044 22513
mp 195 22419 33045
intro 33046
dne 33047
intro 33048
gen 33049
mp 33038 33039 33050
imp 284 89
imp 285 429
imp 22608 1495
imp 33054 89
imp 33055 89
all 33056
imp 33057 89
imp 33058 1504
imp 33059 89
imp 33060 89
imp 33053 33061
imp 33062 89
imp 33063 89
imp 22593 33064
imp 33065 89
imp 33066 89
all 33067
imp 33068 89
spec 32978 0 4576
imp 284 429
= 64 5
imp 33072 89
imp 31476 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
imp 207 396
imp 389 33079
imp 33080 89
imp 33078 33081
imp 33082 89
imp 33083 89
imp 32751 33084
imp 33085 89
imp 33086 89
imp 33071 33087
imp 33088 89
spec 33067 1 4576
mp 33071 4576 22760
imp 21044 661
imp 33092 89
imp 33093 89
imp 303 33094
imp 33095 89
imp 33096 89
all 33097
imp 33098 89
imp 33099 89
all 33100
imp 33101 89
imp 56 89
imp 33102 33103
imp 33104 89
spec 33076 51 4576
spec 1259 17 4576
mp 33102 4576 33107
mp 56 33108 14754
intro 33109
mp 33105 33106 33110
intro 33111
mp 33078 4576 33112
mp 33080 33113 22792
intro 33114
mp 33083 32766 33115
intro 33116
mp 33086 33091 33117
intro 33118
mp 33089 33090 33119
intro 33120
mp 33069 33070 33121
intro 33122
mp 32980 4576 33123
intro 33124
imp 13937 89
all 33126
imp 33127 89
imp 4554 89
all 33129
imp 33130 89
imp 846 33131
spec 33132 1 4576
+ 290 1
= 33134 17
imp 33135 89
all 33136
imp 33137 89
= 7 290
imp 33139 89
all 33140
imp 33141 89
= 184 29166
imp 33143 89
all 33144
imp 33145 89
+ 29166 1
= 33147 5
imp 33148 89
all 33149
imp 33150 89
imp 33151 201
imp 33146 33152
s 55
spec 22424 33154 22425
spec 33153 5 33155
= 208 33154
= 6 1
imp 33158 201
spec 125 208 4576
spec 33159 33154 33160
= 1 290
= 290 1
spec 15 1 4576
spec 14 51 33164
= 1 13540
= 13540 1
s 16395
= 13548 208
refl 33168
law 33170
subst 33169 16395 1 16404 33171
addS 1 0
law 33173
subst 33167 33168 208 33172 33174
refl 3611
law 33176
subst 33166 3611 208 33175 33177
= 290 208
refl 33154
law 33180
subst 33179 55 1 14754 33181
subst 33163 208 3611 33178 33182
subst 33163 3611 673 33165 33183
subst 33162 33154 673 33184 33181
subst 33158 3611 673 33165 33178
subst 33158 673 33154 33185 33186
mp 33157 33161 33187
mp 33142 33156 33188
= 2502 17
imp 33190 89
all 33191
imp 33192 89
= 33134 2429
imp 33194 89
all 33195
imp 33196 89
= 33147 13043
imp 33198 89
all 33199
imp 33200 89
= 13044 5
imp 33202 89
all 33203
imp 33204 89
imp 33205 33151
imp 33201 33206
+ 29551 1
= 33208 17
imp 33209 89
all 33210
imp 33211 89
= 33208 5
imp 33213 89
all 33214
imp 33215 89
imp 123 33216
imp 33212 33217
all 33218
spec 140 33154 4576
spec 33219 391 33220
spec 33207 5 33221
= 33147 2397
imp 33223 89
all 33224
imp 33225 89
imp 123 33226
imp 682 33227
imp 1801 33228
= 33147 13065
imp 33230 89
all 33231
imp 33232 89
imp 123 33233
imp 682 33234
imp 2018 33235
all 33236
= 33147 163
imp 33238 89
all 33239
imp 33240 89
imp 123 33241
imp 682 33242
imp 389 33243
all 33244
all 33245
spec 1276 51 4576
spec 33246 127 33247
spec 33237 1 33248
spec 33229 1 33249
imp 1345 89
imp 13958 89
imp 33252 2501
spec 427 127 4576
spec 33253 51 33254
mp 33251 33255 4576
mp 1389 33250 33256
= 1391 0
mul0 127
law 33259
subst 33258 0 1 15328 33260
subst 2507 391 0 33261 25811
mp 285 4576 33262
intro 33263
mp 206 33264 22515
intro 33265
mp 8018 22514 33266
mp 686 33257 33267
spec 107 1 4576
mp 107 33268 33269
mp 33197 33222 33270
imp 14974 33205
spec 125 391 4576
spec 33272 5 33273
mp 392 33274 4576
mp 33193 33271 33275
mp 33138 33189 33276
mp 425 33133 33277
imp 2965 89
all 33279
imp 33280 89
imp 23586 89
all 33282
imp 33283 89
imp 23650 89
all 33285
imp 33286 89
= 348 0
imp 4997 33288
imp 2710 33288
imp 28967 5014
all 33291
all 33292
imp 33293 28987
imp 33294 89
imp 33295 89
imp 303 33296
imp 33297 89
imp 33298 89
all 33299
imp 33300 89
imp 33301 89
all 33302
imp 33303 89
imp 33304 2915
imp 33305 89
imp 33306 89
all 33307
imp 33308 89
imp 33309 23575
imp 33310 89
imp 33311 89
imp 33290 33312
imp 33313 89
imp 33314 89
imp 33289 33315
imp 33316 89
imp 33317 89
all 33318
imp 33319 89
spec 33285 183 4576
imp 2716 15213
imp 1976 15213
imp 16303 2735
all 33324
all 33325
imp 33326 16323
imp 33327 89
imp 33328 89
imp 303 33329
imp 33330 89
imp 33331 89
all 33332
imp 33333 89
imp 33334 89
all 33335
imp 33336 89
imp 33337 29799
imp 33338 89
imp 33339 89
all 33340
imp 33341 89
imp 2019 2762
imp 2698 33343
imp 33344 89
imp 33342 33345
imp 33346 89
imp 33347 89
imp 33323 33348
imp 33349 89
imp 33350 89
imp 33322 33351
imp 33352 89
spec 33318 5 4576
mp 2716 4576 4576
intro 33355
dne 33356
intro 33357
mp 33322 4576 33358
mp 1976 4576 4576
intro 33360
dne 33361
intro 33362
mp 33323 4576 33363
imp 15055 1993
all 33365
all 33366
= 31827 15061
imp 33368 89
all 33369
imp 33370 89
+ 15066 27882
= 17 33372
imp 33373 89
all 33374
imp 33375 89
imp 33376 89
imp 33371 33377
imp 33378 89
imp 33379 89
imp 33367 33380
imp 33381 89
imp 33382 89
imp 303 33383
imp 33384 89
imp 33385 89
all 33386
imp 33387 89
imp 33388 89
all 33389
imp 33390 89
* 20178 5
= 33392 142
imp 33393 89
imp 33391 33394
imp 33395 89
spec 33340 20178 4576
= 30864 16309
imp 33398 89
all 33399
imp 33400 89
+ 16314 30862
= 17 33402
imp 33403 89
all 33404
imp 33405 89
imp 33406 89
imp 33401 33407
imp 33408 89
imp 33409 89
imp 33326 33410
imp 33411 89
imp 33412 89
imp 303 33413
imp 33414 89
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
all 33419
imp 33420 89
imp 2788 33421
spec 30921 17 30922
spec 33422 1 33423
mp 2052 33424 4576
mp 33391 4576 33425
* 1278 17
= 33427 1
* 476 64
* 304 10696
= 33430 1
= 33430 2757
refl 33429
law 33433
subst 33432 64 127 4576 33434
subst 33431 24825 142 4576 33435
* 1 1583
= 1 33430
* 1 13065
* 5 27558
= 33440 59
refl 33439
law 33442
subst 33441 13065 1583 27561 33443
spec 27434 5 27435
* 2020 5
* 12481 17
= 33447 1916
refl 33446
law 33449
subst 33448 2020 20178 27440 33450
= 1 33447
spec 27447 5 27453
subst 33452 33446 33429 33453 33450
subst 33431 33446 33392 33451 33454
subst 33431 33392 33439 33445 33455
subst 33431 33439 33437 33444 33456
subst 33438 33429 33437 33457 33434
subst 33428 33439 33437 33444 33445
subst 33428 33437 33429 33458 33459
subst 33428 33429 142 33436 33460
mp 33393 33426 33461
intro 33462
mp 33396 33397 33463
intro 33464
mp 33342 4576 33465
= 2757 0
subst 2256 127 0 4576 9818
mul0 476
law 33469
subst 33467 0 127 33468 33470
= 1 31196
refl 24825
law 33473
subst 33472 24825 142 4576 33474
subst 12016 24825 0 33471 33475
mp 1976 4576 33476
intro 33477
mp 390 16102 33478
intro 33479
intro 33480
mp 33344 33466 33481
intro 33482
mp 33347 33364 33483
intro 33484
mp 33350 33359 33485
intro 33486
mp 33353 33354 33487
intro 33488
mp 33320 33321 33489
intro 33490
intro 33491
mp 1379 4576 4576
intro 33493
intro 33494
mp 4577 4576 33495
intro 33496
dne 33497
mp 1379 33492 33498
intro 33499
mp 2052 4576 4576
intro 33501
intro 33502
mp 4577 4576 33503
intro 33504
dne 33505
mp 2052 33500 33506
intro 33507
mp 4578 33508 4576
mp 33287 4576 33509
intro 33510
gen 33511
mp 4580 4576 33512
intro 33513
dne 33514
intro 33515
mp 4583 4576 4576
intro 33517
intro 33518
mp 4585 4576 33519
intro 33520
dne 33521
mp 4583 33516 33522
intro 33523
mp 4581 4576 4576
intro 33525
intro 33526
mp 4585 4576 33527
intro 33528
dne 33529
mp 4581 33524 33530
intro 33531
mp 4586 4576 4576
intro 33533
intro 33534
mp 4588 4576 33535
intro 33536
dne 33537
mp 4586 33532 33538
intro 33539
mp 4588 4576 30300
intro 33541
dne 33542
mp 1348 33540 33543
intro 33544
mp 4589 4576 4576
intro 33546
intro 33547
mp 4591 4576 33548
intro 33549
dne 33550
mp 4589 33545 33551
intro 33552
mp 2037 4576 4576
intro 33554
intro 33555
mp 4591 4576 33556
intro 33557
dne 33558
mp 2037 33553 33559
intro 33560
mp 4592 33561 4576
mp 33284 4576 33562
intro 33563
gen 33564
mp 4594 4576 33565
intro 33566
dne 33567
mp 33281 4576 33568
intro 33569
gen 33570
mp 33020 33278 33571
intro 33572
dne 33573
mp 33128 4576 33574
intro 33575
gen 33576
mp 394 4576 33577
intro 33578
dne 33579
mp 32980 4576 33580
intro 33581
mp 396 33125 33582
intro 33583
dne 33584
mp 32980 4576 33585
intro 33586
mp 206 4576 4576
intro 33588
dne 33589
intro 33590
intro 33591
mp 33080 33113 33592
intro 33593
mp 33083 32766 33594
intro 33595
mp 33086 33091 33596
intro 33597
mp 33089 33090 33598
intro 33599
mp 33069 33070 33600
intro 33601
mp 32980 4576 33602
intro 33603
mp 207 33587 33604
intro 33605
dne 33606
mp 32980 4576 33607
intro 33608
imp 1050 251
imp 1389 33610
spec 20627 17 20628
spec 33611 51 33612
mp 389 33613 4576
mp 284 33614 4576
mp 20621 20622 33615
intro 33616
dne 33617
intro 33618
intro 33619
mp 33080 33113 33620
intro 33621
mp 33083 32766 33622
intro 33623
mp 33086 33091 33624
intro 33625
mp 33089 33090 33626
intro 33627
mp 33069 33070 33628
intro 33629
mp 32980 4576 33630
intro 33631
mp 33052 33609 33632
intro 33633
dne 33634
intro 33635
imp 1443 33131
spec 33637 1 4576
imp 136 201
imp 1152 33639
spec 22424 5 22425
spec 33640 17 33641
mp 425 33642 4576
= 349 6
imp 33644 89
all 33645
imp 33646 89
imp 33647 136
spec 708 5 4576
spec 33648 17 33649
mp 1001 33650 4576
mp 474 33643 33651
mp 846 33638 33652
intro 33653
gen 33654
mp 33023 33636 33655
intro 33656
gen 33657
intro 33658
gen 33659
mp 33032 33051 33660
mp 33013 33029 33661
gen 33662
mp 1415 33010 33663
intro 33664
s 3499
+ 33666 1
= 33667 15061
imp 33668 89
all 33669
imp 33670 89
+ 15066 3499
= 17 33672
imp 33673 89
all 33674
imp 33675 89
imp 33676 89
imp 33671 33677
imp 33678 89
imp 33679 89
imp 21068 33680
imp 33681 89
imp 33682 89
imp 303 33683
imp 33684 89
imp 33685 89
all 33686
imp 33687 89
imp 33688 89
all 33689
imp 33690 89
s 19918
+ 33692 1
= 33693 16309
imp 33694 89
all 33695
imp 33696 89
+ 16314 19918
= 17 33698
imp 33699 89
all 33700
imp 33701 89
imp 33702 89
imp 33697 33703
imp 33704 89
imp 33705 89
imp 32008 33706
imp 33707 89
imp 33708 89
imp 303 33709
imp 33710 89
imp 33711 89
all 33712
imp 33713 89
imp 33714 89
all 33715
imp 33716 89
= 7 808
imp 33718 89
all 33719
imp 33720 89
* 1 808
+ 33722 5
= 476 33723
imp 33724 89
all 33725
imp 33726 89
imp 33727 89
imp 33721 33728
imp 33729 89
imp 33730 323
imp 16303 33731
all 33732
all 33733
imp 33734 89
imp 33705 33735
imp 33736 89
imp 33737 89
all 33738
imp 33739 89
imp 33740 89
all 33741
imp 949 323
imp 28967 33743
all 33744
all 33745
imp 33746 89
imp 28986 33747
imp 33748 89
imp 33749 89
all 33750
imp 33751 89
imp 33752 89
all 33753
imp 33754 89
= 503 1105
imp 33756 89
all 33757
imp 33758 89
imp 33759 89
imp 1103 33760
imp 33761 89
imp 33762 323
imp 1097 33763
all 33764
all 33765
imp 33766 89
imp 1093 33767
imp 33768 89
imp 33769 89
all 33770
imp 33771 89
imp 33772 89
all 33773
imp 33774 89
all 33775
all 33776
spec 1128 5 4576
spec 33777 1 33778
spec 1126 348 33779
spec 33755 2615 33780
s 19943
+ 33782 1
= 33783 28973
imp 33784 89
all 33785
imp 33786 89
+ 28978 19943
= 17 33788
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
imp 33787 33793
imp 33794 89
imp 33795 89
imp 32070 33796
imp 33797 89
imp 33798 89
imp 303 33799
imp 33800 89
imp 33801 89
all 33802
imp 33803 89
imp 33804 89
all 33805
imp 33806 89
imp 3102 1993
all 33808
all 33809
s 20077
+ 33811 1
= 33812 3108
imp 33813 89
all 33814
imp 33815 89
+ 3113 20077
= 17 33817
imp 33818 89
all 33819
imp 33820 89
imp 33821 89
imp 33816 33822
imp 33823 89
imp 33824 89
imp 33810 33825
imp 33826 89
imp 33827 89
imp 303 33828
imp 33829 89
imp 33830 89
all 33831
imp 33832 89
imp 33833 89
all 33834
imp 33835 89
= 127 296
imp 33837 89
all 33838
imp 33839 89
imp 33840 89
imp 294 33841
imp 33842 89
= 350 1809
imp 33844 89
all 33845
imp 33846 89
imp 33847 89
imp 1808 33848
imp 33849 89
imp 29103 33850
imp 28967 33851
all 33852
all 33853
= 127 33788
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
imp 33787 33859
imp 33860 89
imp 33861 89
imp 33854 33862
imp 33863 89
imp 33864 89
imp 33843 33865
imp 33866 89
imp 33867 89
all 33868
imp 33869 89
spec 33834 5 4576
spec 33868 1 4576
= 247 29551
imp 33873 89
all 33874
imp 33875 89
+ 29556 51
= 142 33877
imp 33878 89
all 33879
imp 33880 89
imp 33881 89
imp 33876 33882
imp 33883 89
= 673 577
imp 33885 89
all 33886
imp 33887 89
* 51 142
s 33889
= 7 33890
imp 33891 89
all 33892
imp 33893 89
* 1 33890
+ 33895 5
= 350 33896
imp 33897 89
all 33898
imp 33899 89
imp 33900 89
imp 33894 33901
imp 33902 89
imp 33903 29547
imp 18559 33904
spec 33733 0 4576
spec 33905 51 33906
spec 677 350 4576
mp 33888 33907 33908
mp 33884 33909 4576
mp 303 4576 33910
= 5 304
imp 33912 89
* 328 350
s 33914
= 1351 33915
imp 33916 89
all 33917
imp 33918 89
* 1 33915
+ 33920 1349
= 476 33921
imp 33922 89
all 33923
imp 33924 89
imp 33925 89
imp 33919 33926
imp 33927 89
+ 328 1
= 33929 542
imp 33930 89
all 33931
imp 33932 89
+ 14941 1
= 33934 504
imp 33935 89
all 33936
imp 33937 89
* 14941 476
s 33939
= 7 33940
imp 33941 89
all 33942
imp 33943 89
* 1 33940
+ 33945 5
= 304 33946
imp 33947 89
all 33948
imp 33949 89
imp 33950 89
imp 33944 33951
imp 33952 89
* 14941 142
s 33954
= 7 33955
imp 33956 89
all 33957
imp 33958 89
* 1 33955
+ 33960 5
= 350 33961
imp 33962 89
all 33963
imp 33964 89
imp 33965 89
imp 33959 33966
imp 33967 89
imp 33953 33968
imp 33938 33969
imp 1112 33730
imp 3102 33971
all 33972
spec 33973 6 4576
spec 33970 20323 33974
= 33934 6
imp 33976 89
all 33977
imp 33978 89
imp 12996 33979
spec 190 6 4576
spec 33980 304 33981
mp 573 33982 4576
mp 33933 33975 33983
* 348 476
s 33985
= 7 33986
imp 33987 89
all 33988
imp 33989 89
* 1 33986
+ 33991 5
= 304 33992
imp 33993 89
all 33994
imp 33995 89
imp 33996 89
imp 33990 33997
imp 33998 89
= 1804 33940
imp 34000 89
all 34001
imp 34002 89
+ 33945 1802
= 304 34004
imp 34005 89
all 34006
imp 34007 89
imp 34008 89
imp 34003 34009
imp 34010 89
imp 33999 34011
imp 26613 34012
* 328 304
s 34014
= 1980 34015
imp 34016 89
all 34017
imp 34018 89
* 1 34015
+ 34020 1978
= 324 34021
imp 34022 89
all 34023
imp 34024 89
imp 34025 89
imp 34019 34026
imp 34027 89
imp 1112 34028
imp 536 34029
all 34030
spec 34031 5 4576
spec 34013 1 34032
mp 573 34033 4576
all 33973
imp 16796 1145
all 34036
all 34037
= 349 504
imp 34039 89
all 34040
imp 34041 89
imp 1039 33999
imp 34042 34043
imp 34038 34044
* 183 503
s 34046
= 7 34047
imp 34048 89
all 34049
imp 34050 89
* 1 34047
+ 34052 5
= 532 34053
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
imp 34051 34058
imp 34059 89
imp 34060 1112
imp 16878 34061
all 34062
all 34063
imp 33730 1112
imp 3102 34065
imp 34064 34066
all 34067
* 183 532
s 34069
= 7 34070
imp 34071 89
all 34072
imp 34073 89
* 1 34070
+ 34075 5
= 478 34076
imp 34077 89
all 34078
imp 34079 89
imp 34080 89
imp 34074 34081
imp 34082 89
imp 34083 1144
imp 934 34084
all 34085
all 34086
imp 949 1144
imp 1152 34088
imp 34087 34089
all 34090
all 34091
* 183 478
s 34093
= 7 34094
imp 34095 89
all 34096
imp 34097 89
* 1 34094
+ 34099 5
= 2719 34100
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
imp 34098 34105
imp 34106 89
= 532 942
imp 34108 89
all 34109
imp 34110 89
imp 34111 89
imp 940 34112
imp 34113 89
imp 34107 34114
imp 934 34115
all 34116
all 34117
= 324 1058
imp 34119 89
all 34120
imp 34121 89
imp 34122 89
imp 1056 34123
imp 34124 89
imp 34125 34060
imp 1152 34126
imp 34118 34127
all 34128
all 34129
all 34130
* 183 2719
s 34132
= 7 34133
imp 34134 89
all 34135
imp 34136 89
* 1 34133
+ 34138 5
= 4104 34139
imp 34140 89
all 34141
imp 34142 89
imp 34143 89
imp 34137 34144
imp 34145 89
imp 34146 949
imp 934 34147
all 34148
all 34149
imp 1159 34083
imp 1152 34151
imp 34150 34152
all 34153
all 34154
all 34155
all 34156
= 4133 1137
imp 34158 89
all 34159
imp 34160 89
imp 34161 89
imp 1135 34162
imp 34163 89
imp 34164 949
imp 934 34165
all 34166
all 34167
= 2719 942
imp 34169 89
all 34170
imp 34171 89
imp 34172 89
imp 940 34173
imp 34174 89
imp 1159 34175
imp 1152 34176
imp 34168 34177
all 34178
all 34179
all 34180
all 34181
all 34182
spec 1168 350 4576
spec 34183 142 34184
spec 34157 127 34185
spec 34131 17 34186
spec 34092 1847 34187
spec 34068 5 34188
spec 34045 1 34189
mp 34035 34190 4576
mp 16303 34191 4576
mp 323 34192 4576
mp 33730 34034 34193
mp 33928 33984 34194
intro 34195
= 25 324
imp 34197 89
all 34198
imp 34199 89
imp 2508 12996
imp 136 34201
spec 225 5 4576
spec 34202 304 34203
spec 33648 304 33649
mp 16303 34205 4576
mp 34200 34204 34206
mp 33913 34207 4576
mp 573 34196 34208
mp 1363 4576 34209
intro 34210
* 17 532
s 34212
+ 34213 1
* 21151 142
s 34215
= 34214 34216
imp 34217 89
all 34218
imp 34219 89
* 1 34216
+ 34221 34212
= 350 34222
imp 34223 89
all 34224
imp 34225 89
imp 34226 89
imp 34220 34227
imp 34228 89
subst 274 5 304 4576 10447
* 16800 142
s 34231
= 1804 34232
imp 34233 89
all 34234
imp 34235 89
* 1 34232
+ 34237 1802
= 350 34238
imp 34239 89
all 34240
imp 34241 89
imp 34242 89
imp 34236 34243
imp 34244 89
s 22886
= 7 34246
imp 34247 89
all 34248
imp 34249 89
* 1 34246
+ 34251 5
= 142 34252
imp 34253 89
all 34254
imp 34255 89
imp 34256 89
imp 34250 34257
imp 34258 89
= 4084 34246
imp 34260 89
all 34261
imp 34262 89
+ 34251 304
= 142 34264
imp 34265 89
all 34266
imp 34267 89
imp 34268 89
imp 34263 34269
imp 34270 89
= 5206 23262
imp 34272 89
all 34273
imp 34274 89
* 1 23262
+ 34276 324
= 350 34277
imp 34278 89
all 34279
imp 34280 89
imp 34281 89
imp 34275 34282
imp 34283 89
= 7 23262
imp 34285 89
all 34286
imp 34287 89
+ 34276 5
= 350 34289
imp 34290 89
all 34291
imp 34292 89
imp 34293 89
imp 34288 34294
imp 34295 89
imp 34296 11913
imp 34284 34297
s 22993
= 184 34299
imp 34300 89
all 34301
imp 34302 89
* 1 34299
+ 34304 17
= 476 34305
imp 34306 89
all 34307
imp 34308 89
imp 34309 89
imp 34303 34310
imp 34311 89
= 7 34299
imp 34313 89
all 34314
imp 34315 89
+ 34304 5
= 476 34317
imp 34318 89
all 34319
imp 34320 89
imp 34321 89
imp 34316 34322
imp 34323 89
imp 34324 119
imp 34312 34325
all 34326
= 184 33986
imp 34328 89
all 34329
imp 34330 89
+ 33991 17
= 304 34332
imp 34333 89
all 34334
imp 34335 89
imp 34336 89
imp 34331 34337
imp 34338 89
imp 33999 119
imp 34339 34340
all 34341
all 34342
= 324 885
imp 34344 89
all 34345
imp 34346 89
imp 34347 89
imp 883 34348
imp 34349 89
= 324 1032
imp 34351 89
all 34352
imp 34353 89
imp 34354 89
imp 1031 34355
imp 34356 89
imp 34357 119
imp 34350 34358
all 34359
all 34360
all 34361
spec 1045 127 4576
spec 34362 17 34363
spec 34343 304 34364
spec 34327 476 34365
spec 34298 1 34366
* 542 350
s 34368
= 4084 34369
imp 34370 89
all 34371
imp 34372 89
* 1 34369
+ 34374 304
= 476 34375
imp 34376 89
all 34377
imp 34378 89
imp 34379 89
imp 34373 34380
imp 34381 89
= 5206 542
imp 34383 89
all 34384
imp 34385 89
= 5410 504
imp 34387 89
all 34388
imp 34389 89
* 504 476
s 34391
= 7 34392
imp 34393 89
all 34394
imp 34395 89
* 1 34392
+ 34397 5
= 304 34398
imp 34399 89
all 34400
imp 34401 89
imp 34402 89
imp 34396 34403
imp 34404 89
imp 34405 34296
imp 34390 34406
spec 33973 304 4576
spec 34407 476 34408
spec 107 1847 4576
mp 34386 34409 34410
mp 34382 34411 4576
mp 34271 34367 34412
= 184 848
imp 34414 89
all 34415
imp 34416 89
* 1 848
+ 34418 17
= 350 34419
imp 34420 89
all 34421
imp 34422 89
imp 34423 89
imp 34417 34424
imp 34425 89
subst 34426 5 304 4576 4576
mp 34259 34413 34427
subst 34245 476 1 34428 4576
subst 34229 304 5 34230 34429
mp 1363 4576 34430
intro 34431
mp 33913 34211 34432
intro 34433
dne 34434
intro 34435
intro 34436
gen 34437
gen 34438
mp 32008 4576 34439
mp 33705 34440 4576
intro 34441
mp 33708 33911 34442
intro 34443
mp 33711 33872 34444
intro 34445
mp 33870 33871 34446
intro 34447
intro 34448
mp 33734 4576 4576
intro 34450
intro 34451
mp 33736 4576 34452
intro 34453
dne 34454
mp 33734 34449 34455
intro 34456
mp 33705 4576 4576
intro 34458
intro 34459
mp 33736 4576 34460
intro 34461
dne 34462
mp 33705 34457 34463
intro 34464
mp 33737 34465 4576
mp 33836 4576 34466
intro 34467
gen 34468
mp 33739 4576 34469
intro 34470
dne 34471
mp 33807 4576 34472
intro 34473
gen 34474
mp 33742 33781 34475
intro 34476
dne 34477
intro 34478
mp 1093 4576 4576
intro 34480
intro 34481
mp 1297 4576 34482
intro 34483
dne 34484
mp 1093 34479 34485
intro 34486
mp 1296 4576 4576
intro 34488
intro 34489
mp 1297 4576 34490
intro 34491
dne 34492
mp 1296 34487 34493
intro 34494
mp 1298 4576 4576
intro 34496
intro 34497
mp 1300 4576 34498
intro 34499
dne 34500
mp 1298 34495 34501
intro 34502
mp 1300 4576 29498
intro 34504
dne 34505
mp 303 34503 34506
intro 34507
mp 1301 34508 4576
mp 33717 4576 34509
intro 34510
gen 34511
mp 1303 4576 34512
intro 34513
dne 34514
mp 33691 4576 34515
intro 34516
gen 34517
mp 1306 4576 34518
intro 34519
dne 34520
intro 34521
gen 34522
gen 34523
gen 34524
mp 1341 33665 34525
intro 34526
+ 15145 1
= 34528 163
imp 34529 89
all 34530
imp 34531 89
= 1266 15145
imp 34533 89
all 34534
imp 34535 89
* 351 127
= 1719 34537
imp 34538 89
all 34539
imp 34540 89
+ 34537 1
= 34542 5
imp 34543 89
all 34544
imp 34545 89
= 1719 5
imp 34547 89
all 34548
imp 34549 89
imp 34546 34550
imp 34541 34551
= 31634 17
imp 34553 89
all 34554
imp 34555 89
= 31634 5
imp 34557 89
all 34558
imp 34559 89
imp 123 34560
imp 34556 34561
all 34562
s 163
spec 140 34564 4576
spec 34563 9780 34565
spec 34552 70 34566
+ 161 51
+ 34568 1
= 34569 15145
imp 34570 89
all 34571
imp 34572 89
= 1266 34568
imp 34574 89
all 34575
imp 34576 89
+ 1717 51
= 1719 34578
imp 34579 89
all 34580
imp 34581 89
+ 34578 1
= 34583 5
imp 34584 89
all 34585
imp 34586 89
imp 34587 34550
imp 34582 34588
+ 163 51
spec 34563 34590 34565
spec 34589 9780 34591
= 34564 34590
= 1265 1
imp 34594 34550
spec 125 34564 4576
spec 34595 34590 34596
+ 51 11421
= 1 34568
= 34568 1
+ 11421 51
+ 2615 1
+ 1 2615
= 34602 34603
spec 15 11421 4576
spec 34604 51 34605
= 34568 3611
refl 34590
law 34608
subst 34607 163 11421 11442 34609
subst 34600 34601 34598 34606 34610
subst 34599 34590 34598 34611 34609
s 11421
+ 2615 51
= 1 34614
= 34614 1
+ 11421 0
s 34617
+ 2615 0
s 34619
= 34620 208
add0 11421
law 34622
refl 34618
law 34624
subst 34621 34617 11421 34623 34625
addS 11421 0
law 34627
subst 34616 34618 34613 34626 34628
refl 34601
law 34630
subst 34615 34601 34613 34629 34631
= 1265 208
refl 34564
law 34634
subst 34633 163 11421 11442 34635
subst 34594 34613 34601 34632 34636
subst 34594 34601 34598 34606 34637
subst 34594 34598 34590 34612 34638
mp 34593 34597 34639
mp 34577 34592 34640
+ 161 17
+ 34642 1
= 34643 15145
imp 34644 89
all 34645
imp 34646 89
= 34569 34642
imp 34648 89
all 34649
imp 34650 89
+ 1717 127
= 34583 34652
imp 34653 89
all 34654
imp 34655 89
+ 34652 1
= 34657 5
imp 34658 89
all 34659
imp 34660 89
imp 34661 34587
imp 34656 34662
+ 12455 51
+ 34664 1
= 34665 17
imp 34666 89
all 34667
imp 34668 89
= 34665 5
imp 34670 89
all 34671
imp 34672 89
imp 123 34673
imp 34669 34674
all 34675
+ 163 5
spec 140 34590 4576
spec 34676 34677 34678
spec 34663 9780 34679
= 162 161
imp 34681 89
all 34682
imp 34683 89
= 13167 1717
imp 34685 89
all 34686
imp 34687 89
+ 1717 5
= 34583 34689
imp 34690 89
all 34691
imp 34692 89
imp 686 34693
imp 34688 34694
= 12456 12455
imp 34696 89
all 34697
imp 34698 89
+ 12455 17
+ 34700 1
= 34701 16124
imp 34702 89
all 34703
imp 34704 89
imp 123 34705
imp 34699 34706
all 34707
= 12466 127
imp 34709 89
all 34710
imp 34711 89
+ 16125 1
= 34713 150
imp 34714 89
all 34715
imp 34716 89
imp 123 34717
imp 34712 34718
all 34719
all 34720
spec 159 163 4576
spec 34721 163 34722
spec 34708 51 34723
spec 34695 5 34724
spec 107 163 4576
mp 34684 34725 34726
mp 682 34727 4576
mp 34651 34680 34728
= 34677 9780
= 34642 1
imp 34731 34661
spec 125 34677 4576
spec 34732 9780 34733
+ 5 11421
= 1 15145
= 15145 1
* 14611 5
* 14769 17
= 34739 1
+ 289 163
+ 22777 161
= 34742 1
+ 5 163
+ 17 161
= 34745 25
refl 34744
law 34747
subst 34746 163 11421 11442 34748
+ 1 161
= 34742 34750
spec 56 5 4576
refl 34741
law 34753
subst 34751 289 5 34752 34754
subst 34743 34744 34735 34749 34755
* 14769 1
+ 55 1391
= 34757 34758
spec 7067 127 7068
spec 34759 5 34760
subst 34740 34741 34735 34756 34761
= 15145 1916
= 1 14624
= 14624 1
= 22323 208
refl 19315
law 34767
subst 34766 19314 127 26405 34768
addS 127 0
law 34770
subst 34765 19315 348 34769 34771
refl 14622
law 34773
subst 34764 14622 348 34772 34774
subst 13395 14622 14611 14629 34775
refl 9780
law 34777
subst 34763 348 14611 34776 34778
subst 34737 34738 34735 34762 34779
subst 34736 9780 34735 34780 34778
+ 11421 5
spec 34604 5 34605
= 34642 42
refl 34677
law 34785
subst 34784 163 11421 11442 34786
subst 34731 34782 34735 34783 34787
subst 34731 34735 9780 34781 34788
mp 34730 34734 34789
mp 34647 34729 34790
mp 34573 34641 34791
mp 34536 34567 34792
= 34542 2429
imp 34794 89
all 34795
imp 34796 89
imp 136 34797
imp 4440 34798
* 577 17
+ 34800 1
= 34801 2397
imp 34802 89
all 34803
imp 34804 89
imp 123 34805
imp 4965 34806
all 34807
+ 22883 1
= 34809 163
imp 34810 89
all 34811
imp 34812 89
imp 123 34813
imp 13683 34814
all 34815
all 34816
spec 172 348 4576
spec 34817 17 34818
spec 34808 5 34819
spec 34799 1 34820
mp 1264 34821 4576
mp 123 34822 4576
mp 34532 34793 34823
intro 34824
intro 34825
intro 34826
gen 34827
gen 34828
gen 34829
gen 34830
mp 1277 34527 34831
intro 34832
= 51 296
imp 34834 89
all 34835
imp 34836 89
imp 34837 89
imp 294 34838
imp 34839 89
= 51 316
imp 34841 89
all 34842
imp 34843 89
imp 34844 89
imp 314 34845
imp 34846 89
s 20845
+ 34848 1
= 34849 330
imp 34850 89
all 34851
imp 34852 89
+ 335 20845
= 51 34854
imp 34855 89
all 34856
imp 34857 89
imp 34858 89
imp 34853 34859
imp 34860 89
imp 34847 34861
imp 657 34862
all 34863
all 34864
imp 34840 89
imp 34865 34866
imp 34867 89
imp 34868 89
imp 34840 34869
imp 34870 89
imp 34871 89
all 34872
imp 34873 89
spec 1257 51 4576
s 19243
= 247 34876
imp 34877 89
all 34878
imp 34879 89
* 1 34876
+ 34881 51
= 51 34882
imp 34883 89
all 34884
imp 34885 89
imp 34886 89
imp 34880 34887
imp 34888 89
* 183 51
s 34890
= 7 34891
imp 34892 89
all 34893
imp 34894 89
* 1 34891
+ 34896 5
= 51 34897
imp 34898 89
all 34899
imp 34900 89
imp 34901 89
imp 34895 34902
imp 34903 89
+ 34613 1
* 328 51
s 34906
= 34905 34907
imp 34908 89
all 34909
imp 34910 89
* 1 34907
+ 34912 11421
= 51 34913
imp 34914 89
all 34915
imp 34916 89
imp 34917 89
imp 34911 34918
imp 34919 89
imp 34904 34920
imp 657 34921
all 34922
all 34923
imp 34889 89
imp 34924 34925
imp 34926 89
imp 34927 89
imp 34889 34928
imp 34929 89
spec 34872 51 4576
+ 246 0
= 34932 34876
spec 34878 0 4576
= 34932 1
= 1 34876
= 34876 1
= 34876 208
refl 34876
law 34939
subst 34938 19243 51 19258 34940
subst 34937 246 6800 6850 34941
subst 34936 34876 6800 34942 34940
= 34932 16395
refl 34932
law 34945
subst 34944 246 6800 6850 34946
subst 34935 7006 6800 7010 34947
subst 34935 6800 34876 34943 34948
mp 34933 34934 34949
intro 34950
mp 34880 4576 34951
* 0 34876
+ 34953 51
= 51 34954
spec 34884 0 4576
= 1 34954
= 34954 1
+ 0 51
spec 3 51 4576
= 34954 3611
= 34953 1
* 0 6800
spec 49 6800 4576
= 34953 48
refl 34953
law 34966
subst 34965 34876 6800 34942 34967
subst 34962 34963 0 34964 34968
refl 34954
law 34970
subst 34961 34953 0 34969 34971
subst 34958 34959 51 34960 34972
subst 34957 34954 51 34973 34971
mp 34955 34956 34974
intro 34975
mp 34886 34952 34976
intro 34977
mp 34889 4576 34978
= 184 17
imp 34980 89
all 34981
imp 34982 89
spec 196 5 4576
= 2 17
imp 34985 89
all 34986
imp 34987 89
= 349 0
imp 34989 89
all 34990
imp 34991 89
imp 112 12996
imp 34992 34993
spec 29273 0 29274
spec 34994 5 34995
mp 657 34996 4576
spec 112 5 4576
mp 34988 34997 34998
mp 34983 34984 34999
intro 35000
dne 35001
intro 35002
intro 35003
gen 35004
gen 35005
mp 34924 4576 35006
mp 34889 35007 34978
intro 35008
mp 34927 34979 35009
intro 35010
mp 34930 34931 35011
intro 35012
mp 34874 34875 35013
intro 35014
gen 35015
mp 1260 34833 35016
intro 35017
imp 2200 89
all 35019
imp 35020 89
imp 1228 35021
all 35022
imp 2187 89
all 35024
imp 35025 89
ind 1228
spec 35024 51 4576
mp 672 35028 4576
intro 35029
mp 35026 35027 35030
imp 15086 89
all 35032
imp 35033 89
spec 35032 58 4576
s 34537
+ 35036 1
= 35037 15061
imp 35038 89
all 35039
imp 35040 89
+ 15066 34537
= 17 35042
imp 35043 89
all 35044
imp 35045 89
imp 35046 89
imp 35041 35047
imp 35048 89
imp 35049 89
imp 15058 35050
imp 35051 89
imp 35052 89
imp 303 35053
imp 35054 89
imp 35055 89
all 35056
imp 35057 89
imp 35058 89
all 35059
imp 35060 89
imp 2214 35061
spec 1224 5 4576
spec 35062 1 35063
mp 1184 35064 4576
mp 1222 35035 35065
intro 35066
mp 35034 4576 35067
intro 35068
gen 35069
mp 1227 4576 35070
intro 35071
dne 35072
intro 35073
gen 35074
mp 35023 35031 35075
mp 1229 35018 35076
intro 35077
* 351 142
s 35079
+ 35080 1
= 35081 15061
imp 35082 89
all 35083
imp 35084 89
+ 15066 35079
= 17 35086
imp 35087 89
all 35088
imp 35089 89
imp 35090 89
imp 35085 35091
imp 35092 89
imp 35093 89
imp 15058 35094
imp 35095 89
imp 35096 89
imp 303 35097
imp 35098 89
imp 35099 89
all 35100
imp 35101 89
imp 35102 89
all 35103
imp 35104 89
* 577 350
s 35106
+ 35107 1
= 35108 16309
imp 35109 89
all 35110
imp 35111 89
+ 16314 35106
= 17 35113
imp 35114 89
all 35115
imp 35116 89
imp 35117 89
imp 35112 35118
imp 35119 89
imp 35120 89
imp 16306 35121
imp 35122 89
imp 35123 89
imp 303 35124
imp 35125 89
imp 35126 89
all 35127
imp 35128 89
imp 35129 89
all 35130
imp 35131 89
imp 35120 33735
imp 35133 89
imp 35134 89
all 35135
imp 35136 89
imp 35137 89
all 35138
* 348 17
spec 33755 35140 33780
* 1847 476
s 35142
+ 35143 1
= 35144 28973
imp 35145 89
all 35146
imp 35147 89
+ 28978 35142
= 17 35149
imp 35150 89
all 35151
imp 35152 89
imp 35153 89
imp 35148 35154
imp 35155 89
imp 35156 89
imp 28970 35157
imp 35158 89
imp 35159 89
imp 303 35160
imp 35161 89
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
* 542 304
s 35169
+ 35170 1
= 35171 3108
imp 35172 89
all 35173
imp 35174 89
+ 3113 35169
= 17 35176
imp 35177 89
all 35178
imp 35179 89
imp 35180 89
imp 35175 35181
imp 35182 89
imp 35183 89
imp 3105 35184
imp 35185 89
imp 35186 89
imp 303 35187
imp 35188 89
imp 35189 89
all 35190
imp 35191 89
imp 35192 89
all 35193
imp 35194 89
= 350 490
imp 35196 89
all 35197
imp 35198 89
imp 35199 89
imp 489 35200
imp 35201 89
imp 29103 35202
imp 28967 35203
all 35204
all 35205
= 127 35149
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
imp 35148 35211
imp 35212 89
imp 35213 89
imp 35206 35214
imp 35215 89
imp 35216 89
imp 33843 35217
imp 35218 89
imp 35219 89
all 35220
imp 35221 89
spec 35193 5 4576
spec 35220 1 4576
= 485 33915
imp 35225 89
all 35226
imp 35227 89
+ 33920 483
= 476 35229
imp 35230 89
all 35231
imp 35232 89
imp 35233 89
imp 35228 35234
imp 35235 89
spec 33970 58 33974
mp 33933 35237 33983
= 29223 33940
imp 35239 89
all 35240
imp 35241 89
+ 33945 9780
= 304 35243
imp 35244 89
all 35245
imp 35246 89
imp 35247 89
imp 35242 35248
imp 35249 89
imp 33999 35250
imp 26613 35251
= 485 34015
imp 35253 89
all 35254
imp 35255 89
+ 34020 483
= 324 35257
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
imp 35256 35262
imp 35263 89
imp 1112 35264
imp 536 35265
all 35266
spec 35267 5 4576
spec 35252 1 35268
mp 573 35269 4576
mp 33730 35270 34193
mp 35236 35238 35271
intro 35272
mp 573 35273 34208
mp 497 4576 35274
intro 35275
* 6 17
s 35277
+ 35278 1
= 35279 34216
imp 35280 89
all 35281
imp 35282 89
+ 34221 35277
= 350 35284
imp 35285 89
all 35286
imp 35287 89
imp 35288 89
imp 35283 35289
imp 35290 89
+ 506 1
= 35292 34232
imp 35293 89
all 35294
imp 35295 89
+ 34237 505
= 350 35297
imp 35298 89
all 35299
imp 35300 89
imp 35301 89
imp 35296 35302
imp 35303 89
subst 35304 476 1 34428 4576
subst 35291 304 5 34230 35305
mp 497 4576 35306
intro 35307
mp 33913 35276 35308
intro 35309
dne 35310
intro 35311
intro 35312
gen 35313
gen 35314
mp 16306 4576 35315
mp 35120 35316 4576
intro 35317
mp 35123 33911 35318
intro 35319
mp 35126 35224 35320
intro 35321
mp 35222 35223 35322
intro 35323
intro 35324
mp 35133 4576 34452
intro 35326
dne 35327
mp 33734 35325 35328
intro 35329
mp 35120 4576 4576
intro 35331
intro 35332
mp 35133 4576 35333
intro 35334
dne 35335
mp 35120 35330 35336
intro 35337
mp 35134 35338 4576
mp 35195 4576 35339
intro 35340
gen 35341
mp 35136 4576 35342
intro 35343
dne 35344
mp 35168 4576 35345
intro 35346
gen 35347
mp 35139 35141 35348
intro 35349
dne 35350
intro 35351
mp 1174 4576 34482
intro 35353
dne 35354
mp 1093 35352 35355
intro 35356
mp 1172 4576 4576
intro 35358
intro 35359
mp 1174 4576 35360
intro 35361
dne 35362
mp 1172 35357 35363
intro 35364
mp 1175 4576 4576
intro 35366
intro 35367
mp 1177 4576 35368
intro 35369
dne 35370
mp 1175 35365 35371
intro 35372
mp 1177 4576 29498
intro 35374
dne 35375
mp 303 35373 35376
intro 35377
mp 1178 35378 4576
mp 35132 4576 35379
intro 35380
gen 35381
mp 1180 4576 35382
intro 35383
dne 35384
mp 35105 4576 35385
intro 35386
gen 35387
mp 1183 4576 35388
intro 35389
dne 35390
intro 35391
gen 35392
gen 35393
mp 1225 35078 35394
intro 35395
s 19159
= 7 35397
imp 35398 89
all 35399
imp 35400 89
* 1 35397
+ 35402 5
= 324 35403
imp 35404 89
all 35405
imp 35406 89
imp 35407 89
imp 35401 35408
imp 35409 89
imp 35410 89
all 35411
imp 1144 89
all 35413
imp 35414 89
= 532 316
imp 35416 89
all 35417
imp 35418 89
imp 35419 89
imp 314 35420
imp 35421 89
imp 35422 89
all 35423
imp 35424 89
all 35425
spec 771 476 4576
spec 35426 350 35427
spec 35415 5 35428
= 184 35397
imp 35430 89
all 35431
imp 35432 89
+ 35402 17
= 324 35434
imp 35435 89
all 35436
imp 35437 89
imp 35438 89
imp 35433 35439
imp 35440 89
* 540 324
s 35442
= 7 35443
imp 35444 89
all 35445
imp 35446 89
* 1 35443
+ 35448 5
= 503 35449
imp 35450 89
all 35451
imp 35452 89
imp 35453 89
imp 35447 35454
imp 35455 89
* 540 476
s 35457
= 184 35458
imp 35459 89
all 35460
imp 35461 89
* 1 35458
+ 35463 17
= 304 35464
imp 35465 89
all 35466
imp 35467 89
imp 35468 89
imp 35462 35469
imp 35470 89
= 7 35458
imp 35472 89
all 35473
imp 35474 89
+ 35463 5
= 304 35476
imp 35477 89
all 35478
imp 35479 89
imp 35480 89
imp 35475 35481
imp 35482 89
imp 35483 119
imp 35471 35484
* 351 304
s 35486
= 184 35487
imp 35488 89
all 35489
imp 35490 89
* 1 35487
+ 35492 17
= 324 35493
imp 35494 89
all 35495
imp 35496 89
imp 35497 89
imp 35491 35498
imp 35499 89
= 7 35487
imp 35501 89
all 35502
imp 35503 89
+ 35492 5
= 324 35505
imp 35506 89
all 35507
imp 35508 89
imp 35509 89
imp 35504 35510
imp 35511 89
imp 35512 119
imp 35500 35513
all 35514
* 348 324
s 35516
= 184 35517
imp 35518 89
all 35519
imp 35520 89
* 1 35517
+ 35522 17
= 503 35523
imp 35524 89
all 35525
imp 35526 89
imp 35527 89
imp 35521 35528
imp 35529 89
= 7 35517
imp 35531 89
all 35532
imp 35533 89
+ 35522 5
= 503 35535
imp 35536 89
all 35537
imp 35538 89
imp 35539 89
imp 35534 35540
imp 35541 89
imp 35542 119
imp 35530 35543
all 35544
all 35545
= 532 885
imp 35547 89
all 35548
imp 35549 89
imp 35550 89
imp 883 35551
imp 35552 89
= 532 1032
imp 35554 89
all 35555
imp 35556 89
imp 35557 89
imp 1031 35558
imp 35559 89
imp 35560 119
imp 35553 35561
all 35562
all 35563
all 35564
spec 1045 350 4576
spec 35565 142 35566
spec 35546 17 35567
spec 35515 1 35568
spec 35485 5 35569
imp 35456 35483
imp 13954 35571
imp 1097 34061
all 35573
spec 35574 17 4576
spec 35572 1 35575
mp 13844 35576 4576
mp 35410 35577 4576
mp 29222 35570 35578
mp 29394 35579 4576
subst 35456 1 5 35580 4576
mp 35441 4576 35581
intro 35582
gen 35583
mp 35412 35429 35584
intro 35585
dne 35586
intro 35587
intro 35588
intro 35589
gen 35590
gen 35591
gen 35592
gen 35593
gen 35594
gen 35595
gen 35596
mp 1169 35396 35597
intro 35598
imp 799 255
imp 686 35600
all 35601
+ 350 17
+ 35603 1
= 35604 5
imp 35605 89
all 35606
imp 35607 89
imp 35608 89
imp 35602 35609
imp 35610 89
imp 35611 89
imp 686 35612
imp 35613 89
imp 35614 89
all 35615
+ 4707 1
= 35617 5
imp 35618 89
all 35619
imp 35620 89
imp 35621 89
imp 723 35622
imp 35623 89
imp 35624 89
imp 686 35625
imp 35626 89
imp 35627 89
all 35628
imp 35629 89
spec 733 128 4576
spec 35630 5 35631
imp 1144 323
imp 308 35633
all 35634
all 35635
imp 35636 89
imp 1676 35637
imp 35638 89
imp 35639 89
all 35640
imp 35641 89
imp 35642 89
all 35643
imp 35644 89
imp 1112 1065
imp 1097 35646
all 35647
all 35648
imp 35649 89
all 35650
imp 29906 255
imp 686 35652
all 35653
imp 1144 1065
imp 308 35655
all 35656
all 35657
imp 35658 89
all 35659
imp 35660 89
imp 5184 35661
imp 35654 35662
imp 686 35663
imp 34060 1065
imp 934 35665
all 35666
all 35667
imp 35668 89
all 35669
imp 35670 89
imp 5200 35671
imp 723 35672
imp 686 35673
all 35674
= 478 942
imp 35676 89
all 35677
imp 35678 89
imp 35679 89
imp 940 35680
imp 35681 89
imp 35682 1065
imp 934 35683
all 35684
all 35685
imp 35686 89
all 35687
imp 35688 89
imp 5403 35689
imp 723 35690
imp 686 35691
all 35692
all 35693
spec 1078 142 4576
spec 35694 127 35695
spec 35675 17 35696
spec 35664 1 35697
mp 686 35698 4576
mp 35602 35699 4576
= 1895 35603
imp 35701 89
all 35702
imp 35703 89
= 1970 4707
imp 35705 89
all 35706
imp 35707 89
imp 35621 5184
imp 35708 35709
imp 123 5200
imp 5709 35711
all 35712
spec 140 142 4576
spec 35713 13472 35714
spec 35710 1 35715
= 13472 13472
spec 35702 5 4576
refl 13472
law 35719
mp 35717 35718 35720
intro 35721
mp 35704 35716 35722
mp 35608 35723 4576
mp 13958 35700 35724
imp 34060 323
imp 573 35726
all 35727
all 35728
imp 35729 89
imp 3484 35730
imp 35731 89
imp 35732 89
all 35733
imp 35734 89
imp 35735 89
all 35736
imp 35737 89
= 541 35036
imp 35739 89
all 35740
imp 35741 89
* 1 35036
+ 35743 142
= 5 35744
imp 35745 89
all 35746
imp 35747 89
imp 35748 89
imp 35742 35749
imp 35750 89
= 142 33723
imp 35752 89
all 35753
imp 35754 89
imp 35755 89
imp 33721 35756
imp 35757 89
= 127 33723
imp 35759 89
all 35760
imp 35761 89
imp 35762 89
imp 33721 35763
imp 35764 89
imp 35758 35765
imp 308 35766
all 35767
all 35768
imp 35769 89
imp 35751 35770
imp 35771 89
imp 35772 89
all 35773
imp 29906 273
imp 686 35775
all 35776
imp 26775 920
imp 686 35778
all 35779
* 577 142
s 35781
= 184 35782
imp 35783 89
all 35784
imp 35785 89
* 1 35782
+ 35787 17
= 5 35788
imp 35789 89
all 35790
imp 35791 89
imp 35792 89
imp 35786 35793
imp 35794 89
= 350 942
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
imp 940 35800
imp 35801 89
imp 35802 956
imp 573 35803
all 35804
all 35805
imp 35806 89
imp 35795 35807
imp 35808 89
imp 35809 89
all 35810
imp 35811 89
imp 720 35812
imp 35780 35813
imp 916 35814
imp 720 803
imp 686 35816
all 35817
= 5 29387
imp 35819 89
all 35820
imp 35821 89
imp 35822 89
imp 29386 35823
imp 35824 89
= 476 1105
imp 35826 89
all 35827
imp 35828 89
imp 35829 89
imp 1103 35830
imp 35831 89
= 127 1105
imp 35833 89
all 35834
imp 35835 89
imp 35836 89
imp 1103 35837
imp 35838 89
imp 35832 35839
imp 934 35840
all 35841
all 35842
imp 35843 89
imp 35825 35844
imp 35845 89
imp 35846 89
all 35847
imp 35848 89
imp 799 35849
imp 35818 35850
imp 795 35851
all 35852
spec 972 1 4576
spec 971 5 35854
spec 35853 127 35855
spec 35815 17 35856
mp 682 35857 4576
mp 35777 35858 4576
= 35617 17
imp 35860 89
all 35861
imp 35862 89
= 128 4707
imp 35864 89
all 35865
imp 35866 89
+ 304 142
= 143 35868
imp 35869 89
all 35870
imp 35871 89
+ 35868 1
= 35873 5
imp 35874 89
all 35875
imp 35876 89
imp 35877 1050
imp 35872 35878
spec 22501 35603 22502
spec 35879 5 35880
= 19966 35603
spec 35865 350 4576
spec 7212 350 7213
mp 35882 35883 35884
intro 35885
mp 35867 35881 35886
mp 35863 35887 4576
mp 132 35859 35888
imp 34083 323
imp 1843 35890
all 35891
all 35892
imp 35893 89
imp 14009 35894
imp 35895 89
imp 35896 89
all 35897
imp 35898 89
imp 35899 89
all 35900
imp 35901 89
spec 35900 1 4576
imp 1144 35765
imp 308 35904
all 35905
all 35906
imp 35907 89
imp 35751 35908
imp 35909 89
spec 35733 17 4576
mp 35751 4576 4576
= 350 33992
imp 35913 89
all 35914
imp 35915 89
imp 35916 89
imp 33990 35917
imp 35918 89
= 142 33992
imp 35920 89
all 35921
imp 35922 89
imp 35923 89
imp 33990 35924
imp 35925 89
imp 35919 35926
imp 18192 35927
= 350 1105
imp 35929 89
all 35930
imp 35931 89
imp 35932 89
imp 1103 35933
imp 35934 89
imp 35832 35935
imp 1843 35936
all 35937
spec 35938 5 4576
spec 35928 1 35939
mp 308 35940 4576
* 348 503
s 35942
= 7 35943
imp 35944 89
all 35945
imp 35946 89
* 1 35943
+ 35948 5
= 532 35949
imp 35950 89
all 35951
imp 35952 89
imp 35953 89
imp 35947 35954
imp 35955 89
imp 35956 35919
imp 18192 35957
imp 34083 35832
imp 1843 35959
all 35960
spec 35961 5 4576
spec 35958 1 35962
mp 308 35963 4576
mp 1144 35964 4576
mp 35758 35941 35965
intro 35966
intro 35967
gen 35968
gen 35969
mp 35907 35912 35970
intro 35971
mp 35910 35911 35972
intro 35973
mp 35735 35903 35974
intro 35975
intro 35976
mp 35769 4576 4576
intro 35978
intro 35979
mp 35771 4576 35980
intro 35981
dne 35982
mp 35769 35977 35983
intro 35984
intro 35912
intro 35986
mp 35771 4576 35987
intro 35988
dne 35989
mp 35751 35985 35990
intro 35991
mp 35772 35992 4576
mp 35902 4576 35993
intro 35994
gen 35995
mp 35774 35889 35996
intro 35997
dne 35998
mp 35738 4576 35999
intro 36000
gen 36001
mp 35651 35725 36002
intro 36003
dne 36004
intro 36005
mp 35608 4576 4576
intro 36007
intro 36008
mp 35610 4576 36009
intro 36010
dne 36011
mp 35608 36006 36012
intro 36013
mp 35602 4576 4576
intro 36015
intro 36016
mp 35610 4576 36017
intro 36018
dne 36019
mp 35602 36014 36020
intro 36021
mp 35611 4576 4576
intro 36023
intro 36024
mp 35613 4576 36025
intro 36026
dne 36027
mp 35611 36022 36028
intro 36029
mp 686 4576 4576
intro 36031
intro 36032
mp 35613 4576 36033
intro 36034
dne 36035
mp 686 36030 36036
intro 36037
mp 35614 36038 4576
mp 35645 4576 36039
intro 36040
gen 36041
mp 35616 35632 36042
intro 36043
dne 36044
gen 36045
gen 36046
gen 36047
gen 36048
mp 1129 35599 36049
intro 36050
imp 1112 35765
imp 2549 36052
all 36053
all 36054
imp 36055 89
all 36056
imp 36057 89
imp 720 36058
all 36059
spec 36059 5 4576
mp 25950 36061 25972
intro 36062
= 184 540
imp 36064 89
all 36065
imp 36066 89
imp 36067 36052
all 36068
all 36069
imp 36070 89
all 36071
imp 36072 89
imp 846 36073
imp 36059 36074
all 36075
imp 657 1066
all 36077
all 36078
imp 36079 89
all 36080
imp 36081 89
imp 34988 36082
ind 36059
= 0 316
imp 36085 89
all 36086
imp 36087 89
imp 36088 89
imp 314 36089
imp 36090 89
imp 33730 36091
imp 657 36092
all 36093
all 36094
spec 36080 0 4576
mp 36095 36096 35006
intro 36097
intro 36098
mp 36083 36084 36099
mp 720 4576 4576
imp 1144 956
imp 14937 36102
all 36103
all 36104
imp 36105 89
all 36106
imp 36107 89
imp 33999 89
all 36109
imp 1112 89
all 36111
imp 36112 89
= 503 316
imp 36114 89
all 36115
imp 36116 89
imp 36117 89
imp 314 36118
imp 36119 89
imp 36120 89
all 36121
imp 36122 89
all 36123
spec 771 350 4576
spec 36124 142 36125
spec 36113 5 36126
imp 34060 35839
imp 1188 36128
all 36129
all 36130
imp 36131 89
all 36132
imp 36133 89
* 540 350
s 36135
= 184 36136
imp 36137 89
all 36138
imp 36139 89
* 1 36136
+ 36141 17
= 5 36142
imp 36143 89
all 36144
imp 36145 89
imp 36146 89
imp 36140 36147
imp 36148 89
imp 35935 35839
imp 1097 36150
all 36151
all 36152
imp 36153 89
imp 36149 36154
imp 36155 89
imp 36156 89
all 36157
imp 29906 2600
imp 686 36159
all 36160
* 351 476
s 36162
= 184 36163
imp 36164 89
all 36165
imp 36166 89
* 1 36163
+ 36168 17
= 5 36169
imp 36170 89
all 36171
imp 36172 89
imp 36173 89
imp 36167 36174
imp 36175 89
= 476 1137
imp 36177 89
all 36178
imp 36179 89
imp 36180 89
imp 1135 36181
imp 36182 89
= 127 1137
imp 36184 89
all 36185
imp 36186 89
imp 36187 89
imp 1135 36188
imp 36189 89
imp 36183 36190
imp 308 36191
all 36192
all 36193
imp 36194 89
imp 36176 36195
imp 36196 89
imp 36197 89
all 36198
imp 36199 89
imp 29906 36200
imp 36161 36201
imp 8299 36202
imp 720 2982
imp 686 36204
all 36205
= 5 35434
imp 36207 89
all 36208
imp 36209 89
imp 36210 89
imp 35433 36211
imp 36212 89
= 304 34053
imp 36214 89
all 36215
imp 36216 89
imp 36217 89
imp 34051 36218
imp 36219 89
= 127 34053
imp 36221 89
all 36222
imp 36223 89
imp 36224 89
imp 34051 36225
imp 36226 89
imp 36220 36227
imp 934 36228
all 36229
all 36230
imp 36231 89
imp 36213 36232
imp 36233 89
imp 36234 89
all 36235
imp 36236 89
imp 26775 36237
imp 36206 36238
imp 8763 36239
all 36240
= 324 942
imp 36242 89
all 36243
imp 36244 89
imp 36245 89
imp 940 36246
imp 36247 89
imp 36248 956
imp 934 36249
all 36250
all 36251
imp 36252 89
imp 930 36253
imp 36254 89
imp 36255 89
all 36256
imp 36257 89
imp 720 36258
imp 923 36259
imp 916 36260
all 36261
all 36262
spec 972 5 4576
spec 36263 127 36264
spec 36241 17 36265
spec 36203 1 36266
mp 795 36267 4576
= 8 304
imp 36269 89
all 36270
imp 36271 89
imp 36272 2600
imp 686 36273
spec 36274 1 4576
mp 686 36275 4576
= 143 476
imp 36277 89
all 36278
imp 36279 89
imp 13958 123
imp 26048 36281
spec 140 1 4576
spec 139 127 36283
spec 36282 350 36284
mp 799 36285 4576
mp 36280 36286 4576
mp 26775 36276 36287
intro 36288
intro 36289
gen 36290
mp 806 36268 36291
= 2712 142
imp 36293 89
all 36294
imp 36295 89
imp 5403 123
imp 34200 36297
spec 139 476 36283
spec 36298 127 36299
* 540 304
s 36301
= 7 36302
imp 36303 89
all 36304
imp 36305 89
* 1 36302
+ 36307 5
= 324 36308
imp 36309 89
all 36310
imp 36311 89
imp 36312 89
imp 36306 36313
imp 36314 89
= 8 324
imp 36316 89
all 36317
imp 36318 89
imp 36315 36319
= 8 503
imp 36321 89
all 36322
imp 36323 89
imp 1144 36324
all 36325
= 8 532
imp 36327 89
all 36328
imp 36329 89
imp 35422 36330
all 36331
all 36332
spec 977 476 4576
spec 36333 350 36334
spec 36326 17 36335
spec 36320 1 36336
mp 33999 36337 4576
mp 36272 36300 36338
mp 36296 36339 4576
mp 799 36292 36340
imp 34083 36190
imp 15055 36342
all 36343
all 36344
imp 36345 89
all 36346
imp 36347 89
spec 36346 1 4576
imp 16088 89
= 349 304
imp 36351 89
all 36352
imp 36353 89
= 476 35535
imp 36355 89
all 36356
imp 36357 89
imp 36358 89
imp 35534 36359
imp 36360 89
= 142 35535
imp 36362 89
all 36363
imp 36364 89
imp 36365 89
imp 35534 36366
imp 36367 89
imp 36361 36368
imp 36354 36369
= 350 34053
imp 36371 89
all 36372
imp 36373 89
imp 36374 89
imp 34051 36375
imp 36376 89
imp 36220 36377
imp 573 36378
all 36379
spec 36380 5 4576
spec 36370 1 36381
mp 1097 36382 4576
* 348 532
s 36384
= 7 36385
imp 36386 89
all 36387
imp 36388 89
* 1 36385
+ 36390 5
= 478 36391
imp 36392 89
all 36393
imp 36394 89
imp 36395 89
imp 36389 36396
imp 36397 89
imp 36398 36361
imp 36354 36399
imp 34107 36220
imp 573 36401
all 36402
spec 36403 5 4576
spec 36400 1 36404
mp 1097 36405 4576
mp 34060 36406 4576
mp 35935 36383 36407
intro 36408
spec 34202 350 34203
spec 33648 350 33649
mp 1188 36411 4576
mp 4820 36410 36412
mp 36350 36413 4576
mp 1097 36409 36414
mp 35839 4576 36415
intro 36416
* 6 324
s 36418
= 184 36419
imp 36420 89
all 36421
imp 36422 89
* 1 36419
+ 36424 17
= 142 36425
imp 36426 89
all 36427
imp 36428 89
imp 36429 89
imp 36423 36430
imp 36431 89
subst 274 5 350 4576 10447
* 577 503
s 36434
= 7 36435
imp 36436 89
all 36437
imp 36438 89
* 1 36435
+ 36440 5
= 532 36441
imp 36442 89
all 36443
imp 36444 89
imp 36445 89
imp 36439 36446
imp 36447 89
* 1847 324
s 36449
= 7 36450
imp 36451 89
all 36452
imp 36453 89
* 1 36450
+ 36455 5
= 142 36456
imp 36457 89
all 36458
imp 36459 89
imp 36460 89
imp 36454 36461
imp 36462 89
= 541 36435
imp 36464 89
all 36465
imp 36466 89
+ 36440 142
= 532 36468
imp 36469 89
all 36470
imp 36471 89
imp 36472 89
imp 36467 36473
imp 36474 89
* 1847 532
s 36476
= 502 36477
imp 36478 89
all 36479
imp 36480 89
* 1 36477
+ 36482 350
= 478 36483
imp 36484 89
all 36485
imp 36486 89
imp 36487 89
imp 36481 36488
imp 36489 89
= 7 36477
imp 36491 89
all 36492
imp 36493 89
+ 36482 5
= 478 36495
imp 36496 89
all 36497
imp 36498 89
imp 36499 89
imp 36494 36500
imp 36501 89
imp 36502 7173
imp 36490 36503
* 542 478
s 36505
= 184 36506
imp 36507 89
all 36508
imp 36509 89
* 1 36506
+ 36511 17
= 2719 36512
imp 36513 89
all 36514
imp 36515 89
imp 36516 89
imp 36510 36517
imp 36518 89
= 7 36506
imp 36520 89
all 36521
imp 36522 89
+ 36511 5
= 2719 36524
imp 36525 89
all 36526
imp 36527 89
imp 36528 89
imp 36523 36529
imp 36530 89
imp 36531 119
imp 36519 36532
all 36533
* 348 2719
s 36535
= 184 36536
imp 36537 89
all 36538
imp 36539 89
* 1 36536
+ 36541 17
= 4104 36542
imp 36543 89
all 36544
imp 36545 89
imp 36546 89
imp 36540 36547
imp 36548 89
= 7 36536
imp 36550 89
all 36551
imp 36552 89
+ 36541 5
= 4104 36554
imp 36555 89
all 36556
imp 36557 89
imp 36558 89
imp 36553 36559
imp 36560 89
imp 36561 119
imp 36549 36562
all 36563
all 36564
= 4133 885
imp 36566 89
all 36567
imp 36568 89
imp 36569 89
imp 883 36570
imp 36571 89
= 4133 1032
imp 36573 89
all 36574
imp 36575 89
imp 36576 89
imp 1031 36577
imp 36578 89
imp 36579 119
imp 36572 36580
all 36581
all 36582
all 36583
spec 1045 503 4576
spec 36584 324 36585
spec 36565 350 36586
spec 36534 127 36587
spec 36504 1 36588
mp 36475 36589 4576
mp 36448 36590 4576
subst 36463 127 1 36591 4576
intro 36592
* 6 532
s 36594
= 184 36595
imp 36596 89
all 36597
imp 36598 89
* 1 36595
+ 36600 17
= 478 36601
imp 36602 89
all 36603
imp 36604 89
imp 36605 89
imp 36599 36606
imp 36607 89
subst 2983 350 5 36433 8819
subst 36608 5 350 36609 4576
mp 36448 36593 36610
subst 36432 350 5 36433 36611
mp 35839 4576 36612
intro 36613
mp 36350 36417 36614
intro 36615
dne 36616
intro 36617
intro 36618
gen 36619
gen 36620
mp 36131 36349 36621
intro 36622
intro 36623
mp 36153 4576 4576
intro 36625
intro 36626
mp 36155 4576 36627
intro 36628
dne 36629
mp 36153 36624 36630
intro 36631
mp 36149 4576 4576
intro 36633
intro 36634
mp 36155 4576 36635
intro 36636
dne 36637
mp 36149 36632 36638
intro 36639
mp 36156 36640 4576
mp 36348 4576 36641
intro 36642
gen 36643
mp 36158 36341 36644
intro 36645
dne 36646
mp 36134 4576 36647
intro 36648
gen 36649
mp 36110 36127 36650
intro 36651
dne 36652
mp 36108 4576 36653
intro 36654
gen 36655
mp 36057 36101 36656
intro 36657
dne 36658
intro 36659
= 25 183
imp 36661 89
all 36662
imp 36663 89
imp 201 123
imp 36664 36665
spec 139 208 36283
spec 36666 17 36667
spec 117 1 4576
mp 117 36668 36669
mp 846 36670 4576
mp 720 36660 36671
intro 36672
intro 36673
gen 36674
mp 36076 36100 36675
mp 36060 36063 36676
intro 36677
intro 36678
intro 36679
gen 36680
gen 36681
gen 36682
gen 36683
mp 1079 36051 36684
intro 36685
+ 893 5
= 36687 350
imp 36688 89
all 36689
imp 36690 89
imp 36691 89
imp 1031 36692
imp 36693 89
+ 893 17
= 36695 350
imp 36696 89
all 36697
imp 36698 89
imp 36699 89
imp 883 36700
imp 36701 89
= 349 36136
imp 36703 89
all 36704
imp 36705 89
* 36136 1
+ 36707 127
= 36708 476
imp 36709 89
all 36710
imp 36711 89
imp 36712 89
imp 36706 36713
imp 36714 89
= 7 36136
imp 36716 89
all 36717
imp 36718 89
+ 36707 5
= 36720 476
imp 36721 89
all 36722
imp 36723 89
imp 36724 89
imp 36719 36725
imp 36726 89
imp 36727 2507
imp 36715 36728
* 36163 1
+ 36730 17
= 36731 304
imp 36732 89
all 36733
imp 36734 89
imp 36735 89
imp 36167 36736
imp 36737 89
= 7 36163
imp 36739 89
all 36740
imp 36741 89
+ 36730 5
= 36743 304
imp 36744 89
all 36745
imp 36746 89
imp 36747 89
imp 36742 36748
imp 36749 89
imp 36750 119
imp 36738 36751
all 36752
= 1002 324
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
imp 1001 36758
imp 36759 89
= 740 324
imp 36761 89
all 36762
imp 36763 89
imp 36764 89
imp 738 36765
imp 36766 89
imp 36767 119
imp 36760 36768
all 36769
all 36770
spec 1021 142 4576
spec 36771 309 36772
spec 36753 5 36773
spec 36729 1 36774
+ 36141 5
= 476 36776
imp 36777 89
all 36778
imp 36779 89
imp 36780 89
imp 36719 36781
imp 36782 89
imp 36783 36727
* 936 1
+ 36785 5
= 36786 304
imp 36787 89
all 36788
imp 36789 89
imp 36790 89
imp 940 36791
imp 36792 89
imp 949 36793
all 36794
= 324 316
imp 36796 89
all 36797
imp 36798 89
imp 36799 89
imp 314 36800
imp 36801 89
= 754 324
imp 36803 89
all 36804
imp 36805 89
imp 36806 89
imp 314 36807
imp 36808 89
imp 36802 36809
all 36810
all 36811
spec 1026 142 4576
spec 36812 127 36813
spec 36795 17 36814
spec 36784 5 36815
mp 892 36816 4576
mp 36702 36775 36817
spec 36784 1 36815
mp 1039 36819 4576
mp 36694 36818 36820
intro 36821
intro 36822
gen 36823
gen 36824
gen 36825
gen 36826
gen 36827
mp 1046 36686 36828
intro 36829
mp 314 4576 4576
intro 36831
intro 36832
mp 322 4576 36833
intro 36834
dne 36835
mp 314 4576 36836
mp 320 4576 4576
intro 36838
intro 36839
mp 322 4576 36840
intro 36841
dne 36842
spec 36697 1 4576
* 851 5
+ 36845 17
= 36846 1
subst 3044 142 316 4576 8342
= 36846 42
= 893 884
spec 66 310 4576
spec 36850 1 36851
refl 754
law 36853
subst 36849 753 315 36852 36854
subst 36847 316 142 36848 36855
mp 755 36844 36856
intro 36857
mp 36699 4576 36858
intro 36859
gen 36860
mp 319 36843 36861
intro 36862
dne 36863
mp 758 36837 36864
intro 36865
intro 36866
gen 36867
gen 36868
gen 36869
gen 36870
mp 1027 36830 36871
intro 36872
imp 988 89
all 36874
+ 983 17
= 984 36876
= 12062 3539
imp 36878 29830
spec 12070 17 12071
spec 36879 983 36880
+ 15163 142
= 36882 1
+ 28999 127
+ 15163 127
= 36884 36885
= 349 351
imp 36887 89
all 36888
imp 36889 89
= 541 577
imp 36891 89
all 36892
imp 36893 89
+ 352 127
= 36895 476
+ 28999 142
= 36897 476
imp 36898 219
imp 36896 36899
imp 36894 36900
= 502 1847
imp 36902 89
all 36903
imp 36904 89
+ 578 142
= 36906 304
* 577 1
+ 36908 350
= 36909 304
imp 36910 219
imp 36907 36911
imp 36905 36912
all 36913
= 4811 542
imp 36915 89
all 36916
imp 36917 89
+ 1848 350
= 36919 324
* 1847 1
+ 36921 17
= 36922 324
imp 36923 219
imp 36920 36924
imp 36918 36925
all 36926
all 36927
= 541 504
imp 36929 89
all 36930
imp 36931 89
+ 543 127
= 36933 503
* 542 1
+ 36935 17
= 36936 503
imp 36937 219
imp 36934 36938
imp 36932 36939
all 36940
all 36941
all 36942
all 26823
spec 996 350 4576
spec 36944 142 36945
spec 36943 17 36946
spec 36928 127 36947
spec 36914 1 36948
spec 36901 5 36949
mp 36890 36950 4576
mp 988 36951 4576
mp 985 36952 4576
mp 123 15294 36953
= 502 577
imp 36955 89
all 36956
imp 36957 89
= 36882 476
= 36884 476
imp 36960 720
imp 36959 36961
imp 36958 36962
= 4811 1847
imp 36964 89
all 36965
imp 36966 89
+ 578 350
= 36968 304
+ 36908 142
= 36970 304
imp 36971 219
imp 36969 36972
imp 36967 36973
all 36974
= 4084 542
imp 36976 89
all 36977
imp 36978 89
+ 1848 476
= 36980 324
imp 36981 36924
imp 36979 36982
all 36983
all 36984
spec 36943 127 36946
spec 36985 17 36986
spec 36975 5 36987
spec 36963 1 36988
mp 982 36989 4576
mp 985 36990 4576
mp 988 36991 4576
mp 219 36954 36992
subst 274 5 1 36993 10447
subst 258 1 5 36994 12611
refl 36876
law 36996
subst 36886 5 1 36995 36997
= 1 36895
refl 987
law 37000
subst 36999 987 350 4576 37001
subst 11954 987 36876 36998 37002
subst 36883 350 36876 37003 4576
mp 36877 36881 37004
mp 21502 4576 37005
intro 37006
gen 37007
mp 36875 4576 37008
intro 37009
dne 37010
mp 37 4576 37011
intro 37012
gen 37013
mp 1005 4576 37014
intro 37015
dne 37016
intro 37017
mp 1013 4576 4576
intro 37019
intro 37020
mp 1015 4576 37021
intro 37022
dne 37023
mp 1013 37018 37024
intro 37025
mp 738 4576 4576
intro 37027
intro 37028
mp 1015 4576 37029
intro 37030
dne 37031
mp 738 37026 37032
intro 37033
mp 1016 37034 4576
intro 37035
mp 1006 4576 4576
intro 37037
intro 37038
mp 1008 4576 37039
intro 37040
dne 37041
mp 1006 37036 37042
intro 37043
intro 32849
intro 37045
mp 1008 4576 37046
intro 37047
dne 37048
mp 1001 37044 37049
intro 37050
mp 1009 37051 4576
intro 37052
intro 37053
gen 37054
gen 37055
gen 37056
gen 37057
mp 1022 36873 37058
intro 37059
s 36882
+ 37061 1
= 37062 36882
imp 37063 89
all 37064
imp 37065 89
spec 196 984 4576
+ 36895 1
= 37068 36882
imp 37069 89
all 37070
imp 37071 89
= 37062 36895
imp 37073 89
all 37074
imp 37075 89
+ 29424 350
s 37077
+ 37078 1
+ 34800 142
= 37079 37080
imp 37081 89
all 37082
imp 37083 89
+ 37080 1
= 37085 5
imp 37086 89
all 37087
imp 37088 89
= 37079 5
imp 37090 89
all 37091
imp 37092 89
imp 37089 37093
imp 37084 37094
* 1847 142
+ 37096 476
s 37097
+ 37098 1
= 37099 17
imp 37100 89
all 37101
imp 37102 89
= 37099 5
imp 37104 89
all 37105
imp 37106 89
imp 123 37107
imp 37103 37108
all 37109
s 984
spec 140 37111 4576
spec 37110 987 37112
spec 37095 984 37113
+ 15163 351
+ 37115 1
= 37116 36895
imp 37117 89
all 37118
imp 37119 89
= 37062 37115
imp 37121 89
all 37122
imp 37123 89
+ 29424 577
= 37079 37125
imp 37126 89
all 37127
imp 37128 89
+ 37125 1
= 37130 5
imp 37131 89
all 37132
imp 37133 89
imp 37134 37093
imp 37129 37135
+ 983 540
spec 37110 37137 37112
spec 37136 987 37138
+ 15163 540
+ 37140 1
= 37141 37115
imp 37142 89
all 37143
imp 37144 89
= 37062 37140
imp 37146 89
all 37147
imp 37148 89
+ 29424 351
= 37079 37150
imp 37151 89
all 37152
imp 37153 89
+ 37150 1
= 37155 5
imp 37156 89
all 37157
imp 37158 89
imp 37159 37093
imp 37154 37160
+ 983 348
spec 37110 37162 37112
spec 37161 37137 37163
= 37111 37162
= 37061 1
imp 37166 37093
spec 125 37111 4576
spec 37167 37162 37168
= 1 37140
addS 983 127
law 37171
refl 37162
law 37173
subst 37170 37162 37111 37172 37174
mp 37165 37169 37175
mp 37149 37164 37176
+ 15163 1
= 37178 15163
imp 37179 89
all 37180
imp 37181 89
+ 29424 1
= 37183 29424
imp 37184 89
all 37185
imp 37186 89
+ 29424 5
= 37155 37188
imp 37189 89
all 37190
imp 37191 89
imp 4810 37192
imp 37187 37193
+ 37096 1
= 37195 37096
imp 37196 89
all 37197
imp 37198 89
+ 37096 17
+ 37200 1
+ 37096 5
= 37201 37202
imp 37203 89
all 37204
imp 37205 89
imp 123 37206
imp 37199 37207
all 37208
+ 34368 1
= 37210 127
imp 37211 89
all 37212
imp 37213 89
+ 34368 17
+ 37215 1
= 37216 150
imp 37217 89
all 37218
imp 37219 89
imp 123 37220
imp 37214 37221
all 37222
all 37223
spec 159 983 4576
spec 37224 983 37225
spec 37209 348 37226
spec 37194 540 37227
spec 107 983 4576
mp 37182 37228 37229
mp 982 37230 4576
mp 37145 37177 37231
mp 37124 37139 37232
+ 352 1
= 37234 36895
imp 37235 89
all 37236
imp 37237 89
= 37116 352
imp 37239 89
all 37240
imp 37241 89
= 37130 34800
imp 37243 89
all 37244
imp 37245 89
= 34801 5
imp 37247 89
all 37248
imp 37249 89
imp 37250 37134
imp 37246 37251
+ 37096 1847
+ 37253 1
= 37254 17
imp 37255 89
all 37256
imp 37257 89
= 37254 5
imp 37259 89
all 37260
imp 37261 89
imp 123 37262
imp 37258 37263
all 37264
spec 140 37137 4576
spec 37265 986 37266
spec 37252 987 37267
* 351 183
+ 37269 1
= 37270 352
imp 37271 89
all 37272
imp 37273 89
= 37116 37269
imp 37275 89
all 37276
imp 37277 89
* 577 348
= 37130 37279
imp 37280 89
all 37281
imp 37282 89
+ 37279 1
= 37284 5
imp 37285 89
all 37286
imp 37287 89
imp 37288 37134
imp 37283 37289
* 540 6
spec 37265 37291 37266
spec 37290 986 37292
= 37137 37291
= 37115 1
imp 37295 37134
spec 125 37137 4576
spec 37296 37291 37297
= 1 37269
mulS 540 5
law 37300
refl 37291
law 37302
subst 37299 37291 37137 37301 37303
mp 37294 37298 37304
mp 37278 37293 37305
= 37284 578
imp 37307 89
all 37308
imp 37309 89
imp 12996 37310
imp 21608 37311
= 4084 1847
imp 37313 89
all 37314
imp 37315 89
= 34809 1848
imp 37317 89
all 37318
imp 37319 89
imp 123 37320
imp 37316 37321
all 37322
= 5206 127
imp 37324 89
all 37325
imp 37326 89
* 542 17
+ 37328 1
= 37329 163
imp 37330 89
all 37331
imp 37332 89
imp 123 37333
imp 37327 37334
all 37335
all 37336
spec 172 540 4576
spec 37337 540 37338
spec 37323 6 37339
spec 37312 1 37340
mp 21604 37341 21625
mp 201 37342 4576
mp 37274 37306 37343
mp 37242 37268 37344
= 987 987
spec 37236 17 4576
mp 37346 37347 37001
intro 37348
mp 37238 37345 37349
mp 37120 37233 37350
mp 37076 37114 37351
= 987 984
= 36895 1
imp 37354 37089
spec 125 987 4576
spec 37355 984 37356
= 1 36882
refl 984
law 37359
subst 37358 984 350 4576 37360
subst 37354 350 984 37361 4576
mp 37353 37357 37362
mp 37072 37352 37363
mp 37066 37067 37364
intro 37365
mp 201 37366 13340
intro 37367
dne 37368
intro 37369
intro 37370
intro 37371
gen 37372
gen 37373
gen 37374
gen 37375
gen 37376
gen 37377
mp 997 37060 37378
intro 37379
+ 5 315
= 37381 142
spec 26046 315 4576
* 5 851
+ 17 37384
= 37385 1
spec 13541 315 13542
subst 37386 316 142 36848 37387
mp 37382 37383 37388
intro 37389
mp 26048 4576 37390
intro 37391
gen 37392
mp 319 36843 37393
intro 37394
dne 37395
intro 37396
gen 37397
gen 37398
gen 37399
gen 37400
mp 978 37380 37401
intro 37402
s 26847
* 37404 1
* 36136 17
s 37406
= 37405 37407
imp 37408 89
all 37409
imp 37410 89
imp 1443 37411
all 37412
imp 37413 89
all 37414
imp 219 803
imp 686 37416
all 37417
* 6 476
s 37419
* 37420 1
* 33986 17
s 37422
= 37421 37423
imp 37424 89
all 37425
imp 37426 89
imp 846 37427
all 37428
imp 37429 89
all 37430
imp 37431 89
imp 37418 37432
imp 795 37433
spec 865 17 4576
spec 37434 5 37435
mp 916 37436 4576
mp 923 37437 4576
+ 36141 127
= 5 37439
imp 37440 89
all 37441
imp 37442 89
imp 37443 89
imp 36706 37444
imp 37445 89
imp 1112 35839
imp 1097 37447
all 37448
all 37449
imp 37450 89
imp 37446 37451
imp 37452 89
imp 37453 89
all 37454
imp 37455 89
s 36845
* 850 350
+ 37458 17
* 37457 37459
+ 350 37460
= 37461 885
imp 37462 89
all 37463
imp 37464 89
imp 37465 89
imp 883 37466
imp 37467 89
* 36163 127
s 37469
* 36162 304
+ 37471 142
* 37470 37472
+ 304 37473
= 37474 942
imp 37475 89
all 37476
imp 37477 89
imp 37478 89
imp 940 37479
imp 37480 89
imp 949 37481
imp 934 37482
all 37483
all 37484
imp 37485 89
imp 37468 37486
imp 37487 89
s 753
* 309 142
+ 37490 5
* 37489 37491
+ 142 37492
spec 37454 37493 4576
= 25 850
imp 37495 89
all 37496
imp 37497 89
imp 136 33647
spec 190 5 4576
spec 37499 309 37500
= 143 850
imp 37502 89
all 37503
imp 37504 89
imp 13958 136
imp 26768 37506
imp 123 1050
imp 1880 37508
all 37509
spec 140 5 4576
spec 37510 127 37511
spec 37507 309 37512
mp 25966 37513 4576
+ 33889 1
= 37515 850
imp 37516 89
all 37517
imp 37518 89
= 143 33889
imp 37520 89
all 37521
imp 37522 89
* 51 350
= 1895 37524
imp 37525 89
all 37526
imp 37527 89
+ 37524 1
= 37529 5
imp 37530 89
all 37531
imp 37532 89
imp 37533 13958
imp 37528 37534
spec 15115 29550 15116
spec 37535 309 37536
= 127 29550
spec 28344 29550 28345
= 1 33889
spec 56 127 4576
refl 29550
law 37542
subst 37540 29550 127 37541 37543
mp 37538 37539 37544
mp 37523 37537 37545
= 37529 983
imp 37547 89
all 37548
imp 37549 89
imp 13958 37550
imp 23461 37551
+ 22777 1
= 37553 352
imp 37554 89
all 37555
imp 37556 89
imp 123 37557
imp 21685 37558
all 37559
= 37553 163
imp 37561 89
all 37562
imp 37563 89
imp 123 37564
imp 916 37565
all 37566
all 37567
spec 172 51 4576
spec 37568 183 37569
spec 37560 127 37570
spec 37552 127 37571
mp 23457 37572 23470
spec 107 127 4576
mp 13189 37573 37574
mp 37519 37546 37575
mp 37505 37514 37576
mp 37498 37501 37577
mp 883 4576 37578
* 1 37491
+ 37580 142
* 37581 310
+ 37582 5
= 37493 37583
spec 37463 37581 4576
s 893
* 37586 37459
+ 350 37587
* 1 37459
+ 37589 350
* 37590 851
+ 37591 17
= 37588 37592
s 36707
* 36135 476
+ 37595 5
* 37594 37596
+ 476 37597
* 1 37596
+ 37599 476
* 37600 36136
+ 37601 5
= 37598 37602
all 37603
s 36730
* 36162 17
+ 37606 5
* 37605 37607
+ 17 37608
* 1 37607
+ 37610 17
* 37611 36163
+ 37612 5
= 37609 37613
all 37614
all 37615
spec 878 309 4576
spec 37616 142 37617
spec 37604 5 37618
spec 37593 1 37619
mp 37584 37585 37620
intro 37621
mp 37465 37579 37622
intro 37623
mp 37468 4576 37624
= 36785 37473
imp 37626 89
all 37627
imp 37628 89
* 35397 1
= 37630 5
imp 37631 89
all 37632
imp 37633 89
+ 324 5
= 37635 35434
imp 37636 89
all 37637
imp 37638 89
imp 37639 89
imp 35433 37640
imp 37641 89
imp 37634 37642
imp 35441 37643
+ 37595 127
* 37407 37645
= 184 35443
imp 37647 89
all 37648
imp 37649 89
+ 35448 17
= 503 37651
imp 37652 89
all 37653
imp 37654 89
imp 37655 89
imp 37650 37656
imp 37657 89
* 35443 1
= 37659 5
imp 37660 89
all 37661
imp 37662 89
= 6078 37651
imp 37664 89
all 37665
imp 37666 89
imp 37667 89
imp 37650 37668
imp 37669 89
imp 37663 37670
imp 37658 37671
all 37672
= 184 35943
imp 37674 89
all 37675
imp 37676 89
+ 35948 17
= 532 37678
imp 37679 89
all 37680
imp 37681 89
imp 37682 89
imp 37677 37683
imp 37684 89
* 35943 1
= 37686 5
imp 37687 89
all 37688
imp 37689 89
= 6090 37678
imp 37691 89
all 37692
imp 37693 89
imp 37694 89
imp 37677 37695
imp 37696 89
imp 37690 37697
imp 37685 37698
all 37699
all 37700
= 478 885
imp 37702 89
all 37703
imp 37704 89
imp 37705 89
imp 883 37706
imp 37707 89
+ 478 5
= 37709 885
imp 37710 89
all 37711
imp 37712 89
imp 37713 89
imp 883 37714
imp 37715 89
imp 897 37716
imp 37708 37717
all 37718
all 37719
all 37720
spec 911 476 4576
spec 37721 350 37722
spec 37701 5 37723
spec 37673 1 37724
spec 37644 37646 37725
mp 949 37726 4576
= 36785 37470
imp 37728 89
all 37729
imp 37730 89
* 577 304
s 37732
* 37733 142
s 37734
= 37630 37735
imp 37736 89
all 37737
imp 37738 89
* 37735 5
= 37630 37740
imp 37741 89
all 37742
imp 37743 89
imp 37739 37744
= 37659 17
imp 37746 89
all 37747
imp 37748 89
= 37659 69
imp 37750 89
all 37751
imp 37752 89
imp 37749 37753
all 37754
spec 705 37404 4576
spec 37755 37407 37756
spec 37745 37645 37757
* 6 304
s 37759
* 37760 1
= 37761 37735
imp 37762 89
all 37763
imp 37764 89
imp 12197 37765
spec 37766 5 4576
mp 934 37767 4576
mp 37731 37758 37768
mp 37629 37727 37769
intro 37770
intro 37771
gen 37772
gen 37773
mp 37485 37625 37774
intro 37775
mp 37488 37494 37776
intro 37777
mp 37456 4576 37778
intro 37779
gen 37780
mp 37415 37438 37781
intro 37782
dne 37783
intro 37784
intro 37785
intro 37786
gen 37787
gen 37788
gen 37789
gen 37790
mp 973 37403 37791
intro 37792
mp 883 4576 4576
intro 37794
intro 37795
mp 891 4576 37796
intro 37797
dne 37798
mp 883 4576 37799
mp 889 4576 4576
intro 37801
intro 37802
mp 891 4576 37803
intro 37804
dne 37805
= 19419 37439
imp 37807 89
all 37808
imp 37809 89
= 36707 17
imp 37811 89
all 37812
+ 36168 142
= 4446 37814
imp 37815 89
all 37816
imp 37817 89
* 8 36136
+ 37819 127
= 19419 37820
spec 37816 8 4576
* 18 36163
+ 37823 142
= 3539 37824
* 5 36136
+ 37826 127
subst 2703 476 37827 4576 11925
* 17 36163
+ 37829 142
+ 37830 1
= 37831 37824
* 36163 5
= 1 37833
refl 36707
law 37835
subst 37834 36707 17 4576 37836
subst 1471 17 36707 37837 10219
+ 37830 37833
= 37839 1
* 1 25689
* 5 25689
+ 1230 127
+ 37842 37843
+ 5 37844
+ 11927 37845
+ 37841 37846
+ 1 37847
= 1 37824
= 37824 1
+ 37842 1230
+ 5 37851
+ 11927 37852
+ 37841 37853
+ 1 37854
+ 37855 127
* 5 22220
* 17 22220
+ 37858 19163
+ 17 37859
+ 1583 37860
+ 37857 37861
+ 5 37862
+ 37863 142
= 37864 1
+ 37854 127
+ 1 37866
+ 37862 142
+ 5 37868
= 37869 8
= 37868 1
+ 37853 127
+ 37841 37872
+ 37861 142
+ 37857 37874
+ 37857 1
= 37875 37876
= 37874 1
+ 37852 127
+ 11927 37879
+ 37860 142
+ 1583 37881
+ 1583 1
= 37882 37883
= 37881 1
+ 37851 127
+ 5 37886
+ 37859 142
+ 17 37888
= 37889 25
+ 37859 1
+ 19163 1
+ 37858 37892
= 37891 37893
* 127 22226
+ 37895 5
+ 37896 1
+ 37895 8
= 37897 37898
all 37899
spec 23 37842 4576
spec 37900 1230 37901
spec 37894 127 37902
refl 37887
law 37904
subst 37890 37886 37844 37903 37905
+ 37860 1
+ 17 37891
= 37907 37908
spec 7229 37851 7230
spec 37909 127 37910
subst 37885 37887 37845 37906 37911
refl 37880
law 37913
subst 37884 37879 37845 37912 37914
+ 37861 1
+ 1583 37907
= 37916 37917
+ 27541 5
+ 37919 1
+ 27541 8
= 37920 37921
all 37922
spec 23 11927 4576
spec 37923 37852 37924
spec 37918 127 37925
subst 37878 37880 37846 37915 37926
refl 37873
law 37928
subst 37877 37872 37846 37927 37929
+ 37862 1
+ 37857 37916
= 37931 37932
* 17 22226
+ 37934 5
+ 37935 1
+ 37934 8
= 37936 37937
all 37938
spec 23 37841 4576
spec 37939 37853 37940
spec 37933 127 37941
subst 37871 37873 37847 37930 37942
refl 37867
law 37944
subst 37870 37866 37847 37943 37945
+ 37863 1
+ 5 37931
= 37947 37948
spec 22 37854 17286
spec 37949 127 37950
subst 37865 37867 37848 37946 37951
= 37824 12062
= 37823 1
+ 25689 350
+ 51 37955
* 13 37956
+ 22220 476
+ 51 37958
* 7184 37959
= 37960 1
+ 37841 11927
+ 1 37962
+ 37963 37852
+ 37857 1583
+ 5 37965
+ 37966 37860
= 37967 1
+ 37962 37852
+ 1 37969
+ 37965 37860
+ 5 37971
= 37972 8
+ 37965 1
+ 37857 37883
= 37974 37975
spec 37939 11927 37940
spec 37976 37852 37977
refl 37970
law 37979
subst 37973 37969 37854 37978 37980
+ 37966 1
+ 5 37974
= 37982 37983
spec 22 37962 17286
spec 37984 37852 37985
subst 37968 37970 37855 37981 37986
* 1 37956
* 5 37956
+ 37988 37989
* 5 37959
* 17 37959
+ 37991 37992
= 37993 1
+ 37963 37989
+ 37966 37992
= 37996 37982
= 37992 1
* 5 37955
+ 14834 37999
* 17 37958
+ 13510 38001
= 38002 1
+ 5 37999
+ 17 38001
= 38005 25
+ 22220 1
* 17 38007
+ 37858 70
= 38008 38009
* 127 8
+ 163 391
= 38011 38012
all 38013
spec 74 5 4576
spec 38014 25689 38015
spec 38010 350 38016
refl 38004
law 38018
subst 38006 37999 37851 38017 38019
+ 1 38001
= 38002 38021
refl 38000
law 38023
subst 38022 14834 5 31548 38024
subst 38003 38004 37852 38020 38025
* 17 673
+ 13510 70
= 38027 38028
spec 38014 51 38015
spec 38029 37955 38030
subst 37998 38000 37852 38026 38031
refl 37995
law 38033
subst 37997 37989 37852 38032 38034
+ 1 37992
= 37993 38036
= 37991 1
* 1 37955
+ 52 38039
* 5 37958
+ 14834 38041
= 38042 1
+ 1 38039
+ 5 38041
= 38045 8
* 5 38007
+ 37857 59
= 38047 38048
spec 73 25689 14844
spec 38049 350 38050
refl 38044
law 38052
subst 38046 38039 37962 38051 38053
+ 1 38041
= 38042 38055
refl 38040
law 38057
subst 38056 52 1 14852 38058
subst 38043 38044 37963 38054 38059
spec 14859 37955 14860
subst 38038 38040 37963 38060 38061
refl 37990
law 38063
subst 38037 37988 37963 38062 38064
subst 37994 37995 37964 38035 38065
* 7184 1
+ 59 70
= 38067 38068
spec 80 1 4576
spec 79 5 38070
spec 38069 37956 38071
subst 37961 37990 37964 38066 38072
subst 37961 37964 37855 37987 38073
* 13 36136
* 7184 36163
= 38076 38067
= 36163 1
+ 37955 51
+ 37958 51
= 38080 1
+ 25689 17263
+ 22220 673
+ 51 38007
= 38083 38084
+ 22226 8
+ 5 22238
= 38086 38087
all 38088
spec 34 25689 4576
spec 38089 51 38090
spec 38085 350 38091
+ 25689 14781
+ 22220 17296
= 38094 38007
refl 38093
law 38096
subst 38095 14781 17263 17295 38097
+ 37958 1
+ 22220 1970
= 38099 38100
+ 22226 5
+ 38102 1
= 38103 38086
all 38104
spec 23 25689 4576
spec 38105 350 38106
spec 38101 51 38107
subst 38081 38093 38082 38098 38108
subst 38081 38082 37956 38092 38109
s 37955
= 1 38080
+ 37955 0
s 38113
+ 37958 0
s 38115
= 38116 208
add0 37955
law 38118
refl 38114
law 38120
subst 38117 38113 37955 38119 38121
addS 37955 0
law 38123
subst 38081 38114 38111 38122 38124
refl 38079
law 38126
subst 38112 38079 38111 38125 38127
= 36163 208
= 36162 1
* 14769 350
* 17263 476
= 38132 1
+ 350 25689
spec 11379 25689 11380
+ 37524 25689
+ 19244 22220
+ 1 22220
= 38137 38138
spec 56 350 4576
refl 38136
law 38141
subst 38139 37524 350 38140 38142
* 17263 1
+ 55 1834
= 38144 38145
spec 7067 142 7068
spec 38146 350 38147
subst 38133 38136 38134 38143 38148
subst 38133 38134 37955 38135 38149
= 36162 20178
refl 36135
law 38152
subst 38151 540 14769 22336 38153
subst 38130 38131 37955 38150 38154
refl 36136
law 38156
subst 38129 36135 37955 38155 38157
subst 38078 38111 38079 38128 38158
subst 38078 38079 37956 38110 38159
refl 38075
law 38161
subst 38077 36136 37956 38160 38162
= 37823 36168
refl 37819
law 38165
subst 38164 8 13 17318 38166
subst 37954 38075 37957 38163 38167
subst 37954 37957 37855 38074 38168
refl 37820
law 38170
subst 37953 37819 37855 38169 38171
subst 37850 37856 37848 37952 38172
subst 37849 37820 37848 38173 38171
+ 37845 37963
+ 19163 142
+ 37858 38176
+ 17 38177
+ 38178 37966
= 38179 1
+ 11927 37844
+ 37841 38181
+ 1 38182
+ 5 38183
+ 1583 38177
+ 37857 38185
+ 5 38186
+ 17 38187
= 38188 1
+ 5 38182
+ 1 38190
+ 17 38186
+ 5 38192
= 38193 8
= 38192 1
+ 5 38181
+ 37841 38196
+ 17 38185
+ 37857 38198
= 38199 37876
+ 17 37883
+ 1583 25
= 38201 38202
spec 14618 11927 14619
spec 38203 37844 38204
refl 38197
law 38206
subst 38200 38196 37846 38205 38207
+ 17 37876
+ 37857 25
= 38209 38210
spec 14618 37841 14619
spec 38211 38181 38212
subst 38195 38197 37847 38208 38213
refl 38191
law 38215
subst 38194 38190 37847 38214 38216
spec 32 38182 17362
subst 38189 38191 37848 38217 38218
+ 37844 37963
+ 5 38220
+ 38177 37966
+ 17 38222
= 38223 25
= 38222 1
+ 11927 37843
+ 37841 38226
+ 1 38227
+ 37842 38228
+ 1583 38176
+ 37857 38230
+ 5 38231
+ 37858 38232
= 38233 1
+ 37842 38227
+ 1 38235
+ 37858 38231
+ 5 38237
= 38238 8
= 38237 1
+ 37842 38226
+ 37841 38241
+ 37858 38230
+ 37857 38243
= 38244 37876
+ 37858 37883
+ 37858 1
+ 1583 38247
= 38246 38248
+ 37895 1
+ 5 38250
= 37898 38251
all 38252
spec 34 37842 4576
spec 38253 11927 38254
spec 38249 37843 38255
refl 38242
law 38257
subst 38245 38241 38181 38256 38258
+ 37858 37876
+ 37857 38247
= 38260 38261
spec 38253 37841 38254
spec 38262 38226 38263
subst 38240 38242 38182 38259 38264
refl 38236
law 38266
subst 38239 38235 38182 38265 38267
+ 37858 8
+ 5 38247
= 38269 38270
spec 38253 1 38254
spec 38271 38227 38272
subst 38234 38236 38183 38268 38273
+ 37843 37963
+ 37842 38275
+ 38176 37966
+ 37858 38277
= 38278 38247
= 38277 1
+ 11927 127
+ 37841 38281
+ 1 38282
+ 1230 38283
+ 1583 142
+ 37857 38285
+ 5 38286
+ 19163 38287
= 38288 1
+ 1230 38282
+ 1 38290
+ 19163 38286
+ 5 38292
= 38293 8
= 38292 1
+ 1230 38281
+ 37841 38296
+ 19163 38285
+ 37857 38298
= 38299 37876
+ 19163 37883
+ 1583 37892
= 38301 38302
+ 19176 8
+ 5 19349
= 38304 38305
all 38306
spec 34 1230 4576
spec 38307 11927 38308
spec 38303 127 38309
refl 38297
law 38311
subst 38300 38296 38226 38310 38312
+ 19163 37876
+ 37857 37892
= 38314 38315
spec 38307 37841 38308
spec 38316 38281 38317
subst 38295 38297 38227 38313 38318
refl 38291
law 38320
subst 38294 38290 38227 38319 38321
+ 19163 8
+ 5 37892
= 38323 38324
spec 38307 1 38308
spec 38325 38282 38326
subst 38289 38291 38228 38322 38327
+ 127 37963
+ 1230 38329
+ 142 37966
+ 19163 38331
= 38332 37892
= 38331 1
+ 127 37962
+ 1 38335
+ 142 37965
+ 5 38337
= 38338 8
= 38337 1
+ 127 11927
+ 37841 38341
+ 142 1583
+ 37857 38343
= 38344 37876
spec 14627 11927 14628
refl 38342
law 38347
subst 38345 38341 38281 38346 38348
+ 142 37876
+ 37857 143
= 38350 38351
spec 14681 37841 14682
spec 38352 11927 38353
subst 38340 38342 38282 38349 38354
refl 38336
law 38356
subst 38339 38335 38282 38355 38357
spec 14681 1 14682
spec 14776 37962 38359
subst 38334 38336 38283 38358 38360
refl 38330
law 38362
subst 38333 38329 38283 38361 38363
+ 38176 1
+ 19163 143
= 38365 38366
+ 19176 5
+ 38368 1
= 38369 38304
all 38370
spec 23 1230 4576
spec 38371 127 38372
spec 38367 37963 38373
subst 38280 38330 38284 38364 38374
subst 38280 38284 38228 38328 38375
refl 38276
law 38377
subst 38279 38275 38228 38376 38378
+ 38177 1
+ 37858 38365
= 38380 38381
spec 37900 37843 37901
spec 38382 37963 38383
subst 38225 38276 38229 38379 38384
subst 38225 38229 38183 38274 38385
refl 38221
law 38387
subst 38224 38220 38183 38386 38388
+ 38178 1
+ 17 38380
= 38390 38391
spec 7229 37844 7230
spec 38392 37963 38393
subst 38180 38221 38184 38389 38394
subst 38180 38184 37848 38219 38395
+ 37845 36707
+ 38178 37833
= 38398 38390
= 37833 1
* 37956 1
* 37959 5
= 38402 1
* 37955 1
+ 55 38404
* 37958 5
+ 289 38406
= 38407 1
+ 1 38404
+ 5 38406
= 38410 8
= 38406 1
+ 31120 1834
* 22220 5
+ 38414 13065
= 38415 1
+ 37841 1834
+ 37857 13065
= 38418 37876
= 2020 20178
spec 66 350 4576
spec 38420 1 38421
refl 38417
law 38423
subst 38419 1834 11927 38422 38424
= 38415 28480
= 38414 1
* 142 11927
* 350 1583
= 38429 1
* 3404 350
* 1230 1
* 5 1834
= 38432 38433
spec 85 142 20857
spec 38434 350 38435
* 1391 350
* 2397 476
= 38438 20178
refl 38437
law 38440
subst 38439 1391 3404 14727 38441
= 1 38438
spec 32445 1 32446
spec 25011 350 38444
subst 38443 38437 38428 38445 38441
subst 38430 38437 38431 38442 38446
subst 38430 38431 37841 38436 38447
* 350 13065
= 38449 1834
refl 31121
law 38451
subst 38450 1834 11927 38422 38452
* 22220 1
* 350 2020
= 38454 38455
spec 32445 350 32446
spec 38456 1 38457
subst 38427 31121 38428 38453 38458
subst 38427 38428 37841 38448 38459
refl 38413
law 38461
subst 38426 31120 37841 38460 38462
subst 38416 38417 37962 38425 38463
* 37958 1
+ 38454 2020
= 38465 38466
* 38102 1
* 22226 1
+ 38469 59
= 38468 38470
all 38471
spec 80 25689 4576
spec 38472 350 38473
spec 38467 1 38474
subst 38412 38413 37962 38464 38475
refl 38409
law 38477
subst 38411 38404 37962 38476 38478
+ 1 38406
= 38407 38480
refl 38405
law 38482
subst 38481 55 1 14754 38483
subst 38408 38409 37963 38479 38484
* 37959 1
+ 55 38465
= 38486 38487
spec 7067 37955 7068
spec 38488 1 38489
subst 38403 38405 37963 38485 38490
= 37833 64
subst 38492 36136 37956 38160 37836
subst 38400 38401 37963 38491 38493
refl 38397
law 38495
subst 38399 36707 37963 38494 38496
+ 1 37833
= 37839 38498
= 37830 1
= 37830 12062
= 37829 1
= 37829 70
refl 37826
law 38504
subst 38503 36136 37956 38160 38505
subst 38502 37989 37852 38032 38506
refl 37827
law 38508
subst 38501 37826 37852 38507 38509
subst 38500 37879 37845 37912 38510
+ 37827 36707
refl 38512
law 38513
subst 38499 37827 37845 38511 38514
subst 37840 38397 38175 38497 38515
subst 37840 38175 37848 38396 38516
subst 37840 37848 37820 38174 38517
subst 37832 36707 17 37838 38518
subst 37825 37827 476 37828 38519
mp 37821 37822 38520
intro 38521
mp 37818 4576 38522
intro 38523
gen 38524
mp 37813 4576 38525
intro 38526
dne 38527
mp 37810 4576 38528
intro 38529
gen 38530
mp 888 37806 38531
intro 38532
dne 38533
mp 902 37800 38534
intro 38535
intro 38536
intro 38537
gen 38538
gen 38539
gen 38540
gen 38541
gen 38542
mp 912 37793 38543
intro 38544
* 1080 2493
+ 127 38546
= 38547 1
* 127 127
* 17 38549
* 1 38550
+ 17 2620
+ 5 38552
+ 38551 38553
+ 24965 38554
+ 20851 38555
+ 64 38556
* 5 2493
+ 38558 127
* 38559 540
+ 38560 17
= 1 38561
= 38561 1
+ 38551 38552
+ 24965 38564
+ 20851 38565
+ 64 38566
+ 38567 5
* 5 2615
* 142 142
* 127 38570
* 5 38571
+ 127 11418
+ 38572 38573
+ 24967 38574
+ 38569 38575
+ 10696 38576
+ 38577 17
= 38578 1
+ 38566 5
+ 64 38580
+ 38576 17
+ 10696 38582
= 38583 13408
= 38582 1
+ 38565 5
+ 20851 38586
+ 38575 17
+ 38569 38588
+ 38569 1
= 38589 38590
= 38588 1
+ 38564 5
+ 24965 38593
+ 38574 17
+ 24967 38595
+ 24967 1
= 38596 38597
= 38595 1
+ 38552 5
+ 38551 38600
+ 38573 17
+ 38572 38602
+ 38572 1
= 38603 38604
= 38602 1
+ 5 2620
+ 17 38607
+ 127 25
+ 17 128
= 38609 38610
spec 14777 5 14778
spec 38611 2620 38612
+ 2620 5
+ 17 38614
+ 11418 17
+ 127 38616
= 38617 128
+ 11418 1
+ 1 11418
= 38619 38620
spec 15 2620 4576
spec 38621 5 38622
refl 38615
law 38624
subst 38618 38614 38607 38623 38625
+ 38573 1
+ 127 38619
= 38627 38628
spec 14795 2620 14796
spec 38629 5 38630
subst 38606 38615 38608 38626 38631
subst 38606 38608 38553 38613 38632
refl 38601
law 38634
subst 38605 38600 38553 38633 38635
+ 38574 1
+ 38572 38627
= 38637 38638
* 350 350
* 142 38640
* 17 38641
+ 38642 5
+ 38643 1
+ 38642 8
= 38644 38645
all 38646
spec 23 38551 4576
spec 38647 38552 38648
spec 38639 5 38649
subst 38599 38601 38554 38636 38650
refl 38594
law 38652
subst 38598 38593 38554 38651 38653
+ 38575 1
+ 24967 38637
= 38655 38656
* 17 25689
+ 38658 5
+ 38659 1
+ 38658 8
= 38660 38661
all 38662
spec 23 24965 4576
spec 38663 38564 38664
spec 38657 5 38665
subst 38592 38594 38555 38654 38666
refl 38587
law 38668
subst 38591 38586 38555 38667 38669
+ 38576 1
+ 38569 38655
= 38671 38672
* 17 1311
+ 38674 5
+ 38675 1
+ 38674 8
= 38676 38677
all 38678
spec 23 20851 4576
spec 38679 38565 38680
spec 38673 5 38681
subst 38585 38587 38556 38670 38682
refl 38581
law 38684
subst 38584 38580 38556 38683 38685
+ 38577 1
+ 10696 38671
= 38687 38688
+ 38614 1
+ 2620 8
= 38690 38691
all 38692
spec 23 64 4576
spec 38693 38566 38694
spec 38689 5 38695
subst 38579 38581 38557 38686 38696
= 38561 42
= 38560 1
+ 24965 17
+ 64 38700
* 38701 14611
+ 24967 127
+ 10696 38703
* 38704 14769
= 38705 1
+ 64 20851
+ 38707 38565
+ 10696 38569
+ 38709 1
+ 10696 38590
= 38710 38711
spec 38693 20851 38694
spec 38712 38565 38713
* 64 14611
* 38700 14611
+ 38715 38716
* 10696 14769
* 38703 14769
+ 38718 38719
= 38720 1
+ 38707 38716
+ 38709 38719
= 38723 38710
= 38719 1
+ 24965 38551
+ 38726 38552
+ 24967 38572
+ 38728 1
+ 24967 38604
= 38729 38730
spec 38663 38551 38664
spec 38731 38552 38732
* 24965 14611
* 17 14611
+ 38734 38735
* 24967 14769
* 127 14769
+ 38737 38738
= 38739 1
+ 38726 38735
+ 38728 38738
= 38742 38729
= 38738 1
+ 13510 2620
+ 13512 11418
= 38746 38620
refl 38745
law 38748
subst 38747 13510 17 13521 38749
spec 13528 127 13534
subst 38744 38745 38552 38750 38751
refl 38741
law 38753
subst 38743 38735 38552 38752 38754
+ 1 38738
= 38739 38756
= 38737 1
* 24965 51
* 24965 127
+ 38759 38760
* 24967 51
* 24967 142
+ 38762 38763
= 38764 1
+ 24965 38760
+ 24967 38763
= 38767 38597
= 38763 1
* 2620 127
* 1 38770
* 11418 142
* 5 38772
= 38773 59
spec 11448 127 11449
refl 38771
law 38776
subst 38774 38770 38550 38775 38777
* 24967 1
* 5 11446
= 38779 38780
spec 85 2620 20857
spec 38781 127 38782
subst 38769 38771 38551 38778 38783
refl 38766
law 38785
subst 38768 38760 38551 38784 38786
+ 1 38763
= 38764 38788
spec 53 24965 4576
refl 38761
law 38791
subst 38789 38759 24965 38790 38792
subst 38765 38766 38726 38787 38793
* 24967 673
+ 38762 38779
= 38795 38796
* 38658 8
* 38658 5
* 38658 1
+ 38799 38800
= 38798 38801
all 38802
spec 74 24965 4576
spec 38803 51 38804
spec 38797 127 38805
subst 38758 38761 38726 38794 38806
refl 38736
law 38808
subst 38757 38734 38726 38807 38809
subst 38740 38741 38727 38755 38810
* 38703 1
+ 38779 391
= 38812 38813
* 38659 1
+ 38800 59
= 38815 38816
all 38817
spec 80 24965 4576
spec 38818 17 38819
spec 38814 14611 38820
subst 38725 38736 38727 38811 38821
subst 38725 38727 38565 38733 38822
refl 38722
law 38824
subst 38724 38716 38565 38823 38825
+ 1 38719
= 38720 38827
= 38718 1
* 64 51
+ 38830 20722
* 10696 51
+ 38832 20842
= 38833 1
+ 64 20722
+ 10696 20842
= 38836 13408
refl 38835
law 38838
subst 38837 20722 20851 20859 38839
+ 1 20842
= 38833 38841
spec 53 64 4576
refl 38831
law 38844
subst 38842 38830 64 38843 38845
subst 38834 38835 38707 38840 38846
* 10696 673
+ 38832 20854
= 38848 38849
* 2620 8
+ 11417 11392
= 38851 38852
all 38853
spec 74 64 4576
spec 38854 51 38855
spec 38850 127 38856
subst 38829 38831 38707 38847 38857
refl 38717
law 38859
subst 38828 38715 38707 38858 38860
subst 38721 38722 38708 38826 38861
* 38704 1
+ 20854 38812
= 38863 38864
* 38614 1
+ 11392 59
= 38866 38867
all 38868
spec 80 64 4576
spec 38869 38700 38870
spec 38865 14611 38871
subst 38706 38717 38708 38862 38872
subst 38706 38708 38567 38714 38873
* 38701 348
* 38704 540
= 38876 38863
refl 38875
law 38878
subst 38877 348 14611 34776 38879
* 1 540
= 38560 38881
= 38559 1
+ 64 24965
+ 38884 17
+ 10696 24967
+ 38886 1
+ 10696 38597
= 38887 38888
spec 38693 24965 38694
spec 38889 17 38890
= 38559 3539
= 38558 1
* 1 38607
* 5 25
+ 10696 59
= 38895 38896
spec 73 5 14844
spec 38897 2620 38898
= 38558 59
= 2493 1
= 2493 42
refl 868
law 38903
subst 38902 784 2620 11454 38904
subst 38901 38614 38607 38623 38905
refl 871
law 38907
subst 38900 868 38607 38906 38908
subst 38893 38894 38884 38899 38909
refl 872
law 38911
subst 38892 871 38884 38910 38912
subst 38883 38885 38701 38891 38913
refl 873
law 38915
subst 38882 872 38701 38914 38916
subst 38699 38875 38702 38880 38917
subst 38699 38702 38567 38874 38918
refl 874
law 38920
subst 38698 873 38567 38919 38921
subst 38563 38568 38557 38697 38922
subst 38562 874 38557 38923 38921
+ 38551 38607
+ 24965 38925
+ 20851 38926
+ 64 38927
+ 17 38928
+ 17 11418
+ 38572 38930
+ 24967 38931
+ 38569 38932
+ 10696 38933
+ 127 38934
= 38935 1
+ 17 38927
+ 64 38937
+ 127 38933
+ 10696 38939
= 38940 13408
= 38939 1
+ 17 38926
+ 20851 38943
+ 127 38932
+ 38569 38945
= 38946 38590
= 38945 1
+ 17 38925
+ 24965 38949
+ 127 38931
+ 24967 38951
= 38952 38597
= 38951 1
+ 38551 38608
+ 127 38930
+ 38572 38956
= 38957 38604
refl 38955
law 38959
subst 38958 38608 38553 38613 38960
+ 127 38604
+ 38572 128
= 38962 38963
spec 14777 38551 14778
spec 38964 38607 38965
subst 38954 38955 38554 38961 38966
refl 38950
law 38968
subst 38953 38949 38554 38967 38969
+ 127 38597
+ 24967 128
= 38971 38972
spec 14777 24965 14778
spec 38973 38925 38974
subst 38948 38950 38555 38970 38975
refl 38944
law 38977
subst 38947 38943 38555 38976 38978
+ 127 38590
+ 38569 128
= 38980 38981
spec 14777 20851 14778
spec 38982 38926 38983
subst 38942 38944 38556 38979 38984
refl 38938
law 38986
subst 38941 38937 38556 38985 38987
+ 127 13408
+ 10696 128
= 38989 38990
spec 14777 64 14778
spec 38991 38927 38992
subst 38936 38938 38557 38988 38993
= 38547 128
= 38546 1
+ 1 1653
+ 51 38997
* 38998 38607
+ 5 20845
+ 51 39000
* 39001 38930
= 39002 1
+ 20851 38726
+ 64 39004
+ 38607 39005
+ 38569 38728
+ 10696 39007
+ 38930 39008
= 39009 1
+ 38551 2620
+ 24965 39011
+ 20851 39012
+ 64 39013
+ 5 39014
+ 38572 11418
+ 24967 39016
+ 38569 39017
+ 10696 39018
+ 17 39019
= 39020 1
+ 5 39013
+ 64 39022
+ 17 39018
+ 10696 39024
= 39025 13408
= 39024 1
+ 5 39012
+ 20851 39028
+ 17 39017
+ 38569 39030
= 39031 38590
= 39030 1
+ 5 39011
+ 24965 39034
+ 17 39016
+ 24967 39036
= 39037 38597
+ 17 38604
+ 38572 25
= 39039 39040
spec 14618 38551 14619
spec 39041 2620 39042
refl 39035
law 39044
subst 39038 39034 38925 39043 39045
+ 17 38597
+ 24967 25
= 39047 39048
spec 14618 24965 14619
spec 39049 39011 39050
subst 39033 39035 38926 39046 39051
refl 39029
law 39053
subst 39032 39028 38926 39052 39054
+ 17 38590
+ 38569 25
= 39056 39057
spec 14618 20851 14619
spec 39058 39012 39059
subst 39027 39029 38927 39055 39060
refl 39023
law 39062
subst 39026 39022 38927 39061 39063
+ 17 13408
+ 10696 25
= 39065 39066
spec 14618 64 14619
spec 39067 39013 39068
subst 39021 39023 38928 39064 39069
+ 2620 39005
+ 5 39071
+ 11418 39008
+ 17 39073
= 39074 25
= 39073 1
+ 2620 39004
+ 64 39077
+ 11418 39007
+ 10696 39079
= 39080 13408
= 39079 1
+ 2620 38726
+ 20851 39083
+ 11418 38728
+ 38569 39085
= 39086 38590
= 39085 1
+ 2620 38551
+ 24965 39089
+ 11418 38572
+ 24967 39091
= 39092 38597
spec 38621 38551 38622
refl 39090
law 39095
subst 39093 39089 39011 39094 39096
+ 11418 38597
+ 24967 38619
= 39098 39099
+ 25689 8
+ 25689 1
+ 5 39102
= 39101 39103
all 39104
spec 34 2620 4576
spec 39105 24965 39106
spec 39100 38551 39107
subst 39088 39090 39012 39097 39108
refl 39084
law 39110
subst 39087 39083 39012 39109 39111
+ 11418 38590
+ 38569 38619
= 39113 39114
spec 39105 20851 39106
spec 39115 38726 39116
subst 39082 39084 39013 39112 39117
refl 39078
law 39119
subst 39081 39077 39013 39118 39120
+ 11418 13408
+ 10696 38619
= 39122 39123
spec 39105 64 39106
spec 39124 39004 39125
subst 39076 39078 39014 39121 39126
refl 39072
law 39128
subst 39075 39071 39014 39127 39129
+ 38930 1
+ 17 38619
= 39131 39132
spec 7229 2620 7230
spec 39133 39005 39134
subst 39010 39072 39015 39130 39135
subst 39010 39015 38928 39070 39136
* 51 38607
* 38997 38607
+ 39138 39139
* 51 38930
* 39000 38930
+ 39141 39142
= 39143 1
+ 38607 39139
+ 38930 39142
= 39146 39131
= 39142 1
+ 20851 38551
+ 38884 39149
+ 38569 38572
+ 38886 39151
= 39152 1
+ 24965 39149
+ 64 39154
+ 24967 39151
+ 10696 39156
= 39157 13408
+ 24967 38590
+ 38569 38597
= 39159 39160
+ 38658 1
+ 5 39162
= 38661 39163
all 39164
spec 34 24965 4576
spec 39165 20851 39166
spec 39161 38551 39167
refl 39155
law 39169
subst 39158 39154 39004 39168 39170
spec 38889 39149 38890
subst 39153 39155 39005 39171 39172
* 1653 38607
+ 38894 39174
* 5 38930
* 20845 38930
+ 39176 39177
= 39178 1
+ 38884 39174
+ 38886 39177
= 39181 38887
= 39177 1
* 1653 5
* 1653 2620
+ 39184 39185
* 20845 17
* 20845 11418
+ 39187 39188
= 39189 1
+ 20851 39185
+ 38569 39188
= 39192 38590
= 39188 1
* 127 2620
* 1 39195
* 142 11418
* 5 39197
= 39198 59
= 39197 1
* 784 127
* 2492 142
= 39202 3404
refl 39201
law 39204
subst 39203 784 2620 11454 39205
= 1 39202
* 142 391
= 25877 39208
spec 25012 17 25013
spec 39209 127 39210
subst 39207 39201 39195 39211 39205
subst 39200 39201 38770 39206 39212
subst 39200 38770 38550 38775 39213
refl 39196
law 39215
subst 39199 39195 38550 39214 39216
spec 24998 2620 24999
subst 39194 39196 38551 39217 39218
refl 39191
law 39220
subst 39193 39185 38551 39219 39221
+ 1 39188
= 39189 39223
= 39187 1
* 5 161
= 39226 59
refl 24048
law 39228
subst 39227 163 11421 11442 39229
spec 24998 5 24999
subst 39225 24048 20851 39230 39231
refl 39186
law 39233
subst 39224 39184 20851 39232 39234
subst 39190 39191 39149 39222 39235
* 20845 25
+ 39187 24996
= 39237 39238
* 2610 8
* 2610 5
* 2610 1
+ 39241 39242
= 39240 39243
all 39244
spec 74 1653 4576
spec 39245 5 39246
spec 39239 2620 39247
subst 39183 39186 39149 39236 39248
refl 39180
law 39250
subst 39182 39174 39149 39249 39251
+ 1 39177
= 39178 39253
refl 39175
law 39255
subst 39254 38894 38884 38899 39256
subst 39179 39180 39150 39252 39257
* 39000 1
+ 59 24996
= 39259 39260
spec 79 1653 38070
spec 39261 38607 39262
subst 39148 39175 39150 39258 39263
subst 39148 39150 39005 39173 39264
refl 39145
law 39266
subst 39147 39139 39005 39265 39267
+ 1 39142
= 39143 39269
= 39141 1
* 51 2620
+ 289 39272
* 51 11418
+ 22777 39274
= 39275 1
+ 5 39272
+ 17 39274
= 39278 25
spec 56 2620 4576
refl 39277
law 39281
subst 39279 39272 2620 39280 39282
+ 1 39274
= 39275 39284
refl 39273
law 39286
subst 39285 289 5 34752 39287
subst 39276 39277 38607 39283 39288
* 51 25
+ 22777 55
= 39290 39291
spec 19269 5 19270
spec 39292 2620 39293
subst 39271 39273 38607 39289 39294
refl 39140
law 39296
subst 39270 39138 38607 39295 39297
subst 39144 39145 39006 39268 39298
* 39001 1
+ 55 39259
= 39300 39301
spec 7067 38997 7068
spec 39302 38607 39303
subst 39003 39140 39006 39299 39304
subst 39003 39006 38928 39137 39305
* 38998 868
* 39001 2493
= 39308 39300
refl 39307
law 39310
subst 39309 868 38607 38906 39311
* 1 2493
= 38546 39313
= 1080 1
+ 38997 51
+ 39000 51
= 39317 1
+ 51 1653
+ 1 39319
spec 17271 1653 17273
+ 1653 51
+ 1 39322
+ 20845 51
+ 5 39324
= 39325 8
+ 20845 1
+ 1 20845
= 39327 39328
spec 15 1653 4576
spec 39329 51 39330
refl 39323
law 39332
subst 39326 39322 39319 39331 39333
+ 39000 1
+ 5 39327
= 39335 39336
spec 22 1653 17286
spec 39337 51 39338
subst 39318 39323 39320 39334 39339
subst 39318 39320 38998 39321 39340
s 38997
= 1 39317
+ 38997 0
s 39344
+ 39000 0
s 39346
= 39347 208
add0 38997
law 39349
refl 39345
law 39351
subst 39348 39344 38997 39350 39352
addS 38997 0
law 39354
subst 39318 39345 39342 39353 39355
refl 39316
law 39357
subst 39343 39316 39342 39356 39358
= 1080 208
= 983 1
* 14769 5
= 39362 1
+ 289 2429
= 39364 1
+ 1 391
+ 5 2429
= 39367 8
refl 39366
law 39369
subst 39368 391 1653 25004 39370
+ 1 2429
= 39364 39372
refl 19279
law 39374
subst 39373 55 1 14754 39375
subst 39365 39366 38997 39371 39376
spec 34759 1 34760
subst 39363 19279 38997 39377 39378
= 983 64
refl 739
law 39381
subst 39380 348 14611 34776 39382
subst 39361 19278 38997 39379 39383
refl 867
law 39385
subst 39360 739 38997 39384 39386
subst 39315 39342 39316 39359 39387
subst 39315 39316 38998 39341 39388
refl 869
law 39390
subst 39314 867 38998 39389 39391
subst 38996 39307 38999 39312 39392
subst 38996 38999 38928 39306 39393
refl 870
law 39395
subst 38995 869 38928 39394 39396
subst 38548 38929 38557 38994 39397
subst 38548 38557 874 38924 39398
gen 39399
gen 39400
gen 39401
gen 39402
mp 879 38545 39403
intro 39404
imp 846 37411
all 39406
imp 39407 89
all 39408
imp 39409 89
imp 219 39410
all 39411
spec 39411 1 4576
mp 107 39413 33269
intro 39414
imp 738 37411
all 39416
imp 39417 89
all 39418
imp 39419 89
imp 425 39420
imp 39411 39421
all 39422
imp 33036 857
all 39424
imp 39425 89
all 39426
imp 39427 89
imp 112 39428
ind 39411
s 26784
* 39431 1
* 310 0
s 39433
= 39432 39434
imp 39435 89
all 39436
imp 39437 89
imp 33036 39438
all 39439
spec 39426 0 4576
mp 39440 39441 33050
intro 39442
intro 39443
mp 39429 39430 39444
spec 36666 5 36667
mp 117 39446 36669
mp 425 39447 4576
mp 219 4576 39448
* 36163 17
s 39450
= 37421 39451
imp 39452 89
all 39453
imp 39454 89
imp 26057 39455
all 39456
imp 39457 89
all 39458
imp 39459 89
* 811 5
= 39461 37594
imp 39462 89
all 39463
imp 39464 89
imp 39465 89
all 39466
* 936 5
= 39468 37605
imp 39469 89
all 39470
imp 39471 89
imp 39472 89
all 39473
imp 39474 89
imp 1443 39475
imp 13189 39476
imp 36161 39477
imp 8299 39478
imp 26775 2982
imp 686 39480
all 39481
* 1099 5
s 37630
= 39483 39484
imp 39485 89
all 39486
imp 39487 89
imp 39488 89
all 39489
imp 39490 89
imp 425 39491
imp 26048 39492
imp 39482 39493
imp 8763 39494
all 39495
imp 799 2702
imp 686 39497
all 39498
* 1131 5
* 35517 1
s 39501
= 39500 39502
imp 39503 89
all 39504
imp 39505 89
imp 39506 89
all 39507
imp 39508 89
imp 425 39509
imp 474 39510
imp 39499 39511
imp 12464 39512
all 39513
all 39514
spec 827 127 4576
spec 39515 17 39516
spec 39496 17 39517
spec 39479 5 39518
mp 795 39519 4576
mp 806 39520 4576
mp 13185 39521 13223
mp 1152 39522 4576
* 37733 17
s 39524
= 37761 39525
imp 39526 89
all 39527
imp 39528 89
imp 32833 39529
all 39530
imp 39531 89
all 39532
imp 39533 89
= 7 577
imp 39535 89
all 39536
imp 39537 89
* 36419 1
* 36450 17
s 39540
= 39539 39541
imp 39542 89
all 39543
imp 39544 89
imp 39538 39545
all 39546
imp 39547 89
all 39548
imp 39549 89
* 142 39525
+ 39551 17
* 37733 39552
s 39553
= 37761 39554
imp 39555 89
all 39556
imp 39557 89
imp 32833 39558
all 39559
* 17 37594
+ 39561 1
spec 39548 39562 4576
* 1131 1
= 39564 5
imp 39565 89
all 39566
imp 39567 89
s 37833
* 37470 39569
* 127 39569
+ 39571 5
* 36163 39572
s 39573
= 1 39554
* 37733 1
s 39576
* 142 39577
+ 39578 1
* 37733 39579
s 39580
* 37735 39577
= 39581 39582
* 36450 1
s 39584
* 5 39585
+ 39586 1
* 36450 39587
s 39588
* 36450 5
s 39590
* 39591 39585
= 39589 39592
all 39593
spec 838 36163 4576
spec 39594 127 39595
spec 39583 5 39596
refl 39574
law 39598
subst 39575 39574 39570 39597 39599
imp 2256 89
* 37735 39525
= 37761 39602
imp 39603 89
all 39604
imp 39605 89
* 36450 350
s 39607
= 39564 39608
imp 39609 89
all 39610
imp 39611 89
* 39608 5
= 39564 39613
imp 39614 89
all 39615
imp 39616 89
imp 39612 39617
= 37686 17
imp 39619 89
all 39620
imp 39621 89
= 37686 69
imp 39623 89
all 39624
imp 39625 89
imp 39622 39626
all 39627
* 208 476
s 39629
spec 705 39630 4576
spec 39628 37470 39631
spec 39618 39569 39632
= 39539 39608
imp 39634 89
all 39635
imp 39636 89
imp 12197 39637
spec 39638 1 4576
spec 225 1 4576
spec 224 142 39640
spec 707 142 26058
mp 32833 39642 4576
mp 29906 39641 39643
mp 39601 39644 4576
mp 2501 39639 39645
mp 37765 39633 39646
mp 39606 4576 39647
intro 39648
* 36450 127
s 39650
* 39608 39651
= 39539 39652
imp 39653 89
all 39654
imp 39655 89
subst 258 1 142 4576 12611
* 577 324
s 39658
* 39659 1
= 39660 5
imp 39661 89
all 39662
imp 39663 89
* 39569 37470
= 1 39602
* 37735 1
* 1 37735
= 39667 39668
spec 66 37470 4576
spec 39669 39569 39670
refl 39570
law 39672
subst 39666 39570 39665 39671 39673
* 35487 1
= 39675 39525
imp 39676 89
all 39677
imp 39678 89
= 39660 39651
imp 39680 89
all 39681
imp 39682 89
* 39651 5
= 39660 39684
imp 39685 89
all 39686
imp 39687 89
imp 39683 39688
* 1847 503
s 39690
* 39691 1
= 39692 17
imp 39693 89
all 39694
imp 39695 89
= 39692 69
imp 39697 89
all 39698
imp 39699 89
imp 39696 39700
all 39701
spec 705 35458 4576
spec 39702 39569 39703
spec 39689 37470 39704
* 35458 17
= 39706 39569
spec 39677 17 4576
mp 39707 39708 4576
intro 39709
mp 39679 39705 39710
subst 39664 39665 39570 39674 39711
subst 39656 142 1 39657 39712
mp 39606 4576 39713
intro 39714
mp 39601 39649 39715
intro 39716
dne 39717
subst 39568 39570 39574 39600 39718
intro 39719
gen 39720
mp 39560 39563 39721
intro 39722
mp 39550 4576 39723
intro 39724
gen 39725
mp 39464 4576 39726
intro 39727
dne 39728
mp 39534 4576 39729
intro 39730
gen 39731
mp 39467 39523 39732
intro 39733
dne 39734
mp 39460 4576 39735
intro 39736
gen 39737
mp 39409 39449 39738
intro 39739
dne 39740
intro 39741
intro 39742
gen 39743
mp 39423 39445 39744
mp 39412 39415 39745
intro 39746
intro 39747
gen 39748
gen 39749
mp 866 39405 39750
intro 39751
* 17 34564
+ 39753 5
* 127 39754
s 39755
= 39756 1
* 17 17
* 5 39758
* 1 39759
+ 1916 10696
+ 39760 39761
+ 51 39762
s 784
* 39764 34564
= 1 39765
= 39765 1
+ 51 10696
+ 51 1916
* 39768 39769
+ 51 2620
* 39771 34598
= 39772 1
+ 39760 10696
+ 39769 39774
* 5 38550
+ 39776 2620
+ 34598 39777
= 39778 1
+ 1916 39774
+ 51 39780
+ 11421 39777
+ 51 39782
= 39783 673
+ 39776 1
+ 11421 39785
+ 39776 14723
= 39786 39787
+ 2615 8
+ 5 34602
= 39789 39790
all 39791
spec 34 1916 4576
spec 39792 39760 39793
spec 39788 10696 39794
refl 39781
law 39796
subst 39784 39780 39762 39795 39797
+ 34598 1
+ 51 14723
= 39799 39800
spec 6999 1916 7000
spec 39801 39774 39802
subst 39779 39781 39763 39798 39803
* 51 39769
* 10696 39769
+ 39805 39806
* 51 34598
* 2620 34598
+ 39808 39809
= 39810 1
+ 39769 39806
+ 34598 39809
= 39813 39799
= 39809 1
+ 10696 39760
spec 13411 39760 13412
* 10696 1916
+ 38832 39818
* 2620 51
* 2620 11421
+ 39820 39821
= 39822 1
+ 10696 39818
+ 2620 39821
= 39825 13409
= 39821 1
* 1 39758
* 5 39828
* 5 38549
* 17 39830
= 39831 1
* 64 39758
spec 20856 39758 20858
* 59 39758
* 69 38549
* 1 38549
= 39836 39837
refl 39835
law 39839
subst 39838 59 64 11511 39840
= 1 39836
spec 84 39758 20867
subst 39842 39835 39829 39843 39840
subst 39832 39835 39833 39841 39844
subst 39832 39833 39760 39834 39845
* 17 1916
* 5 39847
* 127 11421
* 17 39849
= 39850 70
= 39849 1
* 1916 17
spec 25903 17 25904
* 70 17
* 163 127
= 39856 1653
refl 39855
law 39858
subst 39857 70 1916 14733 39859
= 1 39856
spec 11397 17 25913
subst 39861 39855 39847 39862 39859
subst 39852 39855 39853 39860 39863
subst 39852 39853 39828 39854 39864
refl 39848
law 39866
subst 39851 39847 39828 39865 39867
spec 11394 1916 11400
subst 39827 39848 39829 39868 39869
subst 39827 39829 39760 39846 39870
refl 39824
law 39872
subst 39826 39818 39760 39871 39873
+ 1 39821
= 39822 39875
spec 53 10696 4576
refl 39819
law 39878
subst 39876 38832 10696 39877 39879
subst 39823 39824 39816 39874 39880
* 2620 673
+ 39820 11392
= 39882 39883
* 11418 8
+ 25895 11446
= 39885 39886
all 39887
spec 74 10696 4576
spec 39888 51 39889
spec 39884 1916 39890
subst 39815 39819 39816 39881 39891
subst 39815 39816 39774 39817 39892
refl 39812
law 39894
subst 39814 39806 39774 39893 39895
+ 1 39809
= 39810 39897
= 39808 1
* 51 1916
+ 19243 39900
* 51 11421
+ 19243 39902
= 39903 1
+ 51 39900
+ 51 39902
= 39906 673
spec 56 1916 4576
refl 39905
law 39909
subst 39907 39900 1916 39908 39910
+ 1 39902
= 39903 39912
refl 39901
law 39914
subst 39913 19243 51 19258 39915
subst 39904 39905 39769 39911 39916
spec 19265 1916 19271
subst 39899 39901 39769 39917 39918
refl 39807
law 39920
subst 39898 39805 39769 39919 39921
subst 39811 39812 39775 39896 39922
* 39771 1
+ 55 11392
= 39924 39925
spec 7067 10696 7068
spec 39926 39769 39927
subst 39773 39807 39775 39923 39928
subst 39773 39775 39763 39804 39929
* 39768 829
* 39771 34564
= 39932 39924
= 34564 1
+ 1916 51
+ 1 11421
= 14723 39936
spec 15 1916 4576
spec 39937 51 39938
s 1916
= 1 34601
= 34601 1
+ 1916 0
s 39943
= 34618 208
add0 1916
law 39946
refl 39944
law 39948
subst 39945 39943 1916 39947 39949
addS 1916 0
law 39951
subst 39942 39944 39940 39950 39952
refl 39935
law 39954
subst 39941 39935 39940 39953 39955
= 34564 208
refl 829
law 39958
subst 39957 70 1916 14733 39959
subst 39934 39940 39935 39956 39960
subst 39934 39935 39769 39939 39961
refl 39931
law 39963
subst 39933 829 39769 39962 39964
* 1 34564
= 39765 39966
= 39764 1
+ 10696 51
spec 13411 51 13412
s 10696
+ 2620 51
= 1 39972
= 39972 1
+ 10696 0
s 39975
s 21330
= 39977 208
add0 10696
law 39979
refl 39976
law 39981
subst 39978 39975 10696 39980 39982
addS 10696 0
law 39984
subst 39974 39976 39971 39983 39985
refl 39969
law 39987
subst 39973 39969 39971 39986 39988
= 39764 208
refl 834
law 39991
subst 39990 69 10696 11408 39992
subst 39968 39971 39969 39989 39993
subst 39968 39969 39768 39970 39994
refl 835
law 39996
subst 39967 834 39768 39995 39997
subst 39767 39931 39770 39965 39998
subst 39767 39770 39763 39930 39999
subst 39766 835 39763 40000 39997
+ 39762 51
+ 11421 2620
+ 39776 40003
+ 40004 51
= 40005 1
+ 51 39761
+ 39760 40007
+ 39776 673
+ 51 39785
= 40009 40010
* 17 38571
+ 40012 8
+ 40012 1
+ 5 40014
= 40013 40015
all 40016
spec 34 39760 4576
spec 40017 51 40018
spec 40011 39761 40019
+ 39761 51
+ 39760 40021
+ 40003 51
+ 39776 40023
= 40024 39785
= 40023 1
+ 1916 39768
+ 11421 673
= 40028 39800
spec 39792 51 39793
spec 40029 10696 40030
+ 1916 39969
+ 11421 39972
= 40033 14723
refl 40032
law 40035
subst 40034 39969 39768 39970 40036
+ 40003 1
+ 11421 13409
= 40038 40039
+ 2615 5
+ 40041 1
= 40042 39789
all 40043
spec 23 1916 4576
spec 40044 10696 40045
spec 40040 51 40046
subst 40026 40032 40027 40037 40047
subst 40026 40027 40007 40031 40048
refl 40022
law 40050
subst 40025 40021 40007 40049 40051
+ 40004 1
+ 39776 40038
= 40053 40054
+ 40012 5
+ 40056 1
= 40057 40013
all 40058
spec 23 39760 4576
spec 40059 39761 40060
spec 40055 51 40061
subst 40006 40022 40008 40052 40062
subst 40006 40008 39763 40020 40063
s 39762
= 1 40005
+ 39762 0
s 40067
+ 40004 0
s 40069
= 40070 208
add0 39762
law 40072
refl 40068
law 40074
subst 40071 40067 39762 40073 40075
addS 39762 0
law 40077
subst 40006 40068 40065 40076 40078
refl 40002
law 40080
subst 40066 40002 40065 40079 40081
= 39756 208
= 39755 1
* 1 10696
+ 40085 5
+ 1 40086
* 17 40087
+ 11389 17
+ 5 40089
* 127 40090
= 40091 1
* 17 40086
+ 70 40093
* 127 40089
+ 163 40095
= 40096 1
+ 1916 40093
+ 11421 40095
= 40099 14723
= 40095 1
* 17 40085
+ 40102 69
* 127 11389
+ 40104 784
= 40105 1
+ 39760 69
+ 39776 784
= 40108 39785
refl 40107
law 40110
subst 40109 69 10696 11408 40111
= 40105 13519
= 40104 1
* 17 10696
* 1 40115
* 5 39195
= 40117 59
= 39195 1
* 10696 17
spec 11394 17 11400
* 69 17
= 39201 1653
refl 40122
law 40124
subst 40123 69 10696 11408 40125
= 1 39201
spec 11426 17 11432
subst 40127 40122 40115 40128 40125
subst 40119 40122 40120 40126 40129
subst 40119 40120 39759 40121 40130
refl 40116
law 40132
subst 40118 40115 39759 40131 40133
* 1916 10696
spec 25903 10696 25904
* 70 10696
* 163 2620
= 40138 24965
refl 40137
law 40140
subst 40139 70 1916 14733 40141
= 1 40138
spec 11397 10696 25913
subst 40143 40137 40102 40144 40141
subst 40114 40137 40135 40142 40145
subst 40114 40135 40116 40136 40146
subst 40114 40116 39760 40134 40147
refl 40103
law 40149
subst 40113 40102 39760 40148 40150
subst 40106 40107 39774 40112 40151
+ 11389 1
* 127 40153
+ 40104 391
= 40154 40155
spec 13532 40085 13533
spec 40156 5 40157
subst 40101 40103 39774 40152 40158
refl 40098
law 40160
subst 40100 40093 39774 40159 40161
+ 1 40095
= 40096 40163
refl 40094
law 40165
subst 40164 70 1916 14733 40166
subst 40097 40098 39780 40162 40167
spec 13532 1 13533
spec 38013 40086 40169
subst 40092 40094 39780 40168 40170
subst 40092 39780 39762 39795 40171
= 39755 391
= 39754 1
+ 40086 1
+ 40089 5
= 40176 1
+ 40085 13
+ 11389 8
+ 5 40153
= 40179 40180
* 17 11418
+ 40182 8
+ 40182 1
+ 5 40184
= 40183 40185
all 40186
spec 34 40085 4576
spec 40187 1 40188
spec 40181 5 40189
+ 40085 8
+ 11389 18
= 40192 40153
refl 40191
law 40194
subst 40193 8 13 17318 40195
+ 40089 1
+ 11389 25
= 40197 40198
+ 40182 5
+ 40200 1
= 40201 40183
all 40202
spec 23 40085 4576
spec 40203 5 40204
spec 40199 1 40205
subst 40177 40191 40178 40196 40206
subst 40177 40178 40087 40190 40207
= 39754 13
= 39753 1
* 5 39769
* 17 34598
= 40212 1
+ 5 40085
spec 13541 40085 13542
* 5 1916
+ 14834 40216
+ 13510 11422
= 40218 1
+ 5 40216
+ 17 11422
= 40221 25
= 11422 1
* 64 17
spec 20856 17 20858
* 59 17
= 10693 1653
refl 40226
law 40228
subst 40227 59 64 11511 40229
= 1 10693
spec 84 17 20867
subst 40231 40226 40216 40232 40229
subst 40223 40226 40224 40230 40233
subst 40223 40224 40085 40225 40234
refl 40220
law 40236
subst 40222 40216 40085 40235 40237
+ 1 11422
= 40218 40239
refl 40217
law 40241
subst 40240 14834 5 31548 40242
subst 40219 40220 40214 40238 40243
spec 38029 1916 38030
subst 40213 40217 40214 40244 40245
subst 40213 40214 40086 40215 40246
= 39753 70
refl 830
law 40249
subst 40248 829 39769 39962 40250
subst 40210 40211 40086 40247 40251
refl 831
law 40253
subst 40209 830 40086 40252 40254
subst 40174 40175 40087 40208 40255
refl 832
law 40257
subst 40173 831 40087 40256 40258
subst 40084 40088 39762 40172 40259
refl 833
law 40261
subst 40083 832 39762 40260 40262
subst 39757 40065 40002 40082 40263
subst 39757 40002 39763 40064 40264
subst 39757 39763 835 40001 40265
gen 40266
gen 40267
gen 40268
mp 839 39752 40269
intro 40270
* 33986 5
* 35458 1
s 40273
= 40272 40274
imp 40275 89
all 40276
imp 40277 89
imp 40278 89
all 40279
imp 40280 89
= 58 350
imp 40282 89
all 40283
spec 36160 208 4576
spec 677 1 4576
mp 677 40285 40286
spec 22421 127 22426
+ 208 5
= 40289 17
spec 844 5 4576
+ 6 17
= 40292 1
+ 51 13
+ 183 5
= 1 40295
= 40295 1
+ 13505 5
= 40298 1
+ 51 18
= 40300 673
refl 6997
law 40302
subst 40301 8 13 17318 40303
+ 13505 1
= 40305 14614
spec 6999 5 7000
spec 40306 1 40307
subst 40299 6997 40294 40304 40308
= 40295 13
refl 7
law 40311
subst 40310 6 6995 13563 40312
subst 40297 6996 40294 40309 40313
subst 40296 7 40294 40314 40312
+ 673 5
spec 6999 1 7000
spec 6998 5 40317
= 40292 42
refl 40289
law 40320
subst 40319 208 673 33186 40321
subst 40293 40316 40294 40318 40322
subst 40293 40294 7 40315 40323
subst 40293 7 17 4576 40324
mp 40290 40291 40325
intro 40326
mp 846 40288 40327
mp 4657 40328 4576
mp 1443 40287 40329
* 36302 5
s 39675
= 40331 40332
imp 40333 89
all 40334
imp 40335 89
imp 40336 89
all 40337
imp 40338 89
* 33986 1
* 33985 33985
* 33985 40341
s 40342
= 40340 40343
imp 40344 89
all 40345
= 673 33985
imp 40347 89
all 40348
imp 40349 89
spec 782 807 4576
spec 23467 350 23468
mp 23457 40352 23470
mp 8763 40353 4576
mp 40350 40351 40354
* 351 324
s 40356
* 40357 5
s 39660
= 40358 40359
imp 40360 89
all 40361
imp 40362 89
imp 40363 89
all 40364
imp 40365 89
* 540 36301
* 15145 40367
+ 40368 5
* 36302 40369
= 40370 40332
imp 40371 89
all 40372
imp 40373 89
* 348 33985
* 9780 40375
+ 40376 1
spec 40364 40377 4576
* 33986 40377
* 35458 40376
s 40380
= 40379 40381
spec 40372 40376 4576
= 40370 1
* 33986 40376
+ 40385 40340
* 36302 40368
+ 40387 40331
= 40388 1
+ 40385 40343
* 36301 36301
* 36301 40391
s 40392
+ 40387 40393
= 40394 1
* 935 40376
s 40396
+ 40385 40397
* 19159 40368
s 40399
+ 40387 40400
= 40401 1
+ 33986 935
* 40403 40376
s 40404
+ 36302 19159
* 40406 40368
s 40407
* 1 40368
s 40409
= 40408 40410
= 1 35487
= 35487 1
+ 348 183
* 40414 476
s 40415
+ 540 348
* 40417 304
s 40418
= 40419 1
+ 33985 935
s 40421
= 1 40406
+ 36302 1
+ 36301 1
s 40425
= 40424 40426
spec 11 33985 4576
spec 40427 935 40428
refl 40403
law 40430
subst 40423 40403 40422 40429 40431
= 40419 208
* 40417 1
+ 986 739
= 40434 40435
+ 351 5
* 40437 1
+ 28999 59
= 40438 40439
all 40440
spec 80 348 4576
spec 40441 183 40442
spec 40436 476 40443
refl 40416
law 40445
subst 40433 40415 40421 40444 40446
subst 40420 40422 40403 40432 40447
s 19154
= 35487 40449
+ 348 17
s 40451
= 1 40417
addS 348 17
law 40454
refl 40414
law 40456
subst 40453 40414 40452 40455 40457
= 351 208
+ 540 127
= 1 40460
refl 40451
law 40462
subst 40461 40451 142 4576 40463
refl 540
law 40465
subst 40459 142 40451 40464 40466
subst 22319 40452 40414 40458 40467
refl 35458
law 40469
subst 40450 540 40414 40468 40470
subst 40413 40416 40403 40448 40471
subst 40412 35458 40403 40472 40470
refl 40405
law 40474
subst 40411 40403 35458 40473 40475
+ 40385 40396
s 40477
+ 40387 40399
s 40479
= 40480 208
= 1 40407
* 40406 1
* 36302 1
* 19159 1
+ 40484 40485
= 40483 40486
+ 40357 5
* 40488 1
* 40357 1
+ 40490 59
= 40489 40491
all 40492
spec 80 33986 4576
spec 40493 935 40494
spec 40487 40376 40495
refl 40404
law 40497
subst 40482 40404 40477 40496 40498
refl 40478
law 40500
subst 40481 40477 40404 40499 40501
addS 40385 40396
law 40503
subst 40402 40478 40405 40502 40504
subst 40402 40405 40381 40476 40505
+ 40387 208
= 40394 40507
= 1 40399
= 40399 1
* 183 9780
* 476 40375
* 40511 40512
* 304 40367
* 1 40514
= 40515 40392
* 348 15145
= 1 40517
= 40517 1
* 348 483
* 540 35140
= 40521 986
refl 40520
law 40523
subst 40522 483 476 4576 40524
+ 11389 11421
+ 10696 40526
+ 5 40527
= 1 40521
= 40521 1
+ 5 10696
* 14611 40531
* 14769 38552
= 40533 1
+ 40531 40526
+ 38552 1
+ 17 13409
= 40536 40537
spec 7229 10696 7230
spec 40538 40526 40539
* 51 40531
* 127 40531
+ 40541 40542
* 51 38552
* 142 38552
+ 40544 40545
= 40546 1
+ 40531 40542
+ 38552 40545
= 40549 40536
= 40545 1
+ 11421 11389
spec 34604 11389 34605
* 127 10696
+ 163 40554
* 142 2620
+ 161 40556
= 40557 1
+ 11421 40554
+ 2615 40556
= 40560 34602
= 40556 1
* 5 784
* 17 2492
= 40564 70
refl 40563
law 40566
subst 40565 784 2620 11454 40567
* 11421 17
spec 25025 17 25026
* 163 17
* 161 127
= 40572 1653
refl 40571
law 40574
subst 40573 163 11421 11442 40575
= 1 40572
spec 31108 17 31109
subst 40577 40571 40554 40578 40575
subst 40562 40571 40569 40576 40579
subst 40562 40569 40563 40570 40580
subst 40562 40563 11389 40568 40581
refl 40559
law 40583
subst 40561 40554 11389 40582 40584
+ 1 40556
= 40557 40586
refl 40555
law 40588
subst 40587 163 11421 11442 40589
subst 40558 40559 40552 40585 40590
* 142 25
+ 161 1391
= 40592 40593
* 350 8
+ 2397 1834
= 40595 40596
all 40597
spec 74 127 4576
spec 40598 5 40599
spec 40594 10696 40600
subst 40551 40555 40552 40591 40601
subst 40551 40552 40526 40553 40602
refl 40548
law 40604
subst 40550 40542 40526 40603 40605
+ 1 40545
= 40546 40607
= 40544 1
* 51 10696
+ 289 40610
+ 22777 39272
= 40612 1
+ 5 40610
+ 17 39272
= 40615 25
spec 56 10696 4576
refl 40614
law 40618
subst 40616 40610 10696 40617 40619
+ 1 39272
= 40612 40621
refl 40611
law 40623
subst 40622 289 5 34752 40624
subst 40613 40614 40531 40620 40625
spec 39292 10696 39293
subst 40609 40611 40531 40626 40627
refl 40543
law 40629
subst 40608 40541 40531 40628 40630
subst 40547 40548 40535 40606 40631
spec 34759 40531 34760
subst 40534 40543 40535 40632 40633
subst 40534 40535 40528 40540 40634
* 14611 483
* 14769 35140
= 40637 34757
= 35140 1
* 13505 5
* 14611 17
= 40641 1
+ 289 69
+ 22777 784
= 40644 1
+ 5 69
+ 17 784
= 40647 25
refl 40646
law 40649
subst 40648 69 10696 11408 40650
= 40644 13519
refl 40643
law 40653
subst 40652 289 5 34752 40654
subst 40645 40646 40531 40651 40655
spec 19280 5 19281
subst 40642 40643 40531 40656 40657
= 35140 1916
refl 483
law 40660
subst 40659 183 13505 19326 40661
subst 40639 40640 40531 40658 40662
refl 40636
law 40664
subst 40638 483 40531 40663 40665
* 1 35140
= 40521 40667
subst 40668 348 14611 34776 40524
subst 40530 40636 40532 40666 40669
subst 40530 40532 40528 40635 40670
subst 40529 40520 40528 40671 40524
* 13505 34735
+ 17 2615
* 14611 40674
= 40675 1
+ 10696 11389
+ 34735 40677
+ 2620 40182
+ 40674 40679
= 40680 1
+ 11421 40677
+ 5 40682
+ 2615 40679
+ 17 40684
= 40685 25
= 40684 1
+ 10696 40552
+ 2615 40182
+ 2620 40689
= 40690 13409
refl 40688
law 40692
subst 40691 40552 40526 40553 40693
+ 2615 13409
+ 2620 34602
= 40695 40696
+ 1311 8
+ 1311 1
+ 5 40699
= 40698 40700
all 40701
spec 34 11421 4576
spec 40702 10696 40703
spec 40697 11389 40704
subst 40687 40688 40527 40694 40705
refl 40683
law 40707
subst 40686 40682 40527 40706 40708
+ 40674 1
+ 17 34602
= 40710 40711
spec 7229 11421 7230
spec 40712 40677 40713
subst 40681 40683 40528 40709 40714
* 51 34735
* 17 34735
+ 40716 40717
* 51 40674
* 127 40674
+ 40719 40720
= 40721 1
+ 34735 40717
+ 40674 40720
= 40724 40710
= 40720 1
+ 69 11422
+ 784 11423
= 40728 1
+ 10696 11422
+ 2620 11423
= 40731 13409
refl 40730
law 40733
subst 40732 11422 11389 11436 40734
+ 1 11423
= 40728 40736
refl 40727
law 40738
subst 40737 69 10696 11408 40739
subst 40729 40730 40677 40735 40740
* 127 25
+ 784 391
= 40742 40743
spec 13532 5 13533
spec 40744 11421 40745
subst 40726 40727 40677 40741 40746
refl 40723
law 40748
subst 40725 40717 40677 40747 40749
+ 1 40720
= 40721 40751
= 40719 1
+ 289 39902
* 51 2615
+ 22777 40755
= 40756 1
+ 5 39902
+ 17 40755
= 40759 25
spec 56 11421 4576
refl 40758
law 40762
subst 40760 39902 11421 40761 40763
+ 1 40755
= 40756 40765
refl 40754
law 40767
subst 40766 289 5 34752 40768
subst 40757 40758 34735 40764 40769
spec 39292 11421 39293
subst 40753 40754 34735 40770 40771
refl 40718
law 40773
subst 40752 40716 34735 40772 40774
subst 40722 40723 40678 40750 40775
spec 19280 34735 19281
subst 40676 40718 40678 40776 40777
subst 40676 40678 40528 40715 40778
* 13505 9780
* 14611 15145
= 40781 19278
refl 40780
law 40783
subst 40782 9780 34735 34780 40784
* 1 15145
= 40517 40786
refl 40511
law 40788
subst 40787 183 13505 19326 40789
subst 40519 40780 40673 40785 40790
subst 40519 40673 40528 40779 40791
subst 40519 40528 40520 40672 40792
subst 40519 40520 33985 40525 40793
subst 40518 40511 33985 40794 40789
* 36301 1
= 40796 40392
= 1 40514
= 40514 1
* 476 348
* 40800 33985
* 304 540
* 40802 36301
* 1 36301
= 40803 40804
spec 22280 348 22281
refl 40801
law 40807
subst 40805 40800 33985 40806 40808
= 1 40803
* 40802 1
* 304 986
= 40811 40812
spec 27451 348 27452
spec 40813 33985 40814
subst 40810 40801 40512 40815 40808
subst 40799 40801 40341 40809 40816
refl 40512
law 40818
subst 40798 40512 40341 40817 40819
refl 40342
law 40821
subst 40797 40341 40512 40820 40822
subst 40516 33985 40511 40795 40823
* 15145 1
* 19159 40825
* 40517 2757
= 40826 40827
* 35442 59
* 983 5038
= 40829 40830
all 40831
* 15163 59
* 352 70
= 40833 40834
all 40835
all 40836
spec 790 183 4576
spec 40837 476 40838
spec 40832 9780 40839
spec 40828 40375 40840
subst 40510 40513 40342 40824 40841
refl 40396
law 40843
subst 40509 40396 40342 40842 40844
refl 40390
law 40846
subst 40508 40342 40396 40845 40847
subst 40395 40398 40381 40506 40848
+ 40387 1
= 40388 40850
refl 40386
law 40852
subst 40851 40340 40343 4576 40853
subst 40389 40390 40381 40849 40854
+ 40368 1
* 36302 40856
+ 40387 40484
= 40857 40858
* 40357 8
+ 40358 40490
= 40860 40861
all 40862
spec 74 33986 4576
spec 40863 40376 40864
spec 40859 1 40865
subst 40384 40386 40381 40855 40866
mp 40382 40383 40867
intro 40868
mp 40374 40378 40869
intro 40870
mp 40366 4576 40871
intro 40872
gen 40873
mp 40346 40355 40874
intro 40875
dne 40876
mp 40339 4576 40877
intro 40878
gen 40879
mp 40284 40330 40880
intro 40881
dne 40882
mp 40281 4576 40883
intro 40884
gen 40885
mp 424 4576 40886
intro 40887
dne 40888
intro 40889
intro 40890
intro 40891
intro 40892
gen 40893
gen 40894
gen 40895
gen 40896
mp 828 40271 40897
intro 40898
* 2492 69
= 40900 1
* 127 83
* 127 69
* 142 40903
= 40904 1
* 127 20855
* 161 163
= 1 40907
spec 31108 70 31109
refl 786
law 40910
subst 40908 786 40906 40909 40911
= 40904 1391
= 40903 1
= 1 11437
= 11437 1
= 11437 70
refl 20855
law 40918
subst 40917 70 1916 14733 40919
subst 40916 40216 40085 40235 40920
subst 40915 20855 40085 40921 40919
* 17 64
= 40554 1
= 40563 59
refl 2853
law 40926
subst 40925 69 10696 11408 40927
* 1916 5
spec 25903 5 25904
* 70 5
= 40571 1916
refl 40931
law 40933
subst 40932 70 1916 14733 40934
= 1 40571
spec 11397 5 25913
subst 40936 40931 40923 40937 40934
subst 40924 40931 40929 40935 40938
subst 40924 40929 2853 40930 40939
subst 40924 2853 40085 40928 40940
= 40903 391
refl 83
law 40943
subst 40942 59 64 11511 40944
subst 40914 40923 40085 40941 40945
subst 40914 40085 20855 40922 40946
refl 40902
law 40948
subst 40913 83 20855 40947 40949
subst 40905 40906 786 40912 40950
spec 39209 59 39210
subst 40901 40902 786 40951 40952
gen 40953
gen 40954
gen 40955
gen 40956
mp 791 40899 40957
intro 40958
* 17 39758
s 40960
= 2215 40961
imp 40962 89
all 40963
imp 40964 89
s 59
* 6 40966
= 40967 777
spec 40963 40966 4576
s 64
* 208 40970
* 1 1
* 1 40972
s 40973
= 40971 40974
* 6 5
s 40976
* 21151 40977
= 40978 1
+ 40972 40973
+ 40972 40980
+ 40972 40981
+ 1 40982
+ 1 40983
+ 1 40984
+ 51 40985
+ 51 40986
* 208 208
* 208 40988
s 40989
* 6 6
* 6 40991
s 40992
= 1 40993
= 40993 1
+ 40986 51
+ 775 776
+ 775 40997
+ 775 40998
+ 5 40999
+ 5 41000
+ 5 41001
+ 51 41002
+ 41003 51
= 41004 1
+ 40985 51
+ 51 41006
+ 41002 51
+ 51 41008
= 41009 673
= 41008 1
+ 51 40984
+ 1 41012
spec 17271 40984 17273
+ 40984 51
+ 1 41015
+ 41001 51
+ 5 41017
= 41018 8
= 41017 1
+ 51 40983
+ 1 41021
spec 17271 40983 17273
+ 40983 51
+ 1 41024
+ 41000 51
+ 5 41026
= 41027 8
= 41026 1
+ 51 40982
+ 1 41030
spec 17271 40982 17273
+ 40982 51
+ 1 41033
+ 40999 51
+ 5 41035
= 41036 8
= 41035 1
+ 51 40981
+ 40972 41039
+ 775 673
+ 775 1
+ 51 41042
= 41041 41043
+ 39758 8
+ 39758 1
+ 5 41046
= 41045 41047
all 41048
spec 34 40972 4576
spec 41049 51 41050
spec 41044 40981 41051
+ 40981 51
+ 40972 41053
+ 40998 51
+ 775 41055
= 41056 41042
= 41055 1
+ 51 40980
+ 40972 41059
spec 41044 40980 41051
+ 40980 51
+ 40972 41062
+ 40997 51
+ 775 41064
= 41065 41042
= 41064 1
+ 51 40973
+ 40972 41068
spec 41044 40973 41051
+ 40973 51
+ 40972 41071
+ 776 51
+ 775 41073
= 41074 41042
+ 776 1
+ 1 776
= 41076 41077
spec 15 40973 4576
spec 41078 51 41079
refl 41072
law 41081
subst 41075 41071 41068 41080 41082
+ 40997 1
+ 775 41076
= 41084 41085
+ 39758 5
+ 41087 1
= 41088 41045
all 41089
spec 23 40972 4576
spec 41090 40973 41091
spec 41086 51 41092
subst 41067 41072 41069 41083 41093
subst 41067 41069 41059 41070 41094
refl 41063
law 41096
subst 41066 41062 41059 41095 41097
+ 40998 1
+ 775 41084
= 41099 41100
spec 41090 40980 41091
spec 41101 51 41102
subst 41058 41063 41060 41098 41103
subst 41058 41060 41039 41061 41104
refl 41054
law 41106
subst 41057 41053 41039 41105 41107
+ 40999 1
+ 775 41099
= 41109 41110
spec 41090 40981 41091
spec 41111 51 41112
subst 41038 41054 41040 41108 41113
subst 41038 41040 41030 41052 41114
refl 41034
law 41116
subst 41037 41033 41030 41115 41117
+ 41000 1
+ 5 41109
= 41119 41120
spec 22 40982 17286
spec 41121 51 41122
subst 41029 41034 41031 41118 41123
subst 41029 41031 41021 41032 41124
refl 41025
law 41126
subst 41028 41024 41021 41125 41127
+ 41001 1
+ 5 41119
= 41129 41130
spec 22 40983 17286
spec 41131 51 41132
subst 41020 41025 41022 41128 41133
subst 41020 41022 41012 41023 41134
refl 41016
law 41136
subst 41019 41015 41012 41135 41137
+ 41002 1
+ 5 41129
= 41139 41140
spec 22 40984 17286
spec 41141 51 41142
subst 41011 41016 41013 41138 41143
subst 41011 41013 40986 41014 41144
refl 41007
law 41146
subst 41010 41006 40986 41145 41147
+ 41003 1
+ 51 41139
= 41149 41150
spec 6999 40985 7000
spec 41151 51 41152
subst 41005 41007 40987 41148 41153
s 40986
= 1 41004
+ 40986 0
s 41157
+ 41003 0
s 41159
= 41160 208
add0 40986
law 41162
refl 41158
law 41164
subst 41161 41157 40986 41163 41165
addS 40986 0
law 41167
subst 41005 41158 41155 41166 41168
refl 40996
law 41170
subst 41156 40996 41155 41169 41171
= 40993 208
= 40992 1
+ 1 40972
+ 1 41175
+ 51 41176
* 673 41177
+ 5 775
+ 5 41179
+ 51 41180
* 6995 41181
= 41182 1
+ 1 40981
+ 41177 41184
+ 5 40998
+ 41181 41186
= 41187 1
+ 41176 41184
+ 51 41189
+ 41180 41186
+ 51 41191
= 41192 673
= 41191 1
+ 41175 41184
+ 1 41195
+ 41179 41186
+ 5 41197
= 41198 8
= 41197 1
+ 40972 41184
+ 1 41201
+ 775 41186
+ 5 41203
= 41204 8
+ 775 8
+ 5 41042
= 41206 41207
spec 41049 1 41050
spec 41208 40981 41209
refl 41202
law 41211
subst 41205 41201 40983 41210 41212
+ 41179 1
= 41214 41207
spec 22 40972 17286
spec 41215 41184 41216
subst 41200 41202 40984 41213 41217
refl 41196
law 41219
subst 41199 41195 40984 41218 41220
+ 41180 1
+ 5 41214
= 41222 41223
spec 22 41175 17286
spec 41224 41184 41225
subst 41194 41196 40985 41221 41226
refl 41190
law 41228
subst 41193 41189 40985 41227 41229
+ 41181 1
+ 51 41222
= 41231 41232
spec 6999 41176 7000
spec 41233 41184 41234
subst 41188 41190 40986 41230 41235
* 51 41177
* 1 41177
+ 41237 41238
* 51 41181
* 5 41181
+ 41240 41241
= 41242 1
+ 41177 41238
+ 41181 41241
= 41245 41231
= 41241 1
* 1 41176
+ 52 41248
* 5 41180
+ 14834 41250
= 41251 1
+ 1 41248
+ 5 41250
= 41254 8
= 41250 1
* 1 41175
+ 40972 41257
* 5 41179
+ 775 41259
= 41260 41042
* 5 8
+ 775 59
= 41262 41263
spec 73 1 14844
spec 41264 40972 41265
refl 41258
law 41267
subst 41261 41257 40980 41266 41268
spec 41264 41175 41265
subst 41256 41258 40981 41269 41270
refl 41253
law 41272
subst 41255 41248 40981 41271 41273
+ 1 41250
= 41251 41275
refl 41249
law 41277
subst 41276 52 1 14852 41278
subst 41252 41253 41184 41274 41279
spec 14859 41176 14860
subst 41247 41249 41184 41280 41281
refl 41244
law 41283
subst 41246 41238 41184 41282 41284
+ 1 41241
= 41242 41286
= 41240 1
* 51 41176
+ 19243 41289
* 51 41180
+ 19243 41291
= 41292 1
+ 51 41289
+ 51 41291
= 41295 673
= 41291 1
* 51 41175
+ 55 41298
* 51 41179
+ 289 41300
= 41301 1
+ 1 41298
+ 5 41300
= 41304 8
= 41300 1
* 51 40972
+ 55 41307
* 51 775
+ 289 41309
= 41310 1
+ 1 41307
+ 5 41309
= 41313 8
spec 56 40972 4576
refl 41312
law 41316
subst 41314 41307 40972 41315 41317
+ 1 41309
= 41310 41319
refl 41308
law 41321
subst 41320 55 1 14754 41322
subst 41311 41312 41175 41318 41323
spec 19269 1 19270
spec 19268 40972 41325
subst 41306 41308 41175 41324 41326
refl 41303
law 41328
subst 41305 41298 41175 41327 41329
+ 1 41300
= 41301 41331
refl 41299
law 41333
subst 41332 55 1 14754 41334
subst 41302 41303 41176 41330 41335
spec 19268 41175 41325
subst 41297 41299 41176 41336 41337
refl 41294
law 41339
subst 41296 41289 41176 41338 41340
+ 1 41291
= 41292 41342
refl 41290
law 41344
subst 41343 19243 51 19258 41345
subst 41293 41294 41177 41341 41346
spec 19265 41176 19271
subst 41288 41290 41177 41347 41348
refl 41239
law 41350
subst 41287 41237 41177 41349 41351
subst 41243 41244 41185 41285 41352
spec 7067 1 7068
spec 7066 41177 41354
subst 41183 41239 41185 41353 41355
subst 41183 41185 40986 41236 41356
* 673 40988
* 6995 40991
= 41359 7064
= 40991 1
* 673 673
* 6995 6995
= 41363 1
+ 673 41175
spec 6998 41175 40317
* 1 673
+ 19263 41367
* 51 6995
* 5 6995
+ 41369 41370
= 41371 1
+ 673 41367
+ 6995 41370
= 41374 6996
= 41370 1
+ 52 40972
+ 14834 775
+ 1 775
= 41378 41379
refl 41377
law 41381
subst 41380 52 1 14852 41382
spec 14859 1 14860
subst 41376 41377 41175 41383 41384
refl 41373
law 41386
subst 41375 41367 41175 41385 41387
+ 1 41370
= 41371 41389
= 41369 1
+ 19243 289
= 41392 1
+ 51 55
+ 51 289
= 41395 673
refl 41394
law 41397
subst 41396 55 1 14754 41398
+ 1 289
= 41392 41400
refl 19264
law 41402
subst 41401 19243 51 19258 41403
subst 41393 41394 673 41399 41404
spec 19265 1 19271
subst 41391 19264 673 41405 41406
refl 41368
law 41408
subst 41390 19263 673 41407 41409
subst 41372 41373 41365 41388 41410
spec 7066 673 41354
subst 41364 41368 41365 41411 41412
subst 41364 41365 41177 41366 41413
* 673 208
* 6995 6
= 41416 7064
refl 41415
law 41418
subst 41417 208 673 33186 41419
* 1 6
= 40991 41421
refl 40988
law 41423
subst 41422 208 673 33186 41424
subst 41361 41415 41362 41420 41425
subst 41361 41362 41177 41414 41426
refl 41358
law 41428
subst 41360 40988 41177 41427 41429
* 1 40991
= 40992 41431
refl 40989
law 41433
subst 41432 208 673 33186 41434
subst 41174 41358 41178 41430 41435
subst 41174 41178 40986 41357 41436
refl 40990
law 41438
subst 41173 40989 40986 41437 41439
subst 40995 41155 40996 41172 41440
subst 40995 40996 40987 41154 41441
subst 40994 40990 40987 41442 41439
+ 51 41175
* 6993 41444
+ 51 6995
+ 51 41179
* 41446 41447
= 41448 1
+ 1 41184
+ 51 41450
+ 41444 41451
+ 5 41186
+ 51 41453
+ 41447 41454
= 41455 1
+ 41175 41451
+ 51 41457
+ 41179 41454
+ 51 41459
= 41460 673
= 41459 1
+ 40972 41451
+ 1 41463
+ 775 41454
+ 5 41465
= 41466 8
= 41465 1
+ 40972 41450
+ 51 41469
+ 775 41453
+ 51 41471
= 41472 673
= 41471 1
spec 41208 41184 41209
subst 41474 41202 40984 41213 41475
refl 41470
law 41477
subst 41473 41469 40984 41476 41478
spec 41044 41450 41051
subst 41468 41470 41012 41479 41480
refl 41464
law 41482
subst 41467 41463 41012 41481 41483
spec 41215 41451 41216
subst 41462 41464 41013 41484 41485
subst 41462 41013 40986 41014 41486
refl 41458
law 41488
subst 41461 41457 40986 41487 41489
+ 41447 1
+ 51 41214
= 41491 41492
spec 6999 41175 7000
spec 41493 41451 41494
subst 41456 41458 40987 41490 41495
* 51 41444
* 673 41444
+ 41497 41498
* 51 41447
* 6995 41447
+ 41500 41501
= 41502 1
+ 41444 41498
+ 41447 41501
= 41505 41491
= 41501 1
+ 1 40980
+ 41444 41508
+ 5 40997
+ 41447 41510
= 41511 1
+ 41175 41508
+ 51 41513
+ 41179 41510
+ 51 41515
= 41516 673
= 41515 1
+ 40972 41508
+ 1 41519
+ 775 41510
+ 5 41521
= 41522 8
spec 41208 40980 41209
refl 41520
law 41525
subst 41523 41519 41184 41524 41526
spec 41215 41508 41216
subst 41518 41520 41450 41527 41528
refl 41514
law 41530
subst 41517 41513 41450 41529 41531
spec 41493 41508 41494
subst 41512 41514 41451 41532 41533
* 1 41444
+ 41497 41535
* 5 41447
+ 41500 41537
= 41538 1
+ 41444 41535
+ 41447 41537
= 41541 41491
= 41537 1
+ 52 41257
+ 14834 41259
= 41545 1
+ 1 41257
+ 5 41259
= 41548 8
refl 41547
law 41550
subst 41549 41257 40980 41266 41551
+ 1 41259
= 41545 41553
refl 41544
law 41555
subst 41554 52 1 14852 41556
subst 41546 41547 41508 41552 41557
spec 14859 41175 14860
subst 41543 41544 41508 41558 41559
refl 41540
law 41561
subst 41542 41535 41508 41560 41562
+ 1 41537
= 41538 41564
= 41500 1
+ 19243 41298
+ 19243 41300
= 41568 1
+ 51 41298
+ 51 41300
= 41571 673
refl 41570
law 41573
subst 41572 41298 41175 41327 41574
= 41568 41331
refl 41567
law 41577
subst 41576 19243 51 19258 41578
subst 41569 41570 41444 41575 41579
spec 19265 41175 19271
subst 41566 41567 41444 41580 41581
refl 41536
law 41583
subst 41565 41497 41444 41582 41584
subst 41539 41540 41509 41563 41585
spec 7066 41444 41354
subst 41507 41536 41509 41586 41587
subst 41507 41509 41451 41534 41588
refl 41504
law 41590
subst 41506 41498 41451 41589 41591
+ 1 41501
= 41502 41593
refl 41499
law 41595
subst 41594 41497 41444 41582 41596
subst 41503 41504 41452 41592 41597
* 41446 1
+ 55 7064
= 41599 41600
spec 7067 673 7068
spec 41601 41444 41602
subst 41449 41499 41452 41598 41603
subst 41449 41452 40987 41496 41604
* 208 1
s 41606
* 6993 41607
* 41446 40977
= 41609 41599
= 40977 1
+ 41175 51
+ 41179 51
= 41613 1
+ 51 40972
+ 1 41615
spec 17271 40972 17273
+ 40972 51
+ 1 41618
+ 775 51
+ 5 41620
= 41621 8
= 41042 41379
spec 15 40972 4576
spec 41623 51 41624
refl 41619
law 41626
subst 41622 41618 41615 41625 41627
spec 41215 51 41216
subst 41614 41619 41616 41628 41629
subst 41614 41616 41444 41617 41630
s 41175
= 1 41613
+ 41175 0
s 41634
+ 41179 0
s 41636
= 41637 208
add0 41175
law 41639
refl 41635
law 41641
subst 41638 41634 41175 41640 41642
addS 41175 0
law 41644
subst 41614 41635 41632 41643 41645
refl 41612
law 41647
subst 41633 41612 41632 41646 41648
= 40977 208
= 40976 1
* 673 1
* 6995 5
= 41653 1
+ 55 40972
+ 289 775
= 41656 41379
refl 41655
law 41658
subst 41657 55 1 14754 41659
spec 7066 1 41354
subst 41654 41655 41175 41660 41661
= 40976 64
refl 41606
law 41664
subst 41663 208 673 33186 41665
subst 41651 41652 41175 41662 41666
refl 41607
law 41668
subst 41650 41606 41175 41667 41669
subst 41611 41632 41612 41649 41670
subst 41611 41612 41444 41631 41671
refl 41608
law 41673
subst 41610 41607 41444 41672 41674
* 1 40977
= 40978 41676
s 208
= 21151 1
+ 673 51
+ 6995 51
= 41681 1
+ 51 3611
+ 51 13540
= 41684 673
refl 41683
law 41686
subst 41685 3611 673 33165 41687
spec 6998 51 40317
subst 41682 41683 6993 41688 41689
s 673
= 1 41681
+ 673 0
s 41693
+ 6995 0
s 41695
= 41696 208
add0 673
law 41698
refl 41694
law 41700
subst 41697 41693 673 41699 41701
addS 673 0
law 41703
subst 41682 41694 41691 41702 41704
refl 41680
law 41706
subst 41692 41680 41691 41705 41707
= 21151 208
refl 41678
law 41710
subst 41709 208 673 33186 41711
subst 41679 41691 41680 41708 41712
subst 41679 41680 6993 41690 41713
* 41678 41607
refl 41715
law 41716
subst 41677 41678 6993 41714 41717
subst 40979 41608 41445 41675 41718
subst 40979 41445 40987 41605 41719
subst 40979 40987 40990 41443 41720
subst 40975 208 5 32802 41721
mp 40968 40969 41722
intro 41723
mp 40965 4576 41724
intro 41725
gen 41726
mp 211 32795 41727
intro 41728
dne 41729
intro 41730
gen 41731
mp 783 40959 41732
intro 41733
spec 213 1 4576
mp 207 41735 22470
intro 41736
gen 41737
mp 774 41734 41738
intro 41739
imp 761 89
all 41741
= 36687 17
imp 41743 89
all 41744
imp 41745 89
imp 41746 89
imp 1031 41747
imp 41748 89
imp 41749 89
all 41750
imp 41751 89
* 208 5
spec 751 41753 4576
spec 41752 17 41754
imp 1039 89
all 41756
imp 41757 89
spec 41756 1 4576
imp 36694 1039
* 808 1
+ 41761 5
= 41762 476
imp 41763 89
all 41764
imp 41765 89
imp 41766 89
imp 33721 41767
imp 41768 89
imp 41769 33730
all 41770
= 754 304
imp 41772 89
all 41773
imp 41774 89
imp 41775 89
imp 314 41776
imp 41777 89
= 304 316
imp 41779 89
all 41780
imp 41781 89
imp 41782 89
imp 314 41783
imp 41784 89
imp 41778 41785
all 41786
all 41787
spec 765 127 4576
spec 41788 17 41789
spec 41771 5 41790
spec 41760 1 41791
mp 761 41792 4576
mp 323 41759 41793
intro 41794
mp 41758 4576 41795
intro 41796
gen 41797
mp 41742 41755 41798
intro 41799
dne 41800
gen 41801
gen 41802
gen 41803
mp 772 41740 41804
intro 41805
mp 760 4576 36833
intro 41807
dne 41808
mp 314 4576 41809
mp 758 4576 4576
intro 41811
intro 41812
mp 760 4576 41813
intro 41814
dne 41815
spec 887 1 4576
= 1 36846
subst 41818 754 142 4576 36854
subst 12016 754 316 36855 41819
mp 317 41817 41820
intro 41821
mp 889 4576 41822
intro 41823
gen 41824
mp 757 41816 41825
intro 41826
dne 41827
mp 320 41810 41828
intro 41829
intro 41830
gen 41831
gen 41832
gen 41833
gen 41834
mp 766 41806 41835
intro 41836
= 740 183
imp 41838 89
all 41839
imp 41840 89
imp 41841 89
imp 738 41842
imp 41843 89
imp 41844 89
all 41845
imp 41846 89
imp 750 41847
all 41848
= 32807 0
imp 41850 89
all 41851
imp 41852 89
imp 41853 89
imp 32806 41854
imp 41855 89
imp 41856 89
all 41857
imp 41858 89
ind 750
+ 58 0
= 41861 0
imp 41862 89
all 41863
imp 41864 89
imp 41865 89
imp 677 41866
imp 41867 89
spec 41857 0 4576
mp 677 4576 40286
* 208 0
+ 41871 0
= 41872 0
spec 41863 0 4576
* 6 0
+ 41875 0
= 41876 1
mul0 208
law 41878
add0 41871
law 41880
subst 41877 41871 0 41879 41881
mp 41873 41874 41882
intro 41883
mp 41865 41870 41884
intro 41885
mp 41868 41869 41886
intro 41887
mp 41859 41860 41888
+ 986 5
= 41890 348
imp 41891 89
all 41892
imp 41893 89
imp 41894 89
imp 26057 41895
imp 41896 89
imp 41897 89
all 41898
imp 41899 89
mp 744 4576 4576
intro 41901
intro 41902
mp 746 4576 41903
intro 41904
dne 41905
+ 28999 5
= 41907 540
imp 41908 89
all 41909
imp 41910 89
imp 41911 89
imp 32833 41912
imp 41913 89
imp 41914 89
all 41915
imp 41916 89
= 6 348
imp 41918 89
= 33929 540
imp 41920 89
all 41921
imp 41922 89
+ 986 183
= 41924 348
imp 41925 89
all 41926
imp 41927 89
imp 41928 89
imp 41923 41929
imp 41930 89
spec 41915 6 4576
imp 13539 89
= 33934 5
imp 41934 89
all 41935
imp 41936 89
imp 41933 41937
imp 12996 41938
spec 225 6 4576
spec 41939 348 41940
mp 36067 41941 4576
mp 41919 41942 4576
mp 41923 4576 41943
+ 739 6
= 41945 183
spec 41926 1 4576
+ 983 183
= 41948 1
s 740
s 36876
= 41951 208
refl 41950
law 41953
subst 41952 740 17 4576 41954
addS 739 5
law 41956
subst 41949 41950 183 41955 41957
mp 41946 41947 41958
intro 41959
mp 41928 41944 41960
intro 41961
mp 41931 41932 41962
intro 41963
mp 41917 4576 41964
intro 41965
+ 986 0
= 41967 348
imp 41968 89
all 41969
imp 41970 89
imp 41971 89
imp 23461 41972
imp 41973 89
spec 41915 0 4576
spec 677 127 4576
mp 23461 4576 41976
* 348 208
+ 41978 0
= 41979 183
spec 41969 208 4576
+ 37291 0
= 41982 1
+ 739 348
= 37137 1
+ 64 1
+ 64 183
= 41986 41987
= 1 540
= 1 183
refl 6
law 41991
subst 41990 6 348 4576 41992
subst 41989 348 6 41993 13424
+ 58 6
refl 41995
law 41996
subst 41988 6 348 41994 41997
subst 41985 41945 183 41958 41998
mulS 348 1
law 42000
add0 41978
law 42002
subst 41983 41978 41984 42001 42003
subst 41983 41984 183 41999 42004
mp 41980 41981 42005
intro 42006
mp 41971 41977 42007
intro 42008
mp 41974 41975 42009
intro 42010
mp 41917 4576 42011
intro 42012
mp 41919 41966 42013
intro 42014
dne 42015
mp 41917 4576 42016
intro 42017
gen 42018
mp 743 41906 42019
intro 42020
dne 42021
intro 42022
mp 746 4576 37029
intro 42024
dne 42025
mp 738 42023 42026
mp 41900 4576 42027
intro 42028
gen 42029
mp 749 4576 42030
intro 42031
dne 42032
intro 42033
gen 42034
mp 41849 41889 42035
gen 42036
mp 752 41837 42037
intro 42038
= 8 348
imp 42040 89
all 42041
imp 42042 89
imp 42043 255
imp 686 42044
all 42045
imp 42046 724
imp 42047 89
imp 42048 89
imp 686 42049
imp 42050 89
imp 42051 89
all 42052
imp 42053 89
imp 732 42054
all 42055
imp 1423 255
imp 686 42057
all 42058
imp 42059 215
imp 42060 89
imp 42061 89
imp 686 42062
imp 42063 89
imp 42064 89
all 42065
imp 42066 89
ind 732
= 59 183
imp 42069 89
all 42070
imp 42071 89
imp 1423 42072
imp 686 42073
all 42074
imp 117 89
imp 42075 42076
imp 42077 89
imp 42078 89
imp 677 42079
imp 42080 89
spec 42065 208 4576
= 673 0
imp 42083 89
all 42084
imp 42085 89
spec 196 0 4576
spec 12583 1 12584
spec 12582 0 42088
mp 686 42089 4576
mp 1423 42090 4576
mp 42086 42087 42091
intro 42092
dne 42093
intro 42094
intro 42095
gen 42096
mp 42075 4576 42097
mp 117 42098 36669
intro 42099
mp 42078 41870 42100
intro 42101
mp 42081 42082 42102
intro 42103
mp 42067 42068 42104
= 8 540
imp 42106 89
all 42107
imp 42108 89
imp 42109 255
imp 686 42110
all 42111
imp 42112 4878
imp 42113 89
imp 42114 89
imp 686 42115
imp 42116 89
imp 42117 89
all 42118
imp 42119 89
* 5 183
= 673 42121
imp 42122 89
all 42123
imp 42124 89
* 17 348
= 59 42126
imp 42127 89
all 42128
imp 42129 89
imp 42043 42130
imp 686 42131
all 42132
= 128 42121
imp 42134 89
all 42135
imp 42136 89
imp 42137 89
imp 42133 42138
imp 42139 89
imp 42140 89
imp 42125 42141
imp 42142 89
spec 42118 41421 4576
spec 692 6 21122
mp 686 42145 4576
spec 677 5 4576
mp 32643 42146 42147
mp 42125 4576 42148
imp 41990 89
spec 25449 183 25451
imp 799 273
imp 686 42152
spec 42153 1 4576
mp 686 42154 4576
spec 707 17 26058
spec 224 183 39640
mp 42043 42157 4576
mp 42150 42158 4576
mp 738 42156 42159
mp 720 42155 42160
mp 255 42151 42161
mp 42130 4576 42162
intro 42163
= 64 42121
spec 42128 5 4576
= 1916 42126
subst 258 1 183 4576 12611
* 1 348
= 739 42169
spec 66 183 4576
spec 42170 5 42171
subst 42167 183 1 42168 42172
mp 42165 42166 42173
intro 42174
mp 42130 4576 42175
intro 42176
mp 42150 42164 42177
intro 42178
dne 42179
intro 42180
intro 42181
gen 42182
mp 42133 4576 42183
= 8 42121
imp 42185 89
all 42186
imp 42187 89
spec 22501 1 22502
spec 37509 41421 42189
mp 136 42190 4576
spec 715 1 4576
spec 714 6 42192
mp 32643 42193 42147
mp 42188 42191 42194
mp 42137 42184 42195
intro 42196
mp 42140 42149 42197
intro 42198
mp 42143 42144 42199
intro 42200
intro 42201
mp 136 4576 4576
intro 42203
intro 42204
mp 725 4576 42205
intro 42206
dne 42207
mp 136 42202 42208
intro 42209
mp 723 4576 4576
intro 42211
intro 42212
mp 725 4576 42213
intro 42214
dne 42215
mp 723 42210 42216
intro 42217
mp 726 4576 4576
intro 42219
intro 42220
mp 728 4576 42221
intro 42222
dne 42223
mp 726 42218 42224
intro 42225
mp 728 4576 36033
intro 42227
dne 42228
mp 686 42226 42229
intro 42230
mp 729 42231 4576
mp 42120 4576 42232
intro 42233
gen 42234
mp 731 4576 42235
intro 42236
dne 42237
intro 42238
gen 42239
mp 42056 42105 42240
gen 42241
mp 734 42039 42242
intro 42243
+ 13510 1
= 42245 69
imp 42246 89
all 42247
imp 42248 89
= 25 13510
imp 42250 89
all 42251
imp 42252 89
= 128 13512
imp 42254 89
all 42255
imp 42256 89
+ 13512 1
= 42258 5
imp 42259 89
all 42260
imp 42261 89
imp 42262 136
imp 42257 42263
spec 37510 14834 37511
spec 42264 59 42265
= 5 14834
imp 2507 136
spec 125 5 4576
spec 42268 14834 42269
= 1 13510
refl 14834
law 42272
subst 42271 14834 5 31548 42273
mp 42267 42270 42274
mp 42253 42266 42275
= 42258 163
imp 42277 89
all 42278
imp 42279 89
imp 686 42280
imp 13185 42281
all 13195
= 13044 163
imp 42284 89
all 42285
imp 42286 89
imp 123 42287
imp 26772 42288
all 42289
all 42290
spec 172 5 4576
spec 42291 5 42292
spec 42283 51 42293
spec 42282 1 42294
mp 25950 42295 25972
mp 686 42296 4576
mp 42249 42276 42297
intro 42298
gen 42299
gen 42300
mp 716 42244 42301
intro 42302
+ 13544 1
= 42304 13540
imp 42305 89
all 42306
imp 42307 89
= 14793 18
imp 42309 89
all 42310
imp 42311 89
imp 42312 1880
all 42313
spec 181 5 4576
spec 42314 1 42315
spec 179 51 42316
= 184 13540
imp 42318 89
all 42319
imp 42320 89
= 42304 183
imp 42322 89
all 42323
imp 42324 89
+ 14622 1
= 42326 348
imp 42327 89
all 42328
imp 42329 89
= 42326 5
imp 42331 89
all 42332
imp 42333 89
imp 12996 42334
imp 42330 42335
+ 14624 1
= 42337 17
imp 42338 89
all 42339
imp 42340 89
= 42337 5
imp 42342 89
all 42343
imp 42344 89
imp 123 42345
imp 42341 42346
all 42347
spec 140 13540 4576
spec 42348 6 42349
spec 42336 3611 42350
= 13540 6
imp 13546 42334
spec 125 13540 4576
spec 42353 6 42354
subst 41990 6 6995 13563 41992
subst 13546 6995 6 42356 13543
mp 42352 42355 42357
mp 42325 42351 42358
= 7 13540
imp 42360 89
all 42361
imp 42362 89
imp 201 12996
imp 26783 42364
spec 29273 208 29274
spec 42365 3611 42366
mp 188 42367 4576
= 208 3611
spec 33159 3611 33160
subst 33166 3611 673 33165 33177
subst 33158 673 3611 42371 33186
mp 42369 42370 42372
mp 42363 42368 42373
mp 42321 42359 42374
mp 42308 42317 42375
intro 42376
gen 42377
gen 42378
mp 709 42303 42379
intro 42380
= 1391 784
imp 42382 89
all 42383
imp 42384 89
* 127 64
= 42386 69
spec 42383 64 4576
* 142 10696
= 42389 1
* 391 5
* 2429 17
= 42392 1916
refl 42391
law 42394
subst 42393 391 17 4576 42395
= 1 42392
spec 11429 5 25014
subst 42397 42391 42386 42398 42395
subst 42390 42391 69 42396 42399
mp 42387 42388 42400
intro 42401
mp 42385 4576 42402
intro 42403
gen 42404
mp 697 4576 42405
intro 42406
dne 42407
intro 42408
gen 42409
gen 42410
gen 42411
mp 706 42381 42412
intro 42413
+ 19243 1
= 42415 69
imp 42416 89
all 42417
imp 42418 89
= 673 19243
imp 42420 89
all 42421
imp 42422 89
= 42415 5
imp 42424 89
all 42425
imp 42426 89
imp 42427 686
imp 42423 42428
spec 12583 19243 12584
spec 42429 59 42430
= 51 19243
imp 15259 686
spec 125 51 4576
spec 42433 19243 42434
= 1 19243
refl 19243
law 42437
subst 42436 19243 51 19258 42438
mp 42432 42435 42439
mp 42423 42431 42440
= 42415 163
imp 42442 89
all 42443
imp 42444 89
imp 686 42445
imp 916 42446
= 37553 2429
imp 42448 89
all 42449
imp 42450 89
imp 123 42451
imp 795 42452
all 42453
spec 37568 5 37569
spec 42454 51 42455
spec 42447 1 42456
mp 682 42457 4576
mp 686 42458 4576
mp 42419 42441 42459
intro 42460
intro 42461
gen 42462
gen 42463
mp 694 42414 42464
intro 42465
gen 32649
mp 678 42466 42467
intro 42468
= 51 490
imp 42470 89
all 42471
imp 42472 89
imp 42473 89
imp 489 42474
imp 42475 89
imp 34847 42476
imp 657 42477
all 42478
all 42479
imp 42480 34866
imp 42481 89
imp 42482 89
imp 34840 42483
imp 42484 89
imp 42485 89
all 42486
imp 42487 89
spec 670 51 4576
= 485 34907
imp 42490 89
all 42491
imp 42492 89
+ 34912 483
= 51 42494
imp 42495 89
all 42496
imp 42497 89
imp 42498 89
imp 42493 42499
imp 42500 89
imp 34904 42501
imp 657 42502
all 42503
all 42504
imp 42505 34925
imp 42506 89
imp 42507 89
imp 34889 42508
imp 42509 89
spec 42486 51 4576
mp 42505 4576 35006
mp 34889 42512 34978
intro 42513
mp 42507 34979 42514
intro 42515
mp 42510 42511 42516
intro 42517
mp 42488 42489 42518
intro 42519
mp 672 42469 42520
intro 42521
imp 4657 471
imp 147 206
imp 42524 89
imp 42523 42525
imp 42526 89
imp 42527 89
all 42528
imp 42529 89
spec 42528 1 4576
mp 644 4576 22791
mp 132 4576 4576
intro 42533
dne 42534
intro 42535
mp 645 42532 42536
intro 42537
mp 648 42531 42538
intro 42539
mp 42530 4576 42540
intro 42541
gen 42542
mp 218 28460 42543
intro 42544
dne 42545
mp 651 4576 42546
intro 42547
= 16395 5
imp 219 42549
imp 123 429
imp 42551 89
imp 42550 42552
imp 42553 89
spec 649 0 4576
= 13547 1
mp 219 12992 4576
mp 123 42557 4576
subst 42556 1 5 42558 16404
intro 42559
mp 42550 4576 42560
mp 42551 42561 22760
intro 42562
mp 42554 42555 42563
intro 42564
mp 651 4576 42565
intro 42566
mp 215 42548 42567
intro 42568
dne 42569
gen 42570
gen 42571
mp 653 42522 42572
intro 42573
imp 1264 206
imp 4756 610
imp 42576 89
imp 42577 89
imp 4732 42578
imp 42579 89
imp 42580 89
imp 4708 42581
imp 42582 89
imp 42583 89
all 42584
imp 42585 89
imp 42586 89
all 42587
imp 42588 89
imp 42589 89
all 42590
imp 42591 89
imp 42592 89
all 42593
imp 42594 89
imp 4657 42595
imp 42596 89
imp 42575 42597
imp 42598 89
imp 42599 206
imp 1264 42600
imp 13030 206
= 475 324
imp 4471 613
imp 42604 89
imp 42605 89
imp 42603 42606
imp 42607 89
imp 42608 89
all 42609
imp 42610 89
imp 42611 89
all 42612
imp 42613 89
imp 42614 89
all 42615
imp 42616 89
imp 42617 89
all 42618
imp 42619 89
imp 26048 42620
imp 42621 89
imp 42602 42622
imp 42623 89
imp 42624 206
imp 13030 42625
all 42626
spec 638 17 4576
spec 42627 5 42628
spec 42601 1 42629
mp 469 42630 4576
mp 634 42631 4576
intro 42632
gen 42633
intro 42634
gen 42635
gen 42636
mp 643 42574 42637
intro 42638
mp 470 4576 4576
intro 42640
intro 42641
mp 633 4576 42642
intro 42643
dne 42644
mp 469 42645 4576
intro 42646
intro 42647
gen 42648
gen 42649
gen 42650
mp 639 42639 42651
intro 42652
mp 461 4576 22553
intro 42654
dne 42655
mp 412 42656 4576
mp 206 4576 42657
intro 42658
imp 1378 432
imp 42660 89
imp 42661 89
all 42662
imp 42663 89
imp 438 1396
imp 1389 42665
imp 42666 89
imp 42664 42667
imp 42668 89
imp 42669 89
imp 430 42670
imp 42671 89
imp 42672 89
imp 1346 42673
imp 42674 89
imp 42675 89
all 42676
imp 42677 89
imp 42678 206
spec 458 5 4576
spec 42679 1 42680
mp 460 4576 4576
intro 42682
intro 42683
mp 461 4576 42684
intro 42685
dne 42686
mp 280 42687 4576
mp 456 42681 42688
mp 206 4576 42689
intro 42690
mp 412 42659 42691
intro 42692
dne 42693
intro 42694
gen 42695
gen 42696
mp 465 42653 42697
intro 42698
imp 1493 432
imp 42700 89
imp 42701 89
all 42702
imp 42703 89
imp 42704 42667
imp 42705 89
imp 42706 89
imp 30116 42707
imp 42708 89
imp 42709 89
imp 1478 42710
imp 42711 89
imp 42712 1347
imp 1831 432
imp 42714 89
imp 42715 89
all 42716
imp 42717 89
imp 438 1839
imp 1801 42719
imp 42720 89
imp 42718 42721
imp 42722 89
imp 42723 89
imp 430 42724
imp 42725 89
imp 42726 89
imp 2104 42727
imp 42728 89
imp 42729 285
all 42730
spec 452 17 4576
spec 42731 5 42732
spec 42713 1 42733
mp 449 42734 4576
mp 285 4576 42735
intro 42736
gen 42737
mp 455 4576 42738
intro 42739
dne 42740
intro 42741
gen 42742
gen 42743
mp 459 42699 42744
intro 42745
mp 429 4576 11810
intro 42747
mp 440 4576 4576
intro 42749
intro 42750
mp 442 4576 42751
intro 42752
dne 42753
mp 440 42748 42754
intro 42755
mp 437 4576 4576
intro 42757
intro 42758
mp 442 4576 42759
intro 42760
dne 42761
mp 437 42756 42762
intro 42763
mp 443 4576 4576
intro 42765
intro 42766
mp 445 4576 42767
intro 42768
dne 42769
mp 443 42764 42770
intro 42771
mp 430 4576 4576
intro 42773
intro 42774
mp 445 4576 42775
intro 42776
dne 42777
mp 430 42772 42778
intro 42779
mp 446 4576 4576
intro 42781
intro 42782
mp 448 4576 42783
intro 42784
dne 42785
mp 446 42780 42786
intro 42787
mp 286 4576 4576
intro 42789
intro 42790
mp 448 4576 42791
intro 42792
dne 42793
mp 286 42788 42794
intro 42795
mp 449 42796 4576
intro 42797
gen 42798
gen 42799
gen 42800
mp 453 42746 42801
intro 42802
imp 258 89
spec 224 5 39640
mp 219 42805 28460
spec 42268 1 42269
subst 258 1 5 4576 12611
mp 119 42807 42808
mp 123 4576 42809
intro 42810
mp 42804 42806 42811
intro 42812
gen 42813
gen 42814
mp 428 42803 42815
intro 42816
intro 22557
gen 42818
intro 42819
gen 42820
gen 42821
mp 421 42817 42822
intro 42823
imp 132 89
= 236 235
= 235 31076
imp 42827 12277
imp 4657 42828
= 31076 236
imp 42830 2076
imp 1880 42831
all 42832
spec 241 5 4576
spec 42833 17 42834
spec 42829 1 42835
imp 4878 799
spec 221 17 4576
spec 42837 5 42838
mp 42825 42839 4576
mp 474 42836 42840
= 1 13034
refl 235
law 42843
subst 42842 235 236 4576 42844
mp 42826 42841 42845
subst 274 5 17 42846 10447
mp 37 4576 42847
intro 42848
= 31076 235
imp 42850 21502
imp 147 42851
* 142 208
= 42853 236
imp 42854 22682
imp 22498 42855
all 42856
spec 241 17 4576
spec 42857 5 42858
spec 42852 1 42859
mp 132 42860 4576
mp 237 42861 4576
mp 37 4576 42862
intro 42863
mp 42825 42849 42864
intro 42865
dne 42866
intro 42867
gen 42868
gen 42869
gen 42870
mp 245 42824 42871
intro 42872
= 41421 0
= 142 143
= 1 22322
refl 19314
law 42877
subst 42876 19314 127 26405 42878
subst 42875 0 1 15328 42879
subst 7173 128 17 4576 42880
intro 42881
= 41986 0
= 13408 0
imp 42884 206
spec 233 64 4576
spec 42885 1 42886
+ 10696 5
= 42888 1
= 1 42121
mulS 1 5
law 42891
refl 41421
law 42893
subst 42890 41421 41986 42892 42894
subst 42889 41421 0 4576 42895
mp 42883 42887 42896
mp 206 42882 42897
intro 42898
+ 13034 41421
+ 13034 0
= 42900 42901
+ 1 42121
= 42903 16395
= 42121 0
imp 42904 42905
+ 1 42126
= 42907 13
= 42126 5
imp 42908 42909
all 42910
spec 46 41421 4576
spec 42911 0 42912
spec 42906 13034 42913
+ 4050 42121
= 42915 1
* 128 6
* 13472 183
= 42918 1
+ 4050 0
= 1 42920
add0 13034
law 42922
refl 42901
law 42924
subst 42921 42901 13034 42923 42925
= 1 4050
refl 13034
law 42928
subst 42927 13034 4021 4576 42929
subst 13503 13034 42901 42926 42930
* 1 183
= 42918 42932
refl 42917
law 42934
subst 42933 128 17 4576 42935
subst 42919 4021 42901 42931 42936
+ 11421 127
+ 64 42938
+ 1 42939
= 1 42918
* 3539 6995
* 19899 13505
= 42943 1
+ 1 64
+ 42945 42938
+ 40531 1
+ 5 13408
= 42947 42948
spec 22 64 17286
spec 42949 42938 42950
* 1 6995
* 127 6995
+ 42952 42953
* 5 13505
* 142 13505
+ 42955 42956
= 42957 1
+ 42945 42953
+ 40531 42956
= 42960 42947
= 42956 1
+ 127 11421
spec 14627 11421 14628
+ 13512 163
+ 25494 161
= 42966 1
+ 127 163
+ 142 161
= 42969 143
refl 42968
law 42971
subst 42970 163 11421 11442 42972
= 42966 34750
spec 53 127 4576
refl 42965
law 42976
subst 42974 13512 127 42975 42977
subst 42967 42968 42963 42973 42978
* 142 673
+ 25494 1391
= 42980 42981
spec 40598 51 40599
spec 42982 5 42983
subst 42962 42965 42963 42979 42984
subst 42962 42963 42938 42964 42985
refl 42959
law 42987
subst 42961 42953 42938 42986 42988
+ 1 42956
= 42957 42990
= 42955 1
+ 52 64
+ 14834 10696
= 42994 13401
refl 42993
law 42996
subst 42995 52 1 14852 42997
spec 14859 5 14860
subst 42992 42993 42945 42998 42999
refl 42954
law 43001
subst 42991 42952 42945 43000 43002
subst 42958 42959 42946 42989 43003
* 19899 1
+ 59 1391
= 43005 43006
spec 79 127 38070
spec 43007 6995 43008
subst 42944 42954 42946 43004 43009
subst 42944 42946 42940 42951 43010
* 3539 6
* 19899 183
= 43013 43005
refl 43012
law 43015
subst 43014 6 6995 13563 43016
spec 14627 1 14628
subst 42933 128 3539 43018 42935
subst 42919 43012 42942 43017 43019
subst 42919 42942 42940 43011 43020
subst 42941 42917 42940 43021 42935
+ 42938 42945
+ 2615 142
+ 43024 40531
= 43025 1
+ 64 127
+ 1 43027
+ 11421 43028
+ 10696 142
+ 5 43030
+ 2615 43031
= 43032 1
+ 11421 43027
+ 1 43034
+ 2615 43030
+ 5 43036
= 43037 8
+ 2615 13408
+ 10696 34602
= 43039 43040
spec 40702 64 40703
spec 43041 127 43042
refl 43035
law 43044
subst 43038 43034 42939 43043 43045
spec 40702 1 40703
spec 39791 43027 43047
subst 43033 43035 42940 43046 43048
+ 127 42945
+ 11421 43050
+ 142 40531
+ 2615 43052
= 43053 34602
= 43052 1
+ 127 64
+ 1 43056
+ 142 10696
+ 5 43058
= 43059 8
spec 14627 64 14628
refl 43057
law 43062
subst 43060 43056 43027 43061 43063
spec 14776 64 38359
subst 43055 43057 43028 43064 43065
refl 43051
law 43067
subst 43054 43050 43028 43066 43068
+ 43024 1
+ 2615 143
= 43070 43071
+ 1311 5
+ 43073 1
= 43074 40698
all 43075
spec 23 11421 4576
spec 43076 127 43077
spec 43072 42945 43078
subst 43026 43051 43029 43069 43079
subst 43026 43029 42940 43049 43080
+ 42938 41421
+ 43024 42121
= 43083 43070
= 42121 1
= 42121 59
subst 43086 6 6995 13563 42894
subst 43085 42952 42945 43000 43087
refl 43082
law 43089
subst 43084 41421 42945 43088 43090
= 42915 42903
= 4050 1
= 4050 1391
subst 43094 6 6995 13563 42929
subst 43093 42953 42938 42986 43095
refl 42900
law 43097
subst 43092 13034 42938 43096 43098
subst 42916 43082 43023 43091 43099
subst 42916 43023 42940 43081 43100
subst 42916 42940 42917 43022 43101
subst 42916 42917 42901 42937 43102
mp 42902 42914 43103
mp 42874 42899 43104
mp 21502 4576 43105
intro 43106
gen 43107
mp 131 4576 43108
intro 43109
dne 43110
intro 43111
intro 43112
gen 43113
gen 43114
gen 43115
mp 242 42873 43116
intro 43117
+ 5 208
= 43119 0
= 208 0
imp 43120 43121
imp 232 43122
all 43123
= 16395 0
imp 43125 429
ind 232
mp 43126 43127 22760
= 9 0
nz 8
law 43130
s 18
= 43132 1
+ 17 6
= 1 43134
addS 5 1
law 43136
refl 43119
law 43138
subst 43135 43119 9 43137 43139
subst 43133 43119 0 4576 43140
mp 43129 43131 43141
intro 43142
dne 43143
intro 43144
intro 43145
gen 43146
mp 43124 43128 43147
gen 43148
mp 234 43118 43149
intro 43150
spec 29273 1 29274
spec 22423 5 43152
spec 34202 1 34203
mp 123 43154 4576
mp 202 43155 4576
mp 201 43153 43156
mp 219 43157 4576
mp 34983 34984 43158
intro 43159
dne 43160
intro 43161
intro 43162
gen 43163
gen 43164
mp 230 43151 43165
intro 43166
mp 207 41735 4576
spec 1262 1 4576
+ 540 5
= 43170 1
= 1 148
refl 150
law 43173
subst 43172 150 17 4576 43174
subst 1471 17 150 43175 10219
= 43170 143
+ 51 3539
+ 127 208
+ 142 6
= 1 43180
= 43180 1
+ 142 6995
= 43183 1
+ 51 13472
= 43185 673
refl 14772
law 43187
subst 43186 128 3539 43018 43188
spec 14677 1 14683
subst 43184 14772 43178 43189 43190
= 43180 143
refl 43179
law 43193
subst 43192 208 673 33186 43194
subst 43182 14771 43178 43191 43195
subst 43181 43179 43178 43196 43194
+ 14611 1
+ 14769 5
= 43199 1
+ 14769 1
= 43201 14676
spec 6999 127 7000
spec 43202 1 43203
subst 43200 14772 43178 43189 43204
= 43170 13
refl 349
law 43207
subst 43206 348 14611 34776 43208
subst 43171 43198 43178 43205 43209
subst 43171 43178 43179 43197 43210
subst 43177 208 5 32802 43211
subst 43171 150 17 43176 43212
mp 466 43169 43213
intro 43214
mp 1264 4576 43215
intro 43216
gen 43217
mp 211 43168 43218
intro 43219
dne 43220
mp 469 4576 43221
intro 43222
= 127 128
subst 43224 0 1 15328 31570
subst 11500 25 5 4576 43225
mp 37 4576 43226
intro 43227
dne 43228
mp 469 4576 43229
intro 43230
mp 207 43223 43231
intro 43232
dne 43233
mp 469 4576 43234
intro 43235
gen 43236
mp 122 4576 43237
intro 43238
dne 43239
intro 43240
intro 43241
gen 43242
gen 43243
mp 226 43167 43244
intro 43245
= 8 183
imp 43247 89
all 43248
imp 43249 89
imp 3999 43250
all 43251
imp 221 43252
all 43253
imp 112 89
imp 43255 1423
all 43256
ind 221
mp 112 4576 22513
intro 43259
dne 43260
intro 43261
gen 43262
mp 43257 43258 43263
spec 190 1 4576
spec 189 17 43265
spec 42837 1 4576
imp 1050 26752
spec 190 17 4576
spec 43268 1 43269
mp 136 43270 4576
subst 13024 208 5 32802 43271
mp 469 4576 43272
intro 43273
mp 724 43267 43274
mp 720 43266 43275
subst 42109 208 5 32802 43276
mp 25981 4576 43277
intro 43278
gen 43279
mp 211 43168 43280
intro 43281
dne 43282
mp 43250 4576 43283
intro 43284
spec 112 6 4576
subst 42043 0 1 15328 43286
mp 43250 4576 43287
intro 43288
mp 207 43285 43289
intro 43290
dne 43291
intro 43292
gen 43293
intro 43294
gen 43295
mp 43254 43264 43296
mp 222 43246 43297
intro 43298
imp 43121 89
= 6 208
imp 43301 89
all 43302
imp 43303 89
imp 43300 43304
imp 213 43305
all 43306
= 0 208
imp 43308 89
all 43309
imp 43310 89
imp 438 43311
ind 213
dne 42748
intro 43314
mp 43312 43313 43315
= 208 208
spec 43302 1 4576
refl 208
law 43319
mp 43317 43318 43320
intro 43321
intro 43322
intro 43323
gen 43324
mp 43307 43316 43325
mp 214 43299 43326
intro 43327
mp 201 43153 4576
spec 125 1 4576
spec 124 5 43330
subst 274 5 1 4576 10447
mp 258 43331 43332
mp 219 43329 43333
mp 34983 34984 43334
intro 43335
intro 43336
gen 43337
gen 43338
mp 205 43328 43339
intro 43340
nz 1
law 43342
= 43119 13547
+ 1 6
= 43345 16395
= 6 0
imp 43346 43347
= 16340 13
= 183 5
imp 43349 43350
all 43351
spec 46 208 4576
spec 43352 0 43353
spec 43348 5 43354
= 43134 1
= 1 13549
refl 13547
law 43358
subst 43357 13547 5 13553 43359
subst 40297 5 13547 43360 4576
+ 17 6995
= 43362 1
spec 14615 1 14620
subst 43363 6997 40294 40304 43364
= 43134 25
subst 43366 208 673 33186 43139
subst 43356 17270 40294 43365 43367
subst 43356 40294 7 40315 43368
subst 43356 7 13547 43361 43369
mp 43344 43355 43370
mp 43121 43343 43371
mp 89 4576 43372
intro 43373
gen 43374
mp 194 4576 43375
intro 43376
dne 43377
intro 43378
gen 43379
mp 197 43341 43380
intro 43381
spec 26781 1 4576
= 13645 208
= 1 150
refl 25
law 43386
subst 43385 25 5 4576 43387
subst 274 5 25 43388 10447
= 13645 1
+ 51 42
s 25
= 1 13646
= 13646 1
+ 42 51
= 14607 1
+ 1 13505
spec 17271 17 17273
+ 1 13544
= 14623 8
refl 43399
law 43401
subst 43400 13544 13505 19311 43402
+ 7174 1
= 43404 14616
spec 22 17 17286
spec 43405 51 43406
subst 43396 43399 43397 43403 43407
subst 43396 43397 43391 43398 43408
s 42
= 1 14607
+ 42 0
s 43412
= 14643 208
add0 42
law 43415
refl 43413
law 43417
subst 43414 43412 42 43416 43418
addS 42 0
law 43420
subst 43396 43413 43410 43419 43421
refl 43395
law 43423
subst 43411 43395 43410 43422 43424
= 13646 208
refl 43392
law 43427
subst 43426 25 42 27807 43428
subst 43394 43410 43395 43425 43429
subst 43394 43395 43391 43409 43430
subst 43393 43392 43391 43431 43428
+ 14611 5
= 43433 1
= 14669 673
refl 14614
law 43436
subst 43435 25 42 27807 43437
= 43198 14772
spec 6999 17 7000
spec 43439 1 43440
subst 43434 14614 43391 43438 43441
= 13645 13
refl 184
law 43444
subst 43443 183 13505 19326 43445
subst 43390 40305 43391 43442 43446
subst 43390 43391 43392 43432 43447
subst 43384 25 5 43389 43448
mp 185 43383 43449
intro 43450
mp 26783 4576 43451
intro 43452
gen 43453
mp 122 4576 43454
intro 43455
dne 43456
intro 43457
gen 43458
gen 43459
mp 191 43382 43460
intro 43461
spec 145 1 4576
+ 128 5
= 43464 18
= 14793 128
= 13472 127
imp 43466 43467
= 35604 8
= 35603 5
imp 43469 43470
all 43471
spec 40 128 4576
spec 43472 17 43473
spec 43468 5 43474
+ 13472 17
= 43476 1
+ 1 7174
+ 148 5
= 1 43479
= 43479 1
+ 14608 5
= 43482 1
+ 5 3539
spec 32 127 17362
+ 17 13472
= 43486 25
refl 14616
law 43488
subst 43487 128 3539 43018 43489
spec 14635 1 14636
subst 43483 14616 43484 43490 43491
subst 43483 43484 43478 43485 43492
= 43479 13
refl 174
law 43495
subst 43494 150 7174 14659 43496
subst 43481 43404 43478 43493 43497
subst 43480 174 43478 43498 43496
+ 3539 5
+ 19899 17
= 43501 1
+ 1 150
+ 5 148
= 43504 8
refl 43503
law 43506
subst 43505 150 7174 14659 43507
+ 19899 1
= 43509 14775
spec 22 127 17286
spec 43510 5 43511
subst 43502 43503 43478 43508 43512
= 43476 42
refl 43464
law 43515
subst 43514 128 3539 43018 43516
subst 43477 43500 43478 43513 43517
subst 43477 43478 174 43499 43518
subst 43477 174 18 4576 43519
mp 43465 43475 43520
mp 129 43463 43521
intro 43522
mp 147 4576 43523
intro 43524
gen 43525
mp 177 4576 43526
intro 43527
dne 43528
intro 43529
gen 43530
gen 43531
gen 43532
mp 182 43462 43533
intro 43534
= 13167 161
imp 43536 89
all 43537
imp 43538 89
= 12456 1717
imp 43540 89
all 43541
imp 43542 89
+ 11421 1391
+ 1717 43544
= 43545 161
spec 43541 43544 4576
+ 2615 64
+ 12455 43548
= 43549 1653
= 1 19419
refl 898
law 43552
subst 43551 898 142 4576 43553
subst 3044 142 898 43554 8342
* 19419 5
+ 2615 43556
+ 12455 43557
* 19419 1
= 43558 43559
= 1 13472
refl 128
law 43562
subst 43561 128 17 4576 43563
subst 1471 17 128 43564 10219
= 43558 1
+ 11421 1311
+ 11927 43567
+ 64 43568
* 898 128
* 19419 13472
= 1 43571
= 43571 1
* 16599 3539
* 16788 19899
= 43575 1
+ 64 11421
+ 11927 1311
+ 43577 43578
+ 10696 2615
+ 1583 3499
+ 43580 43581
= 43582 1
+ 11421 43578
+ 64 43584
+ 2615 43581
+ 10696 43586
= 43587 13408
+ 2615 37883
+ 1583 34602
= 43589 43590
spec 40702 11927 40703
spec 43591 1311 43592
refl 43585
law 43594
subst 43588 43584 43568 43593 43595
+ 43580 1
= 43597 43040
spec 38693 11421 38694
spec 43598 43578 43599
subst 43583 43585 43569 43596 43600
* 5 3539
* 350 3539
+ 43602 43603
* 17 19899
* 476 19899
+ 43605 43606
= 43607 1
+ 43577 43603
+ 43580 43606
= 43610 43597
= 43606 1
+ 1834 1717
+ 13065 12455
= 43614 1
+ 11927 1717
+ 1583 12455
= 43617 37883
spec 38420 127 38421
refl 43616
law 43620
subst 43618 1717 1311 43619 43621
+ 1 12455
= 43614 43623
refl 43613
law 43625
subst 43624 1834 11927 38422 43626
subst 43615 43616 43578 43622 43627
* 476 8
+ 13065 2020
= 43629 43630
spec 28511 1 28512
spec 43631 127 43632
subst 43612 43613 43578 43628 43633
refl 43609
law 43635
subst 43611 43603 43578 43634 43636
+ 1 43606
= 43607 43638
= 43605 1
+ 59 11421
+ 69 2615
= 43642 34603
refl 43641
law 43644
subst 43643 59 64 11511 43645
spec 38014 1 38015
spec 72 127 43647
subst 43640 43641 43577 43646 43648
refl 43604
law 43650
subst 43639 43602 43577 43649 43651
subst 43608 43609 43579 43637 43652
* 16788 1
+ 70 2020
= 43654 43655
* 150 1
+ 391 59
= 43657 43658
all 43659
spec 80 5 4576
spec 43660 350 43661
spec 43656 3539 43662
subst 43576 43604 43579 43653 43663
subst 43576 43579 43569 43601 43664
* 16599 128
* 16788 13472
= 43667 43654
refl 43666
law 43669
subst 43668 128 3539 43018 43670
* 1 13472
= 43571 43672
spec 11379 5 11380
refl 43570
law 43675
subst 43673 898 16599 43674 43676
subst 43573 43666 43574 43671 43677
subst 43573 43574 43569 43665 43678
subst 43572 43570 43569 43679 43676
+ 11927 11421
+ 64 43681
+ 1311 43682
+ 1583 2615
+ 10696 43684
+ 3499 43685
= 43686 1
+ 1311 43681
+ 64 43688
+ 3499 43684
+ 10696 43690
= 43691 13408
= 43690 1
+ 1311 11421
+ 11927 43694
+ 3499 2615
+ 1583 43696
= 43697 37883
+ 3499 1
+ 1 3499
= 43699 43700
spec 15 1311 4576
spec 43701 11421 43702
refl 43695
law 43704
subst 43698 43694 43567 43703 43705
+ 3499 37883
+ 1583 43699
= 43707 43708
+ 19918 8
+ 19918 1
+ 5 43711
= 43710 43712
all 43713
spec 34 1311 4576
spec 43714 11927 43715
spec 43709 11421 43716
subst 43693 43695 43568 43706 43717
refl 43689
law 43719
subst 43692 43688 43568 43718 43720
+ 3499 13408
+ 10696 43699
= 43722 43723
spec 43714 64 43715
spec 43724 43681 43725
subst 43687 43689 43569 43721 43726
* 898 1
+ 11421 43728
+ 1311 43729
+ 3499 43557
= 43731 43699
= 43557 1
+ 64 11927
+ 11421 43734
+ 10696 1583
+ 2615 43736
= 43737 1
+ 11421 11927
+ 64 43739
+ 2615 1583
+ 10696 43741
= 43742 13408
spec 34604 11927 34605
refl 43740
law 43745
subst 43743 43739 43681 43744 43746
spec 43041 11927 43042
subst 43738 43740 43682 43747 43748
= 43557 34602
= 43556 1
* 16599 1
* 16788 5
= 43753 1
+ 59 1834
+ 69 13065
= 43756 1
+ 64 1834
+ 10696 13065
= 43759 13408
refl 43758
law 43761
subst 43760 1834 11927 38422 43762
= 43756 28480
refl 43755
law 43765
subst 43764 59 64 11511 43766
subst 43757 43758 43734 43763 43767
spec 43656 1 43662
subst 43754 43755 43734 43768 43769
= 43556 64
refl 43728
law 43772
subst 43771 898 16599 43674 43773
subst 43751 43752 43734 43770 43774
refl 43729
law 43776
subst 43750 43728 43734 43775 43777
subst 43733 43735 43682 43749 43778
refl 43730
law 43780
subst 43732 43729 43682 43779 43781
+ 1 43557
= 43558 43783
+ 1717 43729
refl 43785
law 43786
subst 43784 1717 1311 43619 43787
subst 43566 43730 43683 43782 43788
subst 43566 43683 43569 43727 43789
subst 43566 43569 43570 43680 43790
subst 43560 128 17 43565 43791
subst 43550 898 142 43555 43792
mp 43546 43547 43793
intro 43794
mp 43543 4576 43795
intro 43796
gen 43797
mp 131 4576 43798
intro 43799
dne 43800
mp 43539 4576 43801
intro 43802
gen 43803
mp 146 4576 43804
intro 43805
dne 43806
intro 43807
intro 43808
gen 43809
gen 43810
gen 43811
gen 43812
mp 173 43535 43813
intro 43814
+ 475 1
= 43816 148
imp 43817 89
all 43818
imp 43819 89
+ 1720 1
= 43821 475
imp 43822 89
all 43823
imp 43824 89
+ 475 8
= 43826 148
spec 43823 8 4576
+ 1720 18
= 43829 3539
+ 19419 1
= 43829 43831
= 43829 1
+ 5 14705
+ 1 43834
+ 898 128
+ 19419 13472
= 1 43837
= 43837 1
+ 16599 3539
+ 16788 19899
= 43841 1
+ 1 14705
+ 5 43843
spec 32 14705 17362
+ 350 3539
+ 5 43846
+ 476 19899
+ 17 43848
= 43849 25
= 43848 1
+ 1 475
+ 5 1720
= 43853 8
spec 11379 127 11380
refl 43852
law 43856
subst 43854 475 14705 43855 43857
+ 304 8
+ 5 2712
= 43859 43860
all 43861
spec 34 350 4576
spec 43862 1 43863
spec 18640 127 43864
subst 43851 43852 43843 43858 43865
refl 43847
law 43867
subst 43850 43846 43843 43866 43868
spec 17343 3539 17344
subst 43842 43847 43844 43869 43870
subst 43842 43844 43835 43845 43871
+ 16599 128
+ 16788 13472
= 43874 17341
refl 43873
law 43876
subst 43875 128 3539 43018 43877
+ 1 13472
= 43837 43879
refl 43836
law 43881
subst 43880 898 16599 43674 43882
subst 43839 43873 43840 43878 43883
subst 43839 43840 43835 43872 43884
subst 43838 43836 43835 43885 43882
+ 14705 13
+ 142 476
+ 43888 7184
= 43889 1
+ 127 17257
+ 142 17326
= 43892 1
+ 127 16599
+ 1 43894
+ 142 16788
+ 5 43896
= 43897 8
+ 142 25
= 43899 14634
spec 14681 5 14682
spec 43900 350 43901
refl 43895
law 43903
subst 43898 43894 43834 43902 43904
spec 14776 16599 38359
subst 43893 43895 43835 43905 43906
+ 350 13
+ 127 43908
+ 476 7184
+ 142 43910
= 43911 143
= 43910 1
+ 1 898
+ 5 19419
= 43915 8
refl 43914
law 43917
subst 43916 898 16599 43674 43918
spec 18640 5 43864
subst 43913 43914 17257 43919 43920
refl 43909
law 43922
subst 43912 43908 17257 43921 43923
+ 43888 1
+ 142 1970
= 43925 43926
spec 18613 350 18614
spec 43927 13 43928
subst 43890 43909 43891 43924 43929
subst 43890 43891 43835 43907 43930
+ 14705 8
+ 43888 18
= 43933 43925
refl 43932
law 43935
subst 43934 8 13 17318 43936
+ 1 18
= 43829 43938
refl 43826
law 43940
subst 43939 475 14705 43855 43941
subst 43833 43932 43887 43937 43942
subst 43833 43887 43835 43931 43943
subst 43833 43835 43836 43886 43944
subst 43832 128 17 43565 43945
subst 43830 898 142 43555 43946
mp 43827 43828 43947
intro 43948
mp 43825 4576 43949
intro 43950
gen 43951
mp 131 4576 43952
intro 43953
dne 43954
mp 43820 4576 43955
intro 43956
gen 43957
mp 146 4576 43958
intro 43959
dne 43960
intro 43961
intro 43962
gen 43963
gen 43964
gen 43965
gen 43966
mp 160 43815 43967
intro 43968
= 14774 17
spec 26770 8 4576
+ 350 18
= 43972 1
= 43972 13
= 1 35603
subst 43975 13472 127 4576 35720
subst 2256 127 13472 43976 9818
+ 1 19899
+ 35603 5
= 1 43979
= 43979 1
+ 19966 5
= 43982 1
+ 5 12062
spec 32 142 17362
+ 17 898
= 43986 25
spec 14784 1 14785
refl 14775
law 43989
subst 43987 143 12062 43988 43990
+ 19966 1
+ 17 1895
= 43992 43993
spec 7229 142 7230
spec 43994 1 43995
subst 43983 14775 43984 43991 43996
subst 43983 43984 43978 43985 43997
= 43979 13
spec 14784 5 14785
refl 14793
law 44001
subst 43999 13472 19899 44000 44002
subst 43981 43509 43978 43998 44003
subst 43980 14793 43978 44004 44002
+ 142 13
+ 350 7184
= 44007 1
+ 5 35603
= 44009 8
refl 43879
law 44011
subst 44010 13472 19899 44000 44012
spec 18641 1 18642
spec 14680 5 44014
subst 44008 43879 43978 44013 44015
= 43972 1895
refl 14774
law 44018
subst 44017 8 13 17318 44019
subst 43973 44006 43978 44016 44020
subst 43973 43978 14793 44005 44021
subst 43974 13472 127 43977 44022
subst 43973 128 17 43565 44023
mp 43970 43971 44024
intro 44025
mp 26772 4576 44026
intro 44027
gen 44028
mp 131 4576 44029
intro 44030
dne 44031
mp 1880 4576 44032
intro 44033
gen 44034
mp 131 4576 44035
intro 44036
dne 44037
intro 44038
intro 44039
gen 44040
gen 44041
gen 44042
mp 141 43969 44043
intro 44044
spec 121 0 4576
= 13549 1
subst 44047 5 1 4576 13553
mp 42556 44046 44048
intro 44049
intro 44050
gen 44051
gen 44052
mp 126 44045 44053
intro 44054
= 3611 208
spec 115 51 4576
= 1 6
subst 44058 208 673 33186 43320
subst 33167 673 208 44059 33165
mp 44056 44057 44060
intro 44061
gen 44062
mp 118 44055 44063
intro 44064
spec 110 1 4576
mp 3 44066 26507
intro 44067
gen 44068
mp 113 44065 44069
intro 44070
= 16395 1
spec 105 0 4576
mp 44072 44073 16404
intro 44074
gen 44075
mp 108 44071 44076
intro 44077
= 11507 0
spec 100 0 4576
mul0 1
law 44081
mp 44079 44080 44082
intro 44083
gen 44084
mp 103 44078 44085
intro 44086
spec 95 1 4576
mp 56 44088 14754
intro 44089
gen 44090
mp 98 44087 44091
intro 44092
spec 90 51 4576
mp 53 44094 14852
intro 44095
gen 44096
mp 93 44093 44097
intro 44098
* 69 208
* 17 236
= 44100 44101
imp 84 44102
all 44103
* 5 11507
= 11512 44105
ind 84
= 16451 70
= 1 32752
refl 11507
law 44110
subst 44109 11507 0 44082 44111
refl 32752
law 44113
subst 44108 0 11507 44112 44114
= 1 16451
mul0 5
law 44117
subst 44116 32752 0 44118 44114
subst 8017 32752 44105 44115 44119
mul0 59
law 44121
subst 11503 0 44105 44120 44122
mp 44106 44107 44123
* 784 6
= 44125 1
+ 82 69
+ 4417 784
= 44128 1
+ 83 69
+ 40903 784
= 44131 1
+ 59 5
* 17 44133
+ 69 17
* 127 44135
= 44136 391
= 1 4021
mulS 5 1
law 44139
refl 236
law 44141
subst 44138 236 44133 44140 44142
refl 44134
law 44144
subst 44137 44133 236 44143 44145
= 1 44136
* 127 1426
+ 40903 391
= 44148 44149
spec 13532 59 13533
spec 44150 5 44151
subst 44147 44134 44130 44152 44145
subst 44132 44134 44101 44146 44153
= 44128 13519
refl 44127
law 44156
subst 44155 82 83 4576 44157
subst 44129 44130 44101 44154 44158
mulS 69 1
law 44160
subst 44126 44127 44101 44159 44161
intro 44162
gen 44163
mp 44104 44124 44164
gen 44165
gen 44166
mp 87 44099 44167
intro 44168
* 2810 5
= 44170 1
* 1 18
* 5 2810
= 44173 1
+ 1916 64
+ 11421 10696
= 44176 1
+ 70 64
+ 163 10696
= 44179 3838
spec 66 1 4576
spec 65 5 44181
refl 44178
law 44183
subst 44180 64 59 44182 44184
= 44176 13401
spec 65 17 44181
refl 44175
law 44188
subst 44186 1916 70 44187 44189
subst 44177 44178 77 44185 44190
spec 14843 5 14845
subst 44174 44175 77 44191 44192
* 2810 1
* 1 2810
= 44194 44195
spec 66 18 4576
spec 44196 1 44197
subst 44171 44172 77 44193 44198
gen 44199
gen 44200
gen 44201
mp 81 44169 44202
intro 44203
* 17 43119
+ 69 235
= 44205 44206
imp 72 44207
all 44208
* 5 16395
+ 59 32752
= 44210 44211
ind 72
* 17 13547
= 44214 1
= 69 1
+ 59 0
+ 69 0
= 44218 1426
refl 44217
law 44220
subst 44219 0 32752 44119 44221
= 1 44218
add0 59
law 44224
subst 44223 44217 59 44225 44221
subst 44216 44217 44211 44222 44226
= 44214 70
refl 44210
law 44229
subst 44228 16395 1 16404 44230
subst 44215 59 44211 44227 44231
mp 44212 44213 44232
* 127 43134
= 44234 1
* 17 9
* 127 43132
= 44237 1
+ 68 17
* 127 18
+ 44240 127
= 44241 1
+ 71 17
+ 784 163
+ 44244 127
= 44245 1
+ 70 17
+ 69 44247
+ 163 127
+ 784 44249
= 44250 1444
mulS 17 1
law 44252
subst 42842 235 44247 44253 42844
refl 44248
law 44255
subst 44251 44247 235 44254 44256
+ 44244 1
+ 784 3838
= 44258 44259
+ 22441 1
+ 2492 8
= 44261 44262
all 44263
spec 23 69 4576
spec 44264 70 44265
spec 44260 17 44266
subst 44246 44248 44206 44257 44267
= 44241 3539
refl 44239
law 44270
subst 44269 68 71 4576 44271
subst 44242 44243 44206 44268 44272
mulS 17 8
law 44274
subst 44238 44239 44206 44273 44275
= 44234 391
refl 44205
law 44278
subst 44277 43119 9 43137 44279
subst 44235 44236 44206 44276 44280
intro 44281
gen 44282
mp 44209 44233 44283
gen 44284
gen 44285
mp 75 44204 44286
intro 44287
= 236 41753
imp 65 44289
all 44290
= 11507 48
ind 65
= 32752 1
subst 15348 48 0 15346 15350
subst 44294 0 48 44295 44082
mp 44292 44293 44296
= 4021 1
= 44135 1
+ 64 5
= 1 35277
spec 62 1 4576
spec 61 5 44302
refl 41753
law 44304
subst 44301 41753 44300 44303 44305
= 44135 42
refl 44133
law 44308
subst 44307 59 64 4576 44309
subst 44299 44300 41753 44306 44310
subst 44298 44133 41753 44311 44140
intro 44312
gen 44313
mp 44291 44297 44314
gen 44315
mp 67 44288 44316
intro 44317
* 6 208
+ 236 208
= 44319 44320
imp 61 44321
all 44322
+ 11507 0
= 41871 44324
ind 61
= 41875 1
+ 32752 0
= 1 44328
add0 11507
law 44330
refl 44324
law 44332
subst 44329 44324 11507 44331 44333
subst 8017 11507 44324 44334 44112
subst 44327 0 44324 44335 41879
mp 44325 44326 44336
* 183 6
= 44338 1
+ 483 183
= 44340 1
+ 60 6
+ 69 5
+ 44343 183
= 44344 1
+ 60 5
s 44346
+ 44343 17
s 44348
= 44349 1
+ 44133 1
s 44351
+ 44135 5
s 44353
= 44354 1
+ 44133 208
+ 44135 6
= 44357 43345
refl 44356
law 44359
subst 44358 44133 236 44143 44360
= 1 44357
addS 44133 1
law 44363
subst 44362 44356 44352 44364 44360
subst 44355 44356 44320 44361 44365
= 44349 208
+ 44343 1
+ 1426 5
= 44368 44369
+ 868 1
+ 1444 5
= 44371 44372
all 44373
spec 29 59 4576
spec 44374 1 44375
spec 44370 5 44376
refl 44347
law 44378
subst 44367 44346 44351 44377 44379
subst 44350 44352 44320 44366 44380
addS 60 5
law 44382
subst 44345 44347 44320 44381 44383
= 44340 16340
subst 44385 58 60 4576 41997
subst 44341 44342 44320 44384 44386
mulS 6 1
law 44388
subst 44339 41995 44320 44387 44389
intro 44390
gen 44391
mp 44323 44337 44392
gen 44393
mp 63 44318 44394
intro 44395
* 51 208
= 44397 208
imp 56 44398
all 44399
* 51 0
= 44401 0
ind 56
mul0 51
law 44404
mp 44402 44403 44405
* 51 6
= 44407 1
+ 55 51
+ 289 51
= 44410 1
+ 55 0
s 44412
+ 289 0
s 44414
= 44415 1
subst 33179 55 1 4576 33181
= 44415 208
add0 55
law 44419
refl 44413
law 44421
subst 44418 44412 55 44420 44422
subst 44416 33154 208 44417 44423
addS 55 0
law 44425
subst 44411 44413 208 44424 44426
mulS 51 1
law 44428
subst 44408 44409 208 44427 44429
intro 44430
gen 44431
mp 44400 44406 44432
mp 57 44396 44433
intro 44434
= 14834 1
+ 11507 1
+ 32752 5
= 44438 1
= 44438 13
refl 44437
law 44441
subst 44440 11507 0 44082 44442
subst 44439 2 1 26507 44443
mulS 1 0
law 44445
subst 44436 44437 1 44444 44446
gen 44447
mp 54 44435 44448
intro 44449
* 0 208
= 44451 0
imp 49 44452
all 44453
* 0 0
= 44455 0
ind 49
mul0 0
law 44458
mp 44456 44457 44459
* 0 6
= 44461 1
+ 48 0
+ 15347 0
= 44464 1
add0 48
law 44466
subst 44465 48 0 4576 44467
mulS 0 1
law 44469
subst 44462 44463 0 44468 44470
intro 44471
gen 44472
mp 44454 44460 44473
mp 50 44450 44474
intro 44475
= 128 25
imp 44477 21502
= 143 8
imp 44479 22682
all 44480
spec 40 17 4576
spec 44481 5 44482
spec 44478 1 44483
= 150 1
spec 14 5 33164
subst 7175 13 8 44486 4576
subst 44485 42 8 44487 27807
mp 36 44484 44488
intro 44489
gen 44490
gen 44491
gen 44492
mp 47 44476 44493
intro 44494
+ 17 208
= 44496 43119
imp 44497 37
imp 38 44498
all 44499
= 13547 16395
imp 44501 119
ind 38
subst 44047 16395 1 16404 4576
subst 2507 13547 1 44504 43360
intro 44505
mp 44502 44503 44506
= 43392 9
inj 25 8
law 44509
= 14602 1
subst 44511 43119 9 43137 4576
= 1 14602
addS 17 1
law 44514
refl 44496
law 44516
subst 44513 44496 43392 44515 44517
subst 43394 44496 9 44512 44518
mp 44508 44510 44519
mp 36 4576 44520
intro 44521
intro 44522
gen 44523
mp 44500 44507 44524
gen 44525
gen 44526
mp 41 44495 44527
intro 44528
+ 127 18
= 44530 1
+ 2810 5
= 44532 1
+ 7186 1
= 44534 38610
spec 7229 17 7230
spec 44535 1 44536
= 44532 13
refl 19
law 44539
subst 44538 18 7184 7214 44540
subst 44533 17284 31 44537 44541
= 1 44532
+ 2810 1
= 44544 38609
spec 14795 5 14796
spec 44545 1 44546
subst 44543 19 20 44547 44540
subst 44531 19 31 44542 44548
gen 44549
gen 44550
gen 44551
mp 35 44529 44552
intro 44553
+ 17 13
+ 150 17
= 1 44556
spec 14795 1 14796
spec 7228 5 44558
refl 26
law 44560
subst 44557 26 44555 44559 44561
= 44530 128
refl 20
law 44564
subst 44563 8 13 17318 44565
subst 44531 44555 26 44562 44566
subst 44533 20 26 44567 44547
gen 44568
gen 44569
gen 44570
mp 30 44554 44571
intro 44572
+ 18 208
+ 17 43119
= 44574 44575
imp 21 44576
all 44577
+ 8 0
+ 5 16395
= 44579 44580
ind 21
+ 18 0
= 44583 1
= 18 25
subst 44585 1 16395 16407 23520
add0 8
law 44587
subst 44584 8 44580 44586 44588
mp 44581 44582 44589
+ 2810 6
= 44591 1
s 19
s 44532
= 44594 1
s 20
s 44530
= 44597 1
+ 17 9
+ 127 43132
= 44600 128
refl 44599
law 44602
subst 44601 9 43119 43140 44603
= 1 44600
addS 17 8
law 44606
subst 44605 44599 44596 44607 44603
subst 44598 44599 44575 44604 44608
= 44594 208
refl 44593
law 44611
subst 44610 19 20 4576 44612
subst 44595 44596 44575 44609 44613
addS 18 1
law 44615
subst 44592 44593 44575 44614 44616
intro 44617
gen 44618
mp 44578 44590 44619
gen 44620
gen 44621
mp 24 44573 44622
intro 44623
= 43119 40289
imp 14 44625
all 44626
= 16395 2
ind 14
= 1 6080
refl 2
law 44631
subst 44630 2 1 26507 44632
subst 42556 1 2 44633 16404
mp 44628 44629 44634
s 13
= 1 40292
spec 11 1 4576
spec 10 5 44638
subst 44637 40289 44636 44639 40321
= 43132 208
refl 9
law 44642
subst 44641 8 13 4576 44643
subst 43133 44636 40289 44640 44644
subst 43356 9 40289 44645 43137
intro 44646
gen 44647
mp 44627 44635 44648
gen 44649
mp 16 44624 44650
intro 44651
+ 6 208
s 43119
= 44653 44654
imp 10 44655
all 44656
+ 208 0
= 44658 33168
ind 10
+ 6 0
= 44661 1
subst 43301 1 16395 16407 43320
add0 208
law 44664
subst 44662 208 33168 44663 44665
mp 44659 44660 44666
+ 183 6
= 44668 1
s 7
s 40295
= 44671 1
s 9
s 43132
= 44674 208
refl 44673
law 44676
subst 44675 9 43119 43140 44677
= 44671 208
refl 44670
law 44680
subst 44679 7 9 4576 44681
subst 44672 44673 44654 44678 44682
addS 6 1
law 44684
subst 44669 44670 44654 44683 44685
intro 44686
gen 44687
mp 44657 44667 44688
gen 44689
mp 12 44652 44690
intro 44691
+ 0 208
= 44693 208
imp 3 44694
all 44695
+ 0 0
= 44697 0
ind 3
mp 44698 44699 23516
+ 0 6
= 44701 1
s 2
s 6080
= 44704 208
refl 44703
law 44706
subst 44705 2 1 4576 44707
addS 0 1
law 44709
subst 44702 44703 208 44708 44710
intro 44711
gen 44712
mp 44696 44700 44713
mp 4 44692 44714"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 11
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 10
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 2
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 1
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 11 result21
    (link Peanis.Theory.pa target part21.rest 10 result22
    (link Peanis.Theory.pa target part22.rest 2 result23
    (link Peanis.Theory.pa target part23.rest 1 result24
    (link Peanis.Theory.pa target part24.rest 1 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → ((n2 + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False))) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n3) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (n4 = 0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∃ n3 : Nat, ((n0 + n3) = n2)) → ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n2 + n4) = n1)) → ((n2 + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (n3 = 0))) → (∃ n4 : Nat, ((n0 + n4) = n3)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n3))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n3 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → False) → (n4 = 0))) → (n4 = 0)))))))))))) :=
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
